/*
 * msd_phase12_engine1.c -- Independent Exact Verifier Engine 1 for Phase 12 pure-T factories.
 *
 * Algorithm of Engine 1:
 *   1. Matrix builder: ascending monomial evaluation order; forward row Gauss-Jordan elimination
 *      on punctured coordinates to construct [G_1; G_0] (up to 512-bit factory syndromes) and
 *      forward row Gauss-Jordan on A = RM(r, L) to construct A_0.
 *   2. Exact degree-d_f localization (optional, when loc_monomials is present):
 *      evaluates f(x) in RM(d_f, L) (d_f + 2 <= r), verifies f|_P = 0, partitions K = R u (K \ R)
 *      where R = {x in K : f(x) = 0} and f = 1 on K \ R, verifies f * m in rowspace(A_0) for every
 *      monomial m of RM(2, L), and extracts the exact r_R-check localized base code D_R = (A_0|_R)^perp
 *      (up to 256-bit syndromes) by forward row elimination on A_0|_R.
 *   3. Symmetry group G: forward echelon row-space membership checks on G_0, [G_1; G_0], A_0, and
 *      pointwise invariance of f; BFS group closure on F_2^L; canonical column order on R (orbits
 *      by decreasing size, ties by least point; points ascending inside each orbit).
 *   4. Reduction hypotheses: full rank of A on P, zero double punctures, folded base checks
 *      (h | h) in rowspace(G_0), slack-column injectivity (ranks of beta, slack_syn, [beta|slack_syn]),
 *      and exhaustive d(RM(2, L)^perp) = 8 via verified affine generators + orbit chain + parallel
 *      sorted binary search (worker: engine1_bperp_worker).
 *   5. Kept-column triorthogonality moments M_1, M_2, M_3 (worker: engine1_moment_worker):
 *      exhaustive M_1 and M_2; exhaustive M_3 when N_rows <= 3000, or exact G-orbit-reduced M_3
 *      covering 100% of C(N_rows, 3) via verified G-equivariance (g(r_p) + r_{g(p)} in rowspace(G_0))
 *      plus Cases (G_0, G_0, all), (G_0, G_1_anchors, G_1), and (G_1_anchors, G_1, G_1) together with
 *      explicit W-membership check.
 *   6. Stage 1 + Streaming Stage 2 on D_R (weights 1..W, W <= 7):
 *      - Weights 1..min(W, 4): sorted pair array enumeration of all zero-syndrome words of D_R
 *        (full 256-bit syndromes); canonical words are lifted immediately.
 *      - Weights 5..W: forward anchored MITM (anchor < Q < T) with pair-bucketed pass splitting,
 *        L2-resident quantized max-index filter (uint8_t max_t1_hi, valid for |R| < 8160) + chained
 *        linked-list buckets (exact full 256-bit syndrome verify), and streaming Stage 2 verification
 *        (worker: engine1_pass_worker).
 *      - Stage 2 slack lookups: open-addressing hash tables for P, K-both, and lazy P-pairs (exact
 *        full 512-bit syndrome verification); 8-wide Gray-code scan for zero-slack weight-W lifts;
 *        strict duplicate-column rejection and raw G_0/G_1 verification for every accepted lift.
 *   7. Fail-closed pthread_create / pthread_join checks, worker completion checks, and symlink-safe
 *      output writes.
 */

#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#define ENGINE_NAME "msd_phase12_engine1"
#define ENGINE_ALGO "forward_gj_loc_plus_chained_buckets_max_t1_plus_open_hash_stage2_gray8"
#define MAX_THREADS 8
#define MAX_W 7
#define NONE32 0xFFFFFFFFU

typedef struct { uint64_t w[4]; } syn256_t;
typedef struct { uint64_t w[8]; } syn512_t;

static inline syn256_t s256_zero(void) { return (syn256_t){{0ULL, 0ULL, 0ULL, 0ULL}}; }
static inline syn256_t s256_xor(syn256_t a, syn256_t b) {
    return (syn256_t){{a.w[0] ^ b.w[0], a.w[1] ^ b.w[1], a.w[2] ^ b.w[2], a.w[3] ^ b.w[3]}};
}
static inline int s256_is_zero(syn256_t a) { return (a.w[0] | a.w[1] | a.w[2] | a.w[3]) == 0ULL; }
static inline int s256_eq(syn256_t a, syn256_t b) {
    return a.w[0] == b.w[0] && a.w[1] == b.w[1] && a.w[2] == b.w[2] && a.w[3] == b.w[3];
}
static inline int s256_cmp(syn256_t a, syn256_t b) {
    for (int i = 0; i < 4; i++) {
        if (a.w[i] != b.w[i]) return (a.w[i] > b.w[i]) - (a.w[i] < b.w[i]);
    }
    return 0;
}

static inline syn512_t s512_zero(void) { return (syn512_t){{0, 0, 0, 0, 0, 0, 0, 0}}; }
static inline syn512_t s512_xor(syn512_t a, syn512_t b) {
    syn512_t r;
    for (int i = 0; i < 8; i++) r.w[i] = a.w[i] ^ b.w[i];
    return r;
}
static inline int s512_is_zero(syn512_t a) {
    return (a.w[0] | a.w[1] | a.w[2] | a.w[3] | a.w[4] | a.w[5] | a.w[6] | a.w[7]) == 0ULL;
}
static inline int s512_eq(syn512_t a, syn512_t b) {
    return a.w[0] == b.w[0] && a.w[1] == b.w[1] && a.w[2] == b.w[2] && a.w[3] == b.w[3] &&
           a.w[4] == b.w[4] && a.w[5] == b.w[5] && a.w[6] == b.w[6] && a.w[7] == b.w[7];
}

/* ------------------------------------------------------------------------------------ utilities */

static _Noreturn void die(const char *fmt, ...) __attribute__((format(printf, 1, 2)));
static _Noreturn void die(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    fputs("ERROR: ", stderr);
    vfprintf(stderr, fmt, ap);
    fputc('\n', stderr);
    va_end(ap);
    exit(1);
}

static void *xmalloc(size_t sz) {
    void *p = malloc(sz ? sz : 1U);
    if (!p) die("out of memory (%zu bytes)", sz);
    return p;
}

static void *xcalloc(size_t n, size_t sz) {
    void *p = calloc(n ? n : 1U, sz ? sz : 1U);
    if (!p) die("out of memory (%zu x %zu bytes)", n, sz);
    return p;
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static inline int bget(const uint64_t *w, size_t i) { return (int)((w[i >> 6] >> (i & 63U)) & 1ULL); }
static inline void bset(uint64_t *w, size_t i) { w[i >> 6] |= 1ULL << (i & 63U); }
static inline void bxor(uint64_t *d, const uint64_t *s, size_t nw) {
    for (size_t i = 0; i < nw; i++) d[i] ^= s[i];
}
static inline uint64_t mix64(uint64_t x) {
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ULL;
    return x ^ (x >> 33);
}

static uint64_t binom_u64(uint64_t n, uint32_t k) {
    if ((uint64_t)k > n) return 0;
    unsigned __int128 r = 1;
    for (uint32_t i = 1; i <= k; i++) r = r * (unsigned __int128)(n - k + i) / (unsigned __int128)i;
    if (r > (unsigned __int128)UINT64_MAX) die("binomial overflow");
    return (uint64_t)r;
}

static uint64_t lifts_per_word_u64(uint32_t n_p, uint32_t n_base, uint32_t w, uint32_t max_slack) {
    unsigned __int128 total = 0;
    for (uint32_t sk = 0; 2U * sk <= max_slack; sk++) {
        uint64_t ck = binom_u64((uint64_t)(n_base - w), sk);
        for (uint32_t sp = 0; sp + 2U * sk <= max_slack; sp++) {
            total += (unsigned __int128)binom_u64((uint64_t)n_p, sp) * (unsigned __int128)ck;
        }
    }
    total <<= w;
    if (total > (unsigned __int128)UINT64_MAX) die("lift count overflow");
    return (uint64_t)total;
}

static uint32_t gf_mul(uint32_t a, uint32_t b, int bits, uint32_t poly) {
    uint32_t res = 0, top = 1U << (uint32_t)bits;
    for (int i = 0; i < bits; i++) {
        if (b & 1U) res ^= a;
        a <<= 1;
        if (a & top) a ^= poly;
        b >>= 1;
    }
    return res;
}

static uint32_t gf_frob(uint32_t a, int exp, int bits, uint32_t poly) {
    uint32_t y = a;
    for (int i = 0; i < exp; i++) y = gf_mul(y, y, bits, poly);
    return y;
}

static int run_workers(void *(*fn)(void *), void *jobs, size_t job_sz, int nt, const char *name) {
    pthread_t th[MAX_THREADS];
    int created = 0, err = 0;
    if (nt < 1 || nt > MAX_THREADS) return -1;
    for (int t = 0; t < nt; t++) {
        int rc = pthread_create(&th[t], NULL, fn, (char *)jobs + (size_t)t * job_sz);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_create failed for %s[%d] (rc=%d: %s)\n", name, t, rc, strerror(rc));
            err = 1;
            break;
        }
        created++;
    }
    for (int t = 0; t < created; t++) {
        int rc = pthread_join(th[t], NULL);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_join failed for %s[%d] (rc=%d: %s)\n", name, t, rc, strerror(rc));
            err = 1;
        }
    }
    if (created != nt) err = 1;
    return err ? -1 : 0;
}

static FILE *open_output_nofollow(const char *path) {
    struct stat st;
    if (lstat(path, &st) == 0 && S_ISLNK(st.st_mode))
        die("refusing to write through symlink '%s'", path);
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC | O_NOFOLLOW, 0644);
    if (fd < 0) die("cannot open %s for writing: %s", path, strerror(errno));
    FILE *fp = fdopen(fd, "wb");
    if (!fp) { close(fd); die("fdopen failed on %s", path); }
    return fp;
}

/* ------------------------------------------------------------------------------------ JSON parser */

typedef struct {
    int L, r, s;
    uint32_t n_P, n_Q, n_F;
    uint32_t *P, *Q, *F;
    uint8_t *h;
    int aut_declared, aut_field_bits, aut_frobenius;
    uint32_t gf_poly, aut_mul_g;
    int loc_declared, loc_max_deg;
    uint32_t n_loc_mons;
    uint32_t *loc_mons;
} design_t;

static char *read_file_all(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) die("cannot open %s: %s", path, strerror(errno));
    if (fseek(fp, 0, SEEK_END) != 0) die("fseek failed on %s", path);
    long sz = ftell(fp);
    if (sz < 0) die("ftell failed on %s", path);
    rewind(fp);
    char *buf = xmalloc((size_t)sz + 1U);
    if (sz > 0 && fread(buf, 1U, (size_t)sz, fp) != (size_t)sz) die("short read on %s", path);
    buf[sz] = '\0';
    fclose(fp);
    if (memchr(buf, '\r', (size_t)sz) != NULL) die("CR/CRLF line endings not allowed in %s", path);
    return buf;
}

static const char *find_key(const char *js, const char *key) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *p = strstr(js, pat);
    if (!p) return NULL;
    p += strlen(pat);
    while (*p && (isspace((unsigned char)*p) || *p == ':')) p++;
    return p;
}

static int parse_int_key(const char *js, const char *key, int required, int defval) {
    const char *p = find_key(js, key);
    if (!p) {
        if (required) die("design JSON missing integer key '%s'", key);
        return defval;
    }
    char *end = NULL;
    long v = strtol(p, &end, 10);
    if (end == p) die("malformed integer for key '%s'", key);
    return (int)v;
}

static uint32_t *parse_u32_array(const char *js, const char *key, uint32_t *out_n, int required) {
    const char *p = find_key(js, key);
    if (!p) {
        if (required) die("design JSON missing array key '%s'", key);
        *out_n = 0;
        return NULL;
    }
    if (*p != '[') die("expected '[' for key '%s'", key);
    p++;
    uint32_t cap = 64, n = 0;
    uint32_t *arr = xmalloc(cap * sizeof(uint32_t));
    while (*p) {
        while (*p && (isspace((unsigned char)*p) || *p == ',')) p++;
        if (*p == ']') { p++; break; }
        char *end = NULL;
        unsigned long v = strtoul(p, &end, 10);
        if (end == p) die("malformed integer in array '%s'", key);
        if (n == cap) { cap *= 2U; arr = realloc(arr, cap * sizeof(uint32_t)); if (!arr) die("oom"); }
        arr[n++] = (uint32_t)v;
        p = end;
    }
    *out_n = n;
    return arr;
}

static char *parse_str_key(const char *js, const char *key, int required) {
    const char *p = find_key(js, key);
    if (!p) {
        if (required) die("design JSON missing string key '%s'", key);
        return NULL;
    }
    if (*p != '"') die("expected '\"' for key '%s'", key);
    p++;
    const char *q = strchr(p, '"');
    if (!q) die("unterminated string for key '%s'", key);
    size_t len = (size_t)(q - p);
    char *s = xmalloc(len + 1U);
    memcpy(s, p, len);
    s[len] = '\0';
    return s;
}

static design_t load_design(const char *path) {
    char *js = read_file_all(path);
    design_t D;
    memset(&D, 0, sizeof(D));
    char *fam = parse_str_key(js, "family", 1);
    if (strcmp(fam, "uuv_rm2") != 0) die("expected family 'uuv_rm2', got '%s'", fam);
    free(fam);
    D.L = parse_int_key(js, "L", 1, 0);
    D.r = parse_int_key(js, "r", 1, 0);
    D.s = parse_int_key(js, "s", 0, 0);
    if (D.L < 5 || D.L > 15) die("L=%d out of supported range [5, 15]", D.L);
    if (D.r < 1 || 2 * D.r + 2 >= D.L) die("triorthogonality 2r+2 < L violated (L=%d, r=%d)", D.L, D.r);
    D.P = parse_u32_array(js, "points_P", &D.n_P, 1);
    D.Q = parse_u32_array(js, "double_puncture_Q", &D.n_Q, 0);
    D.F = parse_u32_array(js, "witness_flat_F", &D.n_F, 0);
    if (D.n_P > 65535U) die("n_P=%u exceeds uint16 packing bound", D.n_P);
    char *hbits = parse_str_key(js, "copies_h_bits", 1);
    if (strlen(hbits) != D.n_P) die("copies_h_bits length %zu != |P| %u", strlen(hbits), D.n_P);
    D.h = xmalloc(D.n_P);
    for (uint32_t i = 0; i < D.n_P; i++) {
        if (hbits[i] != '0' && hbits[i] != '1') die("invalid copy bit '%c'", hbits[i]);
        D.h[i] = (uint8_t)(hbits[i] - '0');
    }
    free(hbits);
    uint32_t N = 1U << (uint32_t)D.L;
    uint8_t *seen = xcalloc(N, 1);
    for (uint32_t i = 0; i < D.n_P; i++) {
        if (D.P[i] >= N || seen[D.P[i]]) die("invalid or duplicate point %u in P", D.P[i]);
        seen[D.P[i]] = 1;
    }
    free(seen);
    if (find_key(js, "aut_field_bits") != NULL) {
        D.aut_declared = 1;
        D.aut_field_bits = parse_int_key(js, "aut_field_bits", 1, 0);
        D.gf_poly = (uint32_t)parse_int_key(js, "gf_poly", 1, 0);
        D.aut_mul_g = (uint32_t)parse_int_key(js, "aut_mul_g", 1, 1);
        D.aut_frobenius = parse_int_key(js, "aut_frobenius", 0, 0);
        if (D.aut_field_bits < 1 || D.aut_field_bits > D.L) die("bad aut_field_bits=%d", D.aut_field_bits);
        if (D.aut_frobenius < 0 || D.aut_frobenius > D.aut_field_bits) die("bad aut_frobenius=%d", D.aut_frobenius);
    }
    if (find_key(js, "loc_monomials") != NULL) {
        D.loc_declared = 1;
        D.loc_max_deg = parse_int_key(js, "loc_max_deg", 1, 0);
        D.loc_mons = parse_u32_array(js, "loc_monomials", &D.n_loc_mons, 1);
        if (D.loc_max_deg < 0 || D.loc_max_deg + 2 > D.r)
            die("invalid loc_max_deg=%d (need loc_max_deg + 2 <= r=%d)", D.loc_max_deg, D.r);
        if (D.n_loc_mons == 0U) die("loc_monomials must be non-empty");
        for (uint32_t i = 0; i < D.n_loc_mons; i++) {
            uint32_t m = D.loc_mons[i];
            if (m >= N) die("loc_monomial %u out of range", m);
            if (__builtin_popcount(m) > D.loc_max_deg)
                die("loc_monomial %u has degree %d > loc_max_deg %d", m, __builtin_popcount(m), D.loc_max_deg);
            if (i > 0U && m <= D.loc_mons[i - 1U]) die("loc_monomials must be strictly sorted and distinct");
        }
    }
    free(js);
    return D;
}

/* ------------------------------------------------------------------------------------ Forward Echelon Basis */

typedef struct {
    uint32_t nbits, nw, rank;
    int32_t *piv_row; /* nbits -> row idx or -1 */
    uint64_t *rows;   /* rank x nw */
} echelon_t;

static echelon_t echelon_build(const uint64_t *mat, uint32_t nrows, uint32_t nbits) {
    echelon_t E;
    E.nbits = nbits;
    E.nw = (nbits + 63U) / 64U;
    E.rank = 0;
    E.piv_row = xmalloc(nbits * sizeof(int32_t));
    for (uint32_t i = 0; i < nbits; i++) E.piv_row[i] = -1;
    uint32_t cap = nrows < nbits ? nrows : nbits;
    E.rows = xcalloc((size_t)(cap ? cap : 1U) * E.nw, sizeof(uint64_t));
    uint64_t *v = xmalloc(E.nw * sizeof(uint64_t));
    for (uint32_t r = 0; r < nrows; r++) {
        memcpy(v, mat + (size_t)r * E.nw, E.nw * sizeof(uint64_t));
        for (uint32_t w = 0; w < E.nw; w++) {
            uint64_t x = v[w];
            while (x) {
                uint32_t bit = (w << 6) | (uint32_t)__builtin_ctzll(x);
                int32_t pr = E.piv_row[bit];
                if (pr >= 0) {
                    const uint64_t *p = E.rows + (size_t)pr * E.nw;
                    for (uint32_t k = w; k < E.nw; k++) v[k] ^= p[k];
                    x = v[w];
                } else {
                    memcpy(E.rows + (size_t)E.rank * E.nw, v, E.nw * sizeof(uint64_t));
                    E.piv_row[bit] = (int32_t)E.rank;
                    E.rank++;
                    goto next_r;
                }
            }
        }
        next_r:;
    }
    free(v);
    return E;
}

static int echelon_contains(const echelon_t *E, const uint64_t *vec) {
    uint64_t *v = xmalloc(E->nw * sizeof(uint64_t));
    memcpy(v, vec, E->nw * sizeof(uint64_t));
    int ok = 1;
    for (uint32_t w = 0; w < E->nw; w++) {
        uint64_t x = v[w];
        while (x) {
            uint32_t bit = (w << 6) | (uint32_t)__builtin_ctzll(x);
            int32_t pr = E->piv_row[bit];
            if (pr < 0) { ok = 0; goto done; }
            const uint64_t *p = E->rows + (size_t)pr * E->nw;
            for (uint32_t k = w; k < E->nw; k++) v[k] ^= p[k];
            x = v[w];
        }
    }
done:
    free(v);
    return ok;
}

static void echelon_free(echelon_t *E) {
    free(E->piv_row);
    free(E->rows);
}

static uint32_t gf2_rank_rows(const uint64_t *mat, uint32_t nrows, uint32_t nbits) {
    echelon_t E = echelon_build(mat, nrows, nbits);
    uint32_t rk = E.rank;
    echelon_free(&E);
    return rk;
}

/* ------------------------------------------------------------------------------------ Exhaustive d(RM(2, L)^perp) = 8 */

static int cmp_u128_pair(const void *a, const void *b) {
    const uint64_t *x = (const uint64_t *)a, *y = (const uint64_t *)b;
    if (x[0] != y[0]) return (x[0] > y[0]) - (x[0] < y[0]);
    if (x[1] != y[1]) return (x[1] > y[1]) - (x[1] < y[1]);
    return (x[2] > y[2]) - (x[2] < y[2]);
}

static inline int bsearch_bcol(const uint64_t (*sorted)[3], uint32_t N, uint64_t lo, uint64_t hi, uint32_t min_pt) {
    uint32_t l = 0, r = N;
    while (l < r) {
        uint32_t m = l + ((r - l) >> 1);
        uint64_t a0 = sorted[m][0], a1 = sorted[m][1];
        if (a0 < lo || (a0 == lo && (a1 < hi || (a1 == hi && (uint32_t)sorted[m][2] < min_pt)))) l = m + 1U;
        else r = m;
    }
    return (l < N && sorted[l][0] == lo && sorted[l][1] == hi && (uint32_t)sorted[l][2] >= min_pt) ? 1 : 0;
}

typedef struct {
    const uint64_t (*bcol)[2];
    const uint64_t (*sorted)[3];
    const uint32_t *rem;
    uint32_t N, nrem;
    uint64_t base0, base1;
    atomic_uint *next_i;
    uint64_t lookups, zcnt;
    int completed;
} bperp_job_t;

void *engine1_bperp_worker(void *arg) {
    bperp_job_t *J = (bperp_job_t *)arg;
    const uint64_t (*bcol)[2] = J->bcol;
    const uint64_t (*sorted)[3] = J->sorted;
    const uint32_t *rem = J->rem;
    uint32_t N = J->N, nrem = J->nrem;
    uint64_t base0 = J->base0, base1 = J->base1;
    uint64_t lookups = 0, zcnt = 0;

    for (;;) {
        uint32_t i = atomic_fetch_add(J->next_i, 1U);
        if (i >= nrem) break;
        uint32_t xi = rem[i];
        uint64_t b0i = base0 ^ bcol[xi][0], b1i = base1 ^ bcol[xi][1];
        /* +2 further (weight 6) */
        lookups++;
        if (bsearch_bcol(sorted, N, b0i, b1i, xi + 1U)) {
            for (uint32_t j = i + 1U; j < nrem; j++)
                if (bcol[rem[j]][0] == b0i && bcol[rem[j]][1] == b1i) zcnt++;
        }
        /* +3 further (weight 7) */
        for (uint32_t j = i + 1U; j < nrem; j++) {
            uint32_t xj = rem[j];
            uint64_t t0 = b0i ^ bcol[xj][0], t1 = b1i ^ bcol[xj][1];
            lookups++;
            if (bsearch_bcol(sorted, N, t0, t1, xj + 1U)) {
                for (uint32_t l = j + 1U; l < nrem; l++)
                    if (bcol[rem[l]][0] == t0 && bcol[rem[l]][1] == t1) zcnt++;
            }
        }
    }
    J->lookups = lookups;
    J->zcnt = zcnt;
    J->completed = 1;
    return NULL;
}

typedef struct {
    uint32_t dim_B, points, gens_verified;
    uint32_t orbit_chain[4];
    uint64_t lookups, zero_sum_le7;
    int flat_verified, distance;
} bperp_res_t;

static bperp_res_t verify_bperp_d8(int L, const uint32_t *F, uint32_t n_F, int nt) {
    bperp_res_t R;
    memset(&R, 0, sizeof(R));
    uint32_t N = 1U << (uint32_t)L;
    uint32_t nw = (N + 63U) / 64U;
    uint32_t dim_B = 1U + (uint32_t)L + (uint32_t)(L * (L - 1) / 2);
    if (dim_B > 128U) die("dim_B=%u > 128", dim_B);
    R.dim_B = dim_B;
    R.points = N;

    uint32_t *mons = xmalloc(dim_B * sizeof(uint32_t));
    uint32_t idx = 0;
    for (uint32_t m = 0; m < N; m++) if (__builtin_popcount(m) <= 2) mons[idx++] = m;
    if (idx != dim_B) die("dim_B mismatch");

    uint64_t *Bmat = xcalloc((size_t)dim_B * nw, sizeof(uint64_t));
    for (uint32_t i = 0; i < dim_B; i++) {
        uint64_t *row = Bmat + (size_t)i * nw;
        for (uint32_t x = 0; x < N; x++) if ((x & mons[i]) == mons[i]) bset(row, x);
    }
    free(mons);
    echelon_t BE = echelon_build(Bmat, dim_B, N);
    if (BE.rank != dim_B) die("RM(2, L) rank mismatch");

    uint32_t ngens = (uint32_t)(L + L * (L - 1));
    uint32_t *perm = xmalloc(N * sizeof(uint32_t));
    uint64_t *prow = xmalloc(nw * sizeof(uint64_t));
    uint32_t gidx = 0;
    for (int i = 0; i < L; i++) {
        for (uint32_t x = 0; x < N; x++) perm[x] = x ^ (1U << (uint32_t)i);
        for (uint32_t r = 0; r < dim_B; r++) {
            memset(prow, 0, nw * sizeof(uint64_t));
            for (uint32_t x = 0; x < N; x++) if (bget(Bmat + (size_t)r * nw, x)) bset(prow, perm[x]);
            if (!echelon_contains(&BE, prow)) die("translation generator %d failed on RM(2, L)", i);
        }
        gidx++;
    }
    for (int i = 0; i < L; i++) {
        for (int j = 0; j < L; j++) {
            if (i == j) continue;
            for (uint32_t x = 0; x < N; x++) perm[x] = x ^ (((x >> (uint32_t)j) & 1U) << (uint32_t)i);
            for (uint32_t r = 0; r < dim_B; r++) {
                memset(prow, 0, nw * sizeof(uint64_t));
                for (uint32_t x = 0; x < N; x++) if (bget(Bmat + (size_t)r * nw, x)) bset(prow, perm[x]);
                if (!echelon_contains(&BE, prow)) die("transvection (%d,%d) failed on RM(2, L)", i, j);
            }
            gidx++;
        }
    }
    R.gens_verified = gidx;
    if (gidx != ngens) die("generator count mismatch");
    free(prow);
    free(perm);
    echelon_free(&BE);

    uint32_t fixed[4] = {0U, 1U, 2U, 4U};
    for (int stage = 0; stage < 4; stage++) {
        uint8_t *vis = xcalloc(N, 1);
        uint32_t *q = xmalloc(N * sizeof(uint32_t));
        uint32_t head = 0, tail = 0;
        vis[fixed[stage]] = 1;
        q[tail++] = fixed[stage];
        while (head < tail) {
            uint32_t u = q[head++];
            if (stage == 0) {
                for (int i = 0; i < L; i++) {
                    uint32_t v = u ^ (1U << (uint32_t)i);
                    if (!vis[v]) { vis[v] = 1; q[tail++] = v; }
                }
            }
            for (int i = 0; i < L; i++) {
                for (int j = 0; j < L; j++) {
                    if (i == j) continue;
                    int fixes = 1;
                    for (int s = 0; s < stage; s++) {
                        uint32_t p = fixed[s];
                        if ((p ^ (((p >> (uint32_t)j) & 1U) << (uint32_t)i)) != p) { fixes = 0; break; }
                    }
                    if (!fixes) continue;
                    uint32_t v = u ^ (((u >> (uint32_t)j) & 1U) << (uint32_t)i);
                    if (!vis[v]) { vis[v] = 1; q[tail++] = v; }
                }
            }
        }
        R.orbit_chain[stage] = tail;
        free(q);
        free(vis);
    }
    if (R.orbit_chain[0] != N || R.orbit_chain[1] != N - 1U || R.orbit_chain[2] != N - 2U || R.orbit_chain[3] != N - 4U)
        die("unexpected affine orbit chain");

    uint64_t (*bcol)[2] = xcalloc(N, sizeof(*bcol));
    uint64_t (*sorted)[3] = xmalloc(N * sizeof(*sorted));
    for (uint32_t x = 0; x < N; x++) {
        uint64_t lo = 0, hi = 0;
        for (uint32_t i = 0; i < dim_B; i++) {
            if (bget(Bmat + (size_t)i * nw, x)) {
                if (i < 64U) lo |= 1ULL << i;
                else hi |= 1ULL << (i - 64U);
            }
        }
        bcol[x][0] = lo; bcol[x][1] = hi;
        sorted[x][0] = lo; sorted[x][1] = hi; sorted[x][2] = (uint64_t)x;
    }
    qsort(sorted, N, sizeof(*sorted), cmp_u128_pair);
    free(Bmat);

    uint64_t zcnt = 0, lookups = 0;
    if ((bcol[0][0] | bcol[0][1]) == 0ULL) zcnt++;
    if (((bcol[0][0] ^ bcol[1][0]) | (bcol[0][1] ^ bcol[1][1])) == 0ULL) zcnt++;
    uint64_t s012_0 = bcol[0][0] ^ bcol[1][0] ^ bcol[2][0];
    uint64_t s012_1 = bcol[0][1] ^ bcol[1][1] ^ bcol[2][1];
    if ((s012_0 | s012_1) == 0ULL) zcnt++;
    if (((s012_0 ^ bcol[3][0]) | (s012_1 ^ bcol[3][1])) == 0ULL) zcnt++;
    lookups += 4;

    uint64_t base0 = s012_0 ^ bcol[4][0], base1 = s012_1 ^ bcol[4][1];
    uint32_t *rem = xmalloc(N * sizeof(uint32_t));
    uint32_t nrem = 0;
    for (uint32_t x = 3; x < N; x++) if (x != 4U) rem[nrem++] = x;
    lookups++;
    if ((base0 | base1) == 0ULL) zcnt++;
    lookups++;
    if (bsearch_bcol(sorted, N, base0, base1, 3U)) {
        for (uint32_t i = 0; i < nrem; i++)
            if (bcol[rem[i]][0] == base0 && bcol[rem[i]][1] == base1) zcnt++;
    }

    atomic_uint next_i;
    atomic_init(&next_i, 0U);
    bperp_job_t jobs[MAX_THREADS];
    memset(jobs, 0, sizeof(jobs));
    for (int t = 0; t < nt; t++) {
        jobs[t].bcol = bcol;
        jobs[t].sorted = sorted;
        jobs[t].rem = rem;
        jobs[t].N = N;
        jobs[t].nrem = nrem;
        jobs[t].base0 = base0;
        jobs[t].base1 = base1;
        jobs[t].next_i = &next_i;
    }
    if (run_workers(engine1_bperp_worker, jobs, sizeof(bperp_job_t), nt, "engine1_bperp_worker") != 0)
        die("bperp workers failed");
    for (int t = 0; t < nt; t++) {
        if (!jobs[t].completed) die("bperp worker %d incomplete", t);
        lookups += jobs[t].lookups;
        zcnt += jobs[t].zcnt;
    }
    R.lookups = lookups;
    R.zero_sum_le7 = zcnt;

    if (n_F == 8U) {
        uint64_t f0 = 0, f1 = 0;
        int ok = 1;
        for (uint32_t i = 0; i < 8U; i++) {
            if (F[i] >= N) { ok = 0; break; }
            for (uint32_t j = i + 1U; j < 8U; j++) if (F[i] == F[j]) ok = 0;
            f0 ^= bcol[F[i]][0]; f1 ^= bcol[F[i]][1];
        }
        R.flat_verified = (ok && (f0 | f1) == 0ULL) ? 1 : 0;
    }
    R.distance = (zcnt == 0ULL && R.flat_verified) ? 8 : 0;
    free(rem);
    free(sorted);
    free(bcol);
    return R;
}

/* ------------------------------------------------------------------------------------ Moments M1, M2, M3 */

typedef struct {
    const uint64_t *row_maj; /* N_rows x nw_col */
    const uint64_t *col_maj; /* n_cols x nw_row */
    uint32_t N_rows, k_logical, n_cols, nw_col, nw_row;
    int orbit_reduced;
    const uint8_t *is_P_anchor; /* k_logical (in canonical P order) */
    atomic_uint *next_i;
    uint64_t pairs_checked, pairs_bad, triples_direct, triples_bad;
    int completed;
} mom_job_t;

void *engine1_moment_worker(void *arg) {
    mom_job_t *J = (mom_job_t *)arg;
    uint32_t nr = J->N_rows, k = J->k_logical, nwc = J->nw_col, nwr = J->nw_row;
    uint64_t *acc = xmalloc(nwr * sizeof(uint64_t));

    for (;;) {
        uint32_t i = atomic_fetch_add(J->next_i, 1U);
        if (i >= nr) break;
        const uint64_t *ri = J->row_maj + (size_t)i * nwc;

        if (!J->orbit_reduced) {
            /* Exhaustive M2 and M3 for all j > i and l > j */
            for (uint32_t j = i + 1U; j < nr; j++) {
                const uint64_t *rj = J->row_maj + (size_t)j * nwc;
                memset(acc, 0, nwr * sizeof(uint64_t));
                uint32_t par = 0;
                for (uint32_t w = 0; w < nwc; w++) {
                    uint64_t both = ri[w] & rj[w];
                    if (!both) continue;
                    par ^= (uint32_t)__builtin_parityll(both);
                    uint32_t base = w << 6;
                    while (both) {
                        uint32_t tz = (uint32_t)__builtin_ctzll(both);
                        both &= both - 1ULL;
                        const uint64_t *cm = J->col_maj + (size_t)(base + tz) * nwr;
                        for (uint32_t u = j >> 6; u < nwr; u++) acc[u] ^= cm[u];
                    }
                }
                J->pairs_checked++;
                if (par) J->pairs_bad++;
                uint32_t l_start = j + 1U;
                if (l_start < nr) {
                    J->triples_direct += (uint64_t)(nr - l_start);
                    uint32_t w0 = l_start >> 6, b0 = l_start & 63U;
                    uint32_t bad = (uint32_t)__builtin_popcountll(acc[w0] >> b0);
                    for (uint32_t u = w0 + 1U; u < nwr; u++) bad += (uint32_t)__builtin_popcountll(acc[u]);
                    J->triples_bad += bad;
                }
            }
        } else {
            /* Exact exhaustive M2 for all j > i, plus exact G-orbit-reduced M3:
             * Row layout: [0..k-1] = G_1 in canonical P-orbit order; [k..nr-1] = G_0.
             *   - Case 1 (G_0, G_0, all): i >= k, j > i -> check all l != i, j (l < k and l > j).
             *   - Case 2 (G_1_anchor, G_0, G_1): i < k && is_P_anchor[i], j >= k -> check all l in [0..k-1] \ {i}.
             *   - Case 3 (G_1_anchor, G_1, G_1): i < k && is_P_anchor[i], i < j < k -> check all l in (j..k-1].
             */
            int i_is_anc = (i < k && J->is_P_anchor[i]) ? 1 : 0;
            for (uint32_t j = i + 1U; j < nr; j++) {
                const uint64_t *rj = J->row_maj + (size_t)j * nwc;
                int need_m3 = 0;
                uint32_t u_lo = 0, u_hi = nwr;
                if (i >= k) {
                    need_m3 = 1; /* Case 1: both in G_0 */
                } else if (i_is_anc && j >= k) {
                    need_m3 = 2; /* Case 2: anchor in G_1, j in G_0, check l in G_1 */
                    u_hi = (k + 63U) / 64U;
                } else if (i_is_anc && j < k) {
                    need_m3 = 3; /* Case 3: anchor in G_1, j in G_1, check l in (j..k-1] */
                    u_lo = j >> 6;
                    u_hi = (k + 63U) / 64U;
                }

                uint32_t par = 0;
                if (!need_m3) {
                    for (uint32_t w = 0; w < nwc; w++) par ^= (uint32_t)__builtin_parityll(ri[w] & rj[w]);
                } else {
                    memset(acc + u_lo, 0, (size_t)(u_hi - u_lo) * sizeof(uint64_t));
                    for (uint32_t w = 0; w < nwc; w++) {
                        uint64_t both = ri[w] & rj[w];
                        if (!both) continue;
                        par ^= (uint32_t)__builtin_parityll(both);
                        uint32_t base = w << 6;
                        while (both) {
                            uint32_t tz = (uint32_t)__builtin_ctzll(both);
                            both &= both - 1ULL;
                            const uint64_t *cm = J->col_maj + (size_t)(base + tz) * nwr;
                            for (uint32_t u = u_lo; u < u_hi; u++) acc[u] ^= cm[u];
                        }
                    }
                    if (need_m3 == 1) {
                        /* Check l in [0..k-1] and l in (j..nr-1] */
                        uint32_t k_w = k >> 6, k_b = k & 63U;
                        uint32_t bad = 0;
                        for (uint32_t u = 0; u < k_w; u++) bad += (uint32_t)__builtin_popcountll(acc[u]);
                        if (k_b) bad += (uint32_t)__builtin_popcountll(acc[k_w] & ((1ULL << k_b) - 1ULL));
                        J->triples_direct += (uint64_t)k;
                        uint32_t l_start = j + 1U;
                        if (l_start < nr) {
                            J->triples_direct += (uint64_t)(nr - l_start);
                            uint32_t w0 = l_start >> 6, b0 = l_start & 63U;
                            bad += (uint32_t)__builtin_popcountll(acc[w0] >> b0);
                            for (uint32_t u = w0 + 1U; u < nwr; u++) bad += (uint32_t)__builtin_popcountll(acc[u]);
                        }
                        J->triples_bad += bad;
                    } else if (need_m3 == 2) {
                        /* Check l in [0..k-1] \ {i} (note bit i is T(i,j,i)=T(i,j)=0 by M2, clear bit i to avoid double-count) */
                        acc[i >> 6] &= ~(1ULL << (i & 63U));
                        uint32_t k_w = k >> 6, k_b = k & 63U;
                        uint32_t bad = 0;
                        for (uint32_t u = 0; u < k_w; u++) bad += (uint32_t)__builtin_popcountll(acc[u]);
                        if (k_b) bad += (uint32_t)__builtin_popcountll(acc[k_w] & ((1ULL << k_b) - 1ULL));
                        J->triples_direct += (uint64_t)(k - 1U);
                        J->triples_bad += bad;
                    } else {
                        /* Check l in (j..k-1] */
                        uint32_t l_start = j + 1U;
                        if (l_start < k) {
                            J->triples_direct += (uint64_t)(k - l_start);
                            uint32_t w0 = l_start >> 6, b0 = l_start & 63U;
                            uint32_t k_w = k >> 6, k_b = k & 63U;
                            uint32_t bad = 0;
                            if (w0 == k_w) {
                                uint64_t msk = ((1ULL << k_b) - 1ULL) & (~0ULL << b0);
                                bad += (uint32_t)__builtin_popcountll(acc[w0] & msk);
                            } else {
                                bad += (uint32_t)__builtin_popcountll(acc[w0] >> b0);
                                for (uint32_t u = w0 + 1U; u < k_w; u++) bad += (uint32_t)__builtin_popcountll(acc[u]);
                                if (k_b) bad += (uint32_t)__builtin_popcountll(acc[k_w] & ((1ULL << k_b) - 1ULL));
                            }
                            J->triples_bad += bad;
                        }
                    }
                }
                J->pairs_checked++;
                if (par) J->pairs_bad++;
            }
        }
    }
    free(acc);
    J->completed = 1;
    return NULL;
}

typedef struct {
    int ran, passed, orbit_reduced;
    uint32_t rows, p_anchors;
    uint64_t singles_checked, singles_bad, pairs_checked, pairs_bad;
    uint64_t triples_direct, triples_covered, triples_bad;
    double sec;
} moments_res_t;

static moments_res_t check_moments(const uint64_t *G_all, uint32_t N_rows, uint32_t k_logical, uint32_t n_cols,
                                   int orbit_reduced, const uint8_t *is_P_anchor, uint32_t n_P_anchors, int nt) {
    double t0 = now_sec();
    moments_res_t M;
    memset(&M, 0, sizeof(M));
    M.ran = 1;
    M.rows = N_rows;
    M.orbit_reduced = orbit_reduced;
    M.p_anchors = n_P_anchors;
    uint32_t nwc = (n_cols + 63U) / 64U;
    uint32_t nwr = (N_rows + 63U) / 64U;

    for (uint32_t i = 0; i < N_rows; i++) {
        uint32_t par = 0;
        const uint64_t *ri = G_all + (size_t)i * nwc;
        for (uint32_t w = 0; w < nwc; w++) par ^= (uint32_t)__builtin_parityll(ri[w]);
        M.singles_checked++;
        if (par != (i < k_logical ? 1U : 0U)) M.singles_bad++;
    }

    uint64_t *col_maj = xcalloc((size_t)n_cols * nwr, sizeof(uint64_t));
    for (uint32_t i = 0; i < N_rows; i++) {
        const uint64_t *ri = G_all + (size_t)i * nwc;
        for (uint32_t w = 0; w < nwc; w++) {
            uint64_t x = ri[w];
            uint32_t base = w << 6;
            while (x) {
                uint32_t tz = (uint32_t)__builtin_ctzll(x);
                x &= x - 1ULL;
                bset(col_maj + (size_t)(base + tz) * nwr, i);
            }
        }
    }

    atomic_uint next_i;
    atomic_init(&next_i, 0U);
    mom_job_t jobs[MAX_THREADS];
    memset(jobs, 0, sizeof(jobs));
    for (int t = 0; t < nt; t++) {
        jobs[t].row_maj = G_all;
        jobs[t].col_maj = col_maj;
        jobs[t].N_rows = N_rows;
        jobs[t].k_logical = k_logical;
        jobs[t].n_cols = n_cols;
        jobs[t].nw_col = nwc;
        jobs[t].nw_row = nwr;
        jobs[t].orbit_reduced = orbit_reduced;
        jobs[t].is_P_anchor = is_P_anchor;
        jobs[t].next_i = &next_i;
    }
    if (run_workers(engine1_moment_worker, jobs, sizeof(mom_job_t), nt, "engine1_moment_worker") != 0)
        die("moment workers failed");
    for (int t = 0; t < nt; t++) {
        if (!jobs[t].completed) die("moment worker %d incomplete", t);
        M.pairs_checked += jobs[t].pairs_checked;
        M.pairs_bad += jobs[t].pairs_bad;
        M.triples_direct += jobs[t].triples_direct;
        M.triples_bad += jobs[t].triples_bad;
    }
    free(col_maj);
    if (M.pairs_checked != binom_u64(N_rows, 2)) die("moment pair count mismatch");
    M.triples_covered = binom_u64(N_rows, 3);
    if (!orbit_reduced && M.triples_direct != M.triples_covered) die("exhaustive triple count mismatch");
    M.passed = (M.singles_bad == 0 && M.pairs_bad == 0 && M.triples_bad == 0) ? 1 : 0;
    M.sec = now_sec() - t0;
    return M;
}

/* ------------------------------------------------------------------------------------ Stage 2 (Open-Addressing Hash Tables) */

typedef struct {
    uint64_t key_w0;
    uint32_t val; /* NONE32 if empty */
} ht1_slot_t;

typedef struct {
    uint32_t key_lo;
    uint32_t packed_ij; /* NONE32 if empty; else (i << 16) | j */
} ht2_slot_t;

typedef struct {
    uint32_t n_P, n_base, n_loc_base, r_chk, max_weight, tamper;
    syn512_t *p_syn;      /* n_P */
    uint32_t *p_col;      /* n_P (kept col index) */
    syn512_t *k_c0_syn;   /* n_loc_base (in canonical R order) */
    syn512_t *k_c1_syn;   /* n_loc_base */
    syn512_t *k_diff_syn; /* n_loc_base */
    uint32_t *k_col0;     /* n_loc_base */
    uint32_t *k_col1;     /* n_loc_base */
    uint32_t *R_pts;      /* n_loc_base (point index in 0..N-1) */

    /* All base points K (for pair_K slack lookups across ALL of K = F_2^L \ P!) */
    syn512_t *allK_diff_syn; /* n_base */
    uint32_t *allK_col0;     /* n_base */
    uint32_t *allK_col1;     /* n_base */
    uint32_t *allK_pts;      /* n_base */

    const uint64_t *G0_kept; /* r_chk x nw_kept */
    const uint64_t *G1_kept; /* n_P x nw_kept */
    uint32_t n_kept, nw_kept;

    ht1_slot_t *ht_P;
    uint32_t ht_P_mask;
    ht1_slot_t *ht_K;
    uint32_t ht_K_mask;
    ht2_slot_t *ht_PP;
    uint32_t ht_PP_mask;
    pthread_mutex_t pp_mu;
    atomic_int pp_built;
} stage2_ctx_t;

#define MAX_STAGE2_SLACK 3U

typedef struct {
    uint64_t canonical_words[MAX_W];
    uint64_t unsearched_slack_words[MAX_W];
    uint64_t lifts[MAX_W];
    uint64_t accepted[MAX_W];
    uint64_t harmful[MAX_W];
    uint64_t acc_none, acc_one_P, acc_two_P, acc_pair_K, acc_three_P, acc_one_P_and_pair_K;
    uint32_t least_acc_w;
    uint32_t least_acc_cols[MAX_W];
    uint32_t least_base_w;
    uint32_t least_base_pts[MAX_W];
} stage2_stats_t;

static void stats_init(stage2_stats_t *st) {
    memset(st, 0, sizeof(*st));
}

static void sort_u32(uint32_t *a, uint32_t n) {
    for (uint32_t i = 1; i < n; i++) {
        uint32_t v = a[i], j = i;
        while (j > 0 && a[j - 1U] > v) { a[j] = a[j - 1U]; j--; }
        a[j] = v;
    }
}

static void record_base_word(stage2_stats_t *st, const uint32_t *pts, uint32_t w) {
    uint32_t tmp[MAX_W];
    for (uint32_t i = 0; i < w; i++) tmp[i] = pts[i];
    sort_u32(tmp, w);
    if (st->least_base_w == 0 || w < st->least_base_w) {
        st->least_base_w = w;
        memcpy(st->least_base_pts, tmp, w * sizeof(uint32_t));
    } else if (w == st->least_base_w) {
        for (uint32_t i = 0; i < w; i++) {
            if (tmp[i] != st->least_base_pts[i]) {
                if (tmp[i] < st->least_base_pts[i]) memcpy(st->least_base_pts, tmp, w * sizeof(uint32_t));
                break;
            }
        }
    }
}

static void record_accepted_lift(const stage2_ctx_t *C, stage2_stats_t *st, const uint32_t *cols, uint32_t w, int slack_kind) {
    uint32_t tmp[MAX_W];
    for (uint32_t i = 0; i < w; i++) {
        if (cols[i] >= C->n_kept) die("accepted lift column %u out of range", cols[i]);
        tmp[i] = cols[i];
    }
    sort_u32(tmp, w);
    /* Strict duplicate-column rejection! */
    for (uint32_t i = 1U; i < w; i++) {
        if (tmp[i] == tmp[i - 1U]) die("duplicate column %u in accepted lift witness", tmp[i]);
    }

    int is_harmful = 1;
    if (!C->tamper) {
        for (uint32_t r = 0; r < C->r_chk; r++) {
            const uint64_t *row = C->G0_kept + (size_t)r * C->nw_kept;
            int par = 0;
            for (uint32_t i = 0; i < w; i++) par ^= bget(row, tmp[i]);
            if (par) die("Stage 2 lift failed raw G_0 check!");
        }
        uint32_t g1_wt = 0;
        for (uint32_t r = 0; r < C->n_P; r++) {
            const uint64_t *row = C->G1_kept + (size_t)r * C->nw_kept;
            int par = 0;
            for (uint32_t i = 0; i < w; i++) par ^= bget(row, tmp[i]);
            if (par) { g1_wt = 1; break; }
        }
        is_harmful = (g1_wt > 0) ? 1 : 0;
    }
    st->accepted[w - 1U]++;
    if (is_harmful) st->harmful[w - 1U]++;
    switch (slack_kind) {
        case 0: st->acc_none++; break;
        case 1: st->acc_one_P++; break;
        case 2: st->acc_two_P++; break;
        case 3: st->acc_pair_K++; break;
        case 4: st->acc_three_P++; break;
        case 5: st->acc_one_P_and_pair_K++; break;
    }
    if (st->least_acc_w == 0 || w < st->least_acc_w) {
        st->least_acc_w = w;
        memcpy(st->least_acc_cols, tmp, w * sizeof(uint32_t));
    } else if (w == st->least_acc_w) {
        for (uint32_t i = 0; i < w; i++) {
            if (tmp[i] != st->least_acc_cols[i]) {
                if (tmp[i] < st->least_acc_cols[i]) memcpy(st->least_acc_cols, tmp, w * sizeof(uint32_t));
                break;
            }
        }
    }
}

static void stats_merge(stage2_stats_t *dst, const stage2_stats_t *src) {
    for (int i = 0; i < MAX_W; i++) {
        dst->canonical_words[i] += src->canonical_words[i];
        dst->unsearched_slack_words[i] += src->unsearched_slack_words[i];
        dst->lifts[i] += src->lifts[i];
        dst->accepted[i] += src->accepted[i];
        dst->harmful[i] += src->harmful[i];
    }
    dst->acc_none += src->acc_none;
    dst->acc_one_P += src->acc_one_P;
    dst->acc_two_P += src->acc_two_P;
    dst->acc_pair_K += src->acc_pair_K;
    dst->acc_three_P += src->acc_three_P;
    dst->acc_one_P_and_pair_K += src->acc_one_P_and_pair_K;
    if (src->least_base_w > 0) record_base_word(dst, src->least_base_pts, src->least_base_w);
    if (src->least_acc_w > 0) {
        uint32_t w = src->least_acc_w;
        if (dst->least_acc_w == 0 || w < dst->least_acc_w) {
            dst->least_acc_w = w;
            memcpy(dst->least_acc_cols, src->least_acc_cols, w * sizeof(uint32_t));
        } else if (w == dst->least_acc_w) {
            for (uint32_t i = 0; i < w; i++) {
                if (src->least_acc_cols[i] != dst->least_acc_cols[i]) {
                    if (src->least_acc_cols[i] < dst->least_acc_cols[i])
                        memcpy(dst->least_acc_cols, src->least_acc_cols, w * sizeof(uint32_t));
                    break;
                }
            }
        }
    }
}

static uint32_t next_pow2_u32(uint64_t x) {
    uint64_t p = 16;
    while (p < x) p <<= 1;
    if (p > (1ULL << 30)) die("hash table too large");
    return (uint32_t)p;
}

static inline uint64_t rotl64_e1(uint64_t x, unsigned r) {
    return (x << r) | (x >> (64U - r));
}

static inline uint64_t s512_fold64(syn512_t s) {
    return s.w[0] ^ rotl64_e1(s.w[1], 7U) ^ rotl64_e1(s.w[2], 13U) ^ rotl64_e1(s.w[3], 19U) ^
           rotl64_e1(s.w[4], 29U) ^ rotl64_e1(s.w[5], 37U) ^ rotl64_e1(s.w[6], 43U) ^ rotl64_e1(s.w[7], 53U);
}

static void stage2_init_tables(stage2_ctx_t *C) {
    uint32_t sz_p = next_pow2_u32((uint64_t)C->n_P * 4U + 16U);
    C->ht_P = xmalloc(sz_p * sizeof(ht1_slot_t));
    C->ht_P_mask = sz_p - 1U;
    for (uint32_t i = 0; i < sz_p; i++) C->ht_P[i].val = NONE32;
    for (uint32_t i = 0; i < C->n_P; i++) {
        uint64_t k = s512_fold64(C->p_syn[i]);
        uint32_t h = (uint32_t)mix64(k) & C->ht_P_mask;
        while (C->ht_P[h].val != NONE32) h = (h + 1U) & C->ht_P_mask;
        C->ht_P[h].key_w0 = k;
        C->ht_P[h].val = i;
    }

    uint32_t sz_k = next_pow2_u32((uint64_t)C->n_base * 4U + 16U);
    C->ht_K = xmalloc(sz_k * sizeof(ht1_slot_t));
    C->ht_K_mask = sz_k - 1U;
    for (uint32_t i = 0; i < sz_k; i++) C->ht_K[i].val = NONE32;
    for (uint32_t i = 0; i < C->n_base; i++) {
        uint64_t k = s512_fold64(C->allK_diff_syn[i]);
        uint32_t h = (uint32_t)mix64(k) & C->ht_K_mask;
        while (C->ht_K[h].val != NONE32) h = (h + 1U) & C->ht_K_mask;
        C->ht_K[h].key_w0 = k;
        C->ht_K[h].val = i;
    }

    C->ht_PP = NULL;
    C->ht_PP_mask = 0;
    pthread_mutex_init(&C->pp_mu, NULL);
    atomic_init(&C->pp_built, 0);
}

static void stage2_ensure_pp(stage2_ctx_t *C) {
    if (atomic_load_explicit(&C->pp_built, memory_order_acquire)) return;
    pthread_mutex_lock(&C->pp_mu);
    if (!atomic_load_explicit(&C->pp_built, memory_order_relaxed)) {
        if (C->n_P >= 2U) {
            uint64_t npp = (uint64_t)C->n_P * (uint64_t)(C->n_P - 1U) / 2U;
            uint32_t sz_pp = next_pow2_u32(npp * 2U + 16U);
            C->ht_PP = xmalloc(sz_pp * sizeof(ht2_slot_t));
            C->ht_PP_mask = sz_pp - 1U;
            for (uint32_t i = 0; i < sz_pp; i++) C->ht_PP[i].packed_ij = NONE32;
            uint64_t *pf = xmalloc(C->n_P * sizeof(uint64_t));
            for (uint32_t i = 0; i < C->n_P; i++) pf[i] = s512_fold64(C->p_syn[i]);
            for (uint32_t i = 0; i < C->n_P; i++) {
                uint64_t si = pf[i];
                for (uint32_t j = i + 1U; j < C->n_P; j++) {
                    uint64_t k = si ^ pf[j];
                    uint32_t h = (uint32_t)mix64(k) & C->ht_PP_mask;
                    while (C->ht_PP[h].packed_ij != NONE32) h = (h + 1U) & C->ht_PP_mask;
                    C->ht_PP[h].key_lo = (uint32_t)k;
                    C->ht_PP[h].packed_ij = (i << 16) | j;
                }
            }
            free(pf);
        }
        atomic_store_explicit(&C->pp_built, 1, memory_order_release);
    }
    pthread_mutex_unlock(&C->pp_mu);
}

static void stage2_free_tables(stage2_ctx_t *C) {
    free(C->ht_P);
    free(C->ht_K);
    free(C->ht_PP);
    pthread_mutex_destroy(&C->pp_mu);
}

static inline void stage2_lift_w7_noslack(const stage2_ctx_t *C, stage2_stats_t *st, const uint32_t pos[7]) {
    st->canonical_words[6]++;
    st->lifts[6] += 128ULL;
    uint32_t pts[7];
    for (int i = 0; i < 7; i++) pts[i] = C->R_pts[pos[i]];
    if (st->least_base_w == 0 || st->least_base_w >= 7U) record_base_word(st, pts, 7U);

    uint64_t base0 = s512_fold64(C->k_c0_syn[pos[0]]) ^ s512_fold64(C->k_c0_syn[pos[1]]) ^ s512_fold64(C->k_c0_syn[pos[2]]) ^
                     s512_fold64(C->k_c0_syn[pos[3]]) ^ s512_fold64(C->k_c0_syn[pos[4]]) ^ s512_fold64(C->k_c0_syn[pos[5]]) ^
                     s512_fold64(C->k_c0_syn[pos[6]]);
    uint64_t d0 = s512_fold64(C->k_diff_syn[pos[0]]), d1 = s512_fold64(C->k_diff_syn[pos[1]]), d2 = s512_fold64(C->k_diff_syn[pos[2]]);
    uint64_t d3 = s512_fold64(C->k_diff_syn[pos[3]]), d4 = s512_fold64(C->k_diff_syn[pos[4]]), d5 = s512_fold64(C->k_diff_syn[pos[5]]), d6 = s512_fold64(C->k_diff_syn[pos[6]]);

    uint64_t cur = base0;
    uint32_t gmask = 0;
    for (uint32_t hi = 0; hi < 16U; hi++) {
        uint64_t v0 = cur;
        uint64_t v1 = v0 ^ d0;
        uint64_t v2 = v1 ^ d1;
        uint64_t v3 = v2 ^ d0;
        uint64_t v4 = v3 ^ d2;
        uint64_t v5 = v4 ^ d0;
        uint64_t v6 = v5 ^ d1;
        uint64_t v7 = v6 ^ d0;
        if ((v0 == 0ULL) | (v1 == 0ULL) | (v2 == 0ULL) | (v3 == 0ULL) |
            (v4 == 0ULL) | (v5 == 0ULL) | (v6 == 0ULL) | (v7 == 0ULL)) {
            static const uint32_t lo_gray[8] = {0U, 1U, 3U, 2U, 6U, 7U, 5U, 4U};
            uint64_t vs[8] = {v0, v1, v2, v3, v4, v5, v6, v7};
            for (int k = 0; k < 8; k++) {
                if (vs[k] == 0ULL) {
                    uint32_t m = gmask ^ lo_gray[k];
                    syn512_t full = s512_zero();
                    uint32_t cols[7];
                    for (int i = 0; i < 7; i++) {
                        if ((m >> (uint32_t)i) & 1U) {
                            full = s512_xor(full, C->k_c1_syn[pos[i]]);
                            cols[i] = C->k_col1[pos[i]];
                        } else {
                            full = s512_xor(full, C->k_c0_syn[pos[i]]);
                            cols[i] = C->k_col0[pos[i]];
                        }
                    }
                    if (s512_is_zero(full)) record_accepted_lift(C, st, cols, 7U, 0);
                }
            }
        }
        if (hi < 15U) {
            uint32_t b = (uint32_t)__builtin_ctz(hi + 1U);
            uint64_t dd[4] = {d3, d4, d5, d6};
            cur ^= dd[b];
            gmask ^= 1U << (3U + b);
        }
    }
}

static void stage2_lift_general(stage2_ctx_t *C, stage2_stats_t *st, const uint32_t *pos, uint32_t w) {
    uint32_t max_slack = (C->max_weight > w) ? (C->max_weight - w) : 0U;
    uint32_t searched_slack = (max_slack > MAX_STAGE2_SLACK) ? MAX_STAGE2_SLACK : max_slack;
    if (max_slack > MAX_STAGE2_SLACK) st->unsearched_slack_words[w - 1U]++;
    if (searched_slack >= 2U) stage2_ensure_pp(C);
    st->canonical_words[w - 1U]++;
    st->lifts[w - 1U] += lifts_per_word_u64(C->n_P, C->n_base, w, searched_slack);

    uint32_t pts[MAX_W];
    for (uint32_t i = 0; i < w; i++) pts[i] = C->R_pts[pos[i]];
    if (st->least_base_w == 0 || w <= st->least_base_w) record_base_word(st, pts, w);

    syn512_t cur = s512_zero();
    for (uint32_t i = 0; i < w; i++) cur = s512_xor(cur, C->k_c0_syn[pos[i]]);

    uint32_t n_masks = 1U << w;
    uint32_t mask = 0;
    for (uint32_t step = 0; step < n_masks; step++) {
        uint32_t base_cols[MAX_W];
        for (uint32_t i = 0; i < w; i++)
            base_cols[i] = ((mask >> i) & 1U) ? C->k_col1[pos[i]] : C->k_col0[pos[i]];

        /* Slack 0 */
        if (s512_is_zero(cur)) record_accepted_lift(C, st, base_cols, w, 0);

        /* Slack 1: one kept copy of P */
        uint64_t cur_f = s512_fold64(cur);
        if (max_slack >= 1U) {
            uint64_t k = cur_f;
            uint32_t h = (uint32_t)mix64(k) & C->ht_P_mask;
            while (C->ht_P[h].val != NONE32) {
                if (C->ht_P[h].key_w0 == k) {
                    uint32_t pi = C->ht_P[h].val;
                    if (s512_eq(C->p_syn[pi], cur)) {
                        uint32_t cols[MAX_W + 3];
                        memcpy(cols, base_cols, w * sizeof(uint32_t));
                        cols[w] = C->p_col[pi];
                        record_accepted_lift(C, st, cols, w + 1U, 1);
                    }
                }
                h = (h + 1U) & C->ht_P_mask;
            }
        }

        /* Slack 2: two kept copies of P, or both copies of one further K */
        if (max_slack >= 2U) {
            if (C->ht_PP) {
                uint64_t k = cur_f;
                uint32_t klo = (uint32_t)k;
                uint32_t h = (uint32_t)mix64(k) & C->ht_PP_mask;
                while (C->ht_PP[h].packed_ij != NONE32) {
                    if (C->ht_PP[h].key_lo == klo) {
                        uint32_t pi = C->ht_PP[h].packed_ij >> 16, pj = C->ht_PP[h].packed_ij & 0xFFFFU;
                        if (s512_eq(s512_xor(C->p_syn[pi], C->p_syn[pj]), cur)) {
                            uint32_t cols[MAX_W + 3];
                            memcpy(cols, base_cols, w * sizeof(uint32_t));
                            cols[w] = C->p_col[pi];
                            cols[w + 1U] = C->p_col[pj];
                            record_accepted_lift(C, st, cols, w + 2U, 2);
                        }
                    }
                    h = (h + 1U) & C->ht_PP_mask;
                }
            }
            {
                uint64_t k = cur_f;
                uint32_t h = (uint32_t)mix64(k) & C->ht_K_mask;
                while (C->ht_K[h].val != NONE32) {
                    if (C->ht_K[h].key_w0 == k) {
                        uint32_t kp = C->ht_K[h].val;
                        uint32_t kpt = C->allK_pts[kp];
                        int in_u = 0;
                        for (uint32_t i = 0; i < w; i++) if (pts[i] == kpt) { in_u = 1; break; }
                        if (!in_u && s512_eq(C->allK_diff_syn[kp], cur)) {
                            uint32_t cols[MAX_W + 3];
                            memcpy(cols, base_cols, w * sizeof(uint32_t));
                            cols[w] = C->allK_col0[kp];
                            cols[w + 1U] = C->allK_col1[kp];
                            record_accepted_lift(C, st, cols, w + 2U, 3);
                        }
                    }
                    h = (h + 1U) & C->ht_K_mask;
                }
            }
        }

        /* Slack 3: three kept copies of P, or one kept copy of P + both copies of one further K */
        if (max_slack >= 3U) {
            for (uint32_t p0 = 0; p0 < C->n_P; p0++) {
                syn512_t rem = s512_xor(cur, C->p_syn[p0]);
                uint64_t k = s512_fold64(rem);
                uint32_t klo = (uint32_t)k;
                if (C->ht_PP) {
                    uint32_t h = (uint32_t)mix64(k) & C->ht_PP_mask;
                    while (C->ht_PP[h].packed_ij != NONE32) {
                        if (C->ht_PP[h].key_lo == klo) {
                            uint32_t p1 = C->ht_PP[h].packed_ij >> 16, p2 = C->ht_PP[h].packed_ij & 0xFFFFU;
                            if (p0 < p1 && s512_eq(s512_xor(C->p_syn[p1], C->p_syn[p2]), rem)) {
                                uint32_t cols[MAX_W + 3];
                                memcpy(cols, base_cols, w * sizeof(uint32_t));
                                cols[w] = C->p_col[p0];
                                cols[w + 1U] = C->p_col[p1];
                                cols[w + 2U] = C->p_col[p2];
                                record_accepted_lift(C, st, cols, w + 3U, 4);
                            }
                        }
                        h = (h + 1U) & C->ht_PP_mask;
                    }
                }
                {
                    uint32_t h = (uint32_t)mix64(k) & C->ht_K_mask;
                    while (C->ht_K[h].val != NONE32) {
                        if (C->ht_K[h].key_w0 == k) {
                            uint32_t kp = C->ht_K[h].val;
                            uint32_t kpt = C->allK_pts[kp];
                            int in_u = 0;
                            for (uint32_t i = 0; i < w; i++) if (pts[i] == kpt) { in_u = 1; break; }
                            if (!in_u && s512_eq(C->allK_diff_syn[kp], rem)) {
                                uint32_t cols[MAX_W + 3];
                                memcpy(cols, base_cols, w * sizeof(uint32_t));
                                cols[w] = C->p_col[p0];
                                cols[w + 1U] = C->allK_col0[kp];
                                cols[w + 2U] = C->allK_col1[kp];
                                record_accepted_lift(C, st, cols, w + 3U, 5);
                            }
                        }
                        h = (h + 1U) & C->ht_K_mask;
                    }
                }
            }
        }

        if (step + 1U < n_masks) {
            uint32_t bit = (uint32_t)__builtin_ctz(step + 1U);
            mask ^= 1U << bit;
            cur = s512_xor(cur, C->k_diff_syn[pos[bit]]);
        }
    }
}

/* ------------------------------------------------------------------------------------ Stage 1 Weights 1..4 (Sorted Pair Array) */

typedef struct {
    syn256_t syn;
    uint32_t ij;
} pair_rec_t;

static int cmp_pair_rec(const void *a, const void *b) {
    const pair_rec_t *x = (const pair_rec_t *)a, *y = (const pair_rec_t *)b;
    int c = s256_cmp(x->syn, y->syn);
    if (c != 0) return c;
    return (x->ij > y->ij) - (x->ij < y->ij);
}

static void search_w1_to_w4(const syn256_t *syn_D, uint32_t nR, const uint8_t *is_anchor,
                            uint32_t W, stage2_ctx_t *S2, stage2_stats_t *st, uint64_t all_cnt[4]) {
    memset(all_cnt, 0, 4 * sizeof(uint64_t));
    for (uint32_t i = 0; i < nR; i++) {
        if (s256_is_zero(syn_D[i])) {
            all_cnt[0]++;
            if (is_anchor[i]) { uint32_t p[1] = {i}; stage2_lift_general(S2, st, p, 1U); }
        }
    }
    if (W < 2U) return;

    pair_rec_t *sing = xmalloc(nR * sizeof(pair_rec_t));
    for (uint32_t i = 0; i < nR; i++) sing[i] = (pair_rec_t){syn_D[i], i};
    qsort(sing, nR, sizeof(pair_rec_t), cmp_pair_rec);

    for (uint32_t i = 0; i < nR; ) {
        uint32_t j = i + 1U;
        while (j < nR && s256_eq(sing[j].syn, sing[i].syn)) j++;
        for (uint32_t a = i; a < j; a++) {
            for (uint32_t b = a + 1U; b < j; b++) {
                all_cnt[1]++;
                uint32_t p0 = sing[a].ij, p1 = sing[b].ij;
                if (is_anchor[p0]) { uint32_t p[2] = {p0, p1}; stage2_lift_general(S2, st, p, 2U); }
            }
        }
        i = j;
    }
    if (W < 3U) { free(sing); return; }

    size_t np = (size_t)nR * (size_t)(nR - 1U) / 2U;
    pair_rec_t *pairs = xmalloc(np * sizeof(pair_rec_t));
    size_t idx = 0;
    for (uint32_t i = 0; i < nR; i++) {
        syn256_t si = syn_D[i];
        for (uint32_t j = i + 1U; j < nR; j++) {
            pairs[idx++] = (pair_rec_t){s256_xor(si, syn_D[j]), (i << 16) | j};
        }
    }
    qsort(pairs, np, sizeof(pair_rec_t), cmp_pair_rec);

    for (size_t u = 0; u < np; u++) {
        syn256_t target = pairs[u].syn;
        uint32_t i = pairs[u].ij >> 16, j = pairs[u].ij & 0xFFFFU;
        uint32_t lo = 0, hi = nR;
        while (lo < hi) {
            uint32_t mid = lo + ((hi - lo) >> 1);
            if (s256_cmp(sing[mid].syn, target) < 0) lo = mid + 1U;
            else hi = mid;
        }
        while (lo < nR && s256_eq(sing[lo].syn, target)) {
            uint32_t k = sing[lo].ij;
            if (k > j) {
                all_cnt[2]++;
                if (is_anchor[i]) { uint32_t p[3] = {i, j, k}; stage2_lift_general(S2, st, p, 3U); }
            }
            lo++;
        }
    }
    free(sing);
    if (W < 4U) { free(pairs); return; }

    for (size_t i = 0; i < np; ) {
        size_t j = i + 1U;
        while (j < np && s256_eq(pairs[j].syn, pairs[i].syn)) j++;
        if (j - i > 1U) {
            for (size_t a = i; a < j; a++) {
                uint32_t i1 = pairs[a].ij >> 16, j1 = pairs[a].ij & 0xFFFFU;
                for (size_t b = a + 1U; b < j; b++) {
                    uint32_t i2 = pairs[b].ij >> 16, j2 = pairs[b].ij & 0xFFFFU;
                    if (j1 < i2) {
                        all_cnt[3]++;
                        if (is_anchor[i1]) { uint32_t p[4] = {i1, j1, i2, j2}; stage2_lift_general(S2, st, p, 4U); }
                    }
                }
            }
        }
        i = j;
    }
    free(pairs);
}

/* ------------------------------------------------------------------------------------ Stage 1 Weights 5..7 (Chained Buckets + max_t1_hi) */

typedef struct {
    uint32_t next;
    uint64_t t123;
} chain_node_t;

typedef struct {
    uint32_t nR, r_R, W, t_sz;
    uint32_t pass_bits, n_passes, idx_bits, n_idx, idx_mask;
    const syn256_t *syn_D;
    uint32_t *sbeta, *sidx;
    uint32_t *anchors;
    uint32_t n_anchors;
    const uint8_t *is_anchor;

    uint32_t *sstart;
    uint16_t *scol;
    uint32_t *bstart;
    uint16_t *pi_arr, *pj_arr;
    uint32_t *pidx_arr;

    stage2_ctx_t *S2;
    atomic_uint *next_pass, *done_passes;
    uint8_t *pass_done;
    int progress;
    double t0;
} mitm_ctx_t;

typedef struct {
    const mitm_ctx_t *M;
    uint64_t table_items;
    uint64_t queries[4];
    stage2_stats_t s2;
    int completed;
} mitm_worker_t;

void *engine1_pass_worker(void *arg) {
    mitm_worker_t *W = (mitm_worker_t *)arg;
    const mitm_ctx_t *M = W->M;
    uint32_t nR = M->nR, n_idx = M->n_idx, idx_mask = M->idx_mask;
    const syn256_t *syn = M->syn_D;
    const uint32_t *sbeta = M->sbeta, *sidx = M->sidx;
    const uint32_t *bstart = M->bstart;
    const uint16_t *pi = M->pi_arr, *pj = M->pj_arr;
    const uint32_t *pidx = M->pidx_arr;

    uint8_t *max_t1_hi = xcalloc(n_idx, sizeof(uint8_t));
    uint32_t *head = xcalloc(n_idx, sizeof(uint32_t));
    uint32_t touched_cap = 65536U, nodes_cap = 65536U;
    uint32_t *touched = xmalloc(touched_cap * sizeof(uint32_t));
    chain_node_t *nodes = xmalloc(nodes_cap * sizeof(chain_node_t));

    for (;;) {
        uint32_t pass = atomic_fetch_add(M->next_pass, 1U);
        if (pass >= M->n_passes) break;

        uint32_t n_nodes = 0, n_touched = 0;

        if (M->t_sz == 2U) {
            uint32_t bs = bstart[pass], be = bstart[pass + 1U];
            for (uint32_t r = be; r > bs; r--) {
                uint32_t idx = r - 1U;
                uint32_t t1 = pi[idx], t2 = pj[idx];
                uint32_t key = pidx[idx];
                if (head[key] == 0U) {
                    if (n_touched == touched_cap) { touched_cap *= 2U; touched = realloc(touched, touched_cap * sizeof(uint32_t)); if (!touched) die("oom"); }
                    touched[n_touched++] = key;
                }
                uint8_t hi_v = (uint8_t)((t1 >> 5) + 1U);
                if (hi_v > max_t1_hi[key]) max_t1_hi[key] = hi_v;
                if (n_nodes == nodes_cap) { nodes_cap *= 2U; nodes = realloc(nodes, nodes_cap * sizeof(chain_node_t)); if (!nodes) die("oom"); }
                nodes[n_nodes].next = head[key];
                nodes[n_nodes].t123 = (uint64_t)t1 | ((uint64_t)t2 << 16);
                n_nodes++;
                head[key] = n_nodes;
            }
            W->table_items += n_nodes;

            for (uint32_t a = 0; a < M->n_anchors; a++) {
                uint32_t q0 = M->anchors[a];
                uint32_t blk = pass ^ sbeta[q0];
                uint32_t bs2 = bstart[blk], be2 = bstart[blk + 1U];
                uint32_t k0 = sidx[q0];
                syn256_t s0 = syn[q0];
                for (uint32_t idx = bs2; idx < be2 && pi[idx] > (uint16_t)q0; idx++) {
                    W->queries[2]++;
                    uint32_t q1 = pi[idx], q2 = pj[idx];
                    uint32_t key = (k0 ^ pidx[idx]) & idx_mask;
                    if (max_t1_hi[key] > (uint8_t)(q2 >> 5)) {
                        syn256_t qsyn = s256_xor(s256_xor(s0, syn[q1]), syn[q2]);
                        uint32_t cur = head[key];
                        while (cur) {
                            uint64_t td = nodes[cur - 1U].t123;
                            uint32_t t1 = (uint32_t)(td & 0xFFFFU);
                            if (t1 <= q2) break;
                            uint32_t t2 = (uint32_t)((td >> 16) & 0xFFFFU);
                            if (s256_eq(s256_xor(syn[t1], syn[t2]), qsyn)) {
                                uint32_t pos[5] = {q0, q1, q2, t1, t2};
                                stage2_lift_general(M->S2, &W->s2, pos, 5U);
                            }
                            cur = nodes[cur - 1U].next;
                        }
                    }
                }
            }
        } else {
            for (uint32_t t1 = 0; t1 < nR; t1++) {
                uint32_t blk = pass ^ sbeta[t1];
                uint32_t bs = bstart[blk], be = bstart[blk + 1U];
                uint32_t k1 = sidx[t1];
                uint8_t hi_v = (uint8_t)((t1 >> 5) + 1U);
                for (uint32_t idx = bs; idx < be && pi[idx] > (uint16_t)t1; idx++) {
                    uint32_t key = (k1 ^ pidx[idx]) & idx_mask;
                    if (head[key] == 0U) {
                        if (n_touched == touched_cap) { touched_cap *= 2U; touched = realloc(touched, touched_cap * sizeof(uint32_t)); if (!touched) die("oom"); }
                        touched[n_touched++] = key;
                    }
                    max_t1_hi[key] = hi_v;
                    if (n_nodes == nodes_cap) { nodes_cap *= 2U; nodes = realloc(nodes, nodes_cap * sizeof(chain_node_t)); if (!nodes) die("oom"); }
                    nodes[n_nodes].next = head[key];
                    nodes[n_nodes].t123 = (uint64_t)t1 | ((uint64_t)pi[idx] << 16) | ((uint64_t)pj[idx] << 32);
                    n_nodes++;
                    head[key] = n_nodes;
                }
            }
            W->table_items += n_nodes;

            /* Weight 5 (|Q| = 1) */
            for (uint32_t a = 0; a < M->n_anchors; a++) {
                uint32_t q0 = M->anchors[a];
                uint32_t need_b = pass ^ sbeta[q0];
                uint32_t ss = M->sstart[need_b], se = M->sstart[need_b + 1U];
                if (ss == se) continue;
                uint32_t k0 = sidx[q0];
                syn256_t s0 = syn[q0];
                for (uint32_t u = ss; u < se; u++) {
                    uint32_t q1 = M->scol[u];
                    if (q1 <= q0) continue;
                    W->queries[1]++;
                    uint32_t key = (k0 ^ sidx[q1]) & idx_mask;
                    if (max_t1_hi[key] > (uint8_t)(q1 >> 5)) {
                        syn256_t qsyn = s256_xor(s0, syn[q1]);
                        uint32_t cur = head[key];
                        while (cur) {
                            uint64_t td = nodes[cur - 1U].t123;
                            uint32_t t1 = (uint32_t)(td & 0xFFFFU);
                            if (t1 <= q1) break;
                            uint32_t t2 = (uint32_t)((td >> 16) & 0xFFFFU);
                            uint32_t t3 = (uint32_t)(td >> 32);
                            if (s256_eq(s256_xor(s256_xor(syn[t1], syn[t2]), syn[t3]), qsyn)) {
                                uint32_t pos[5] = {q0, q1, t1, t2, t3};
                                stage2_lift_general(M->S2, &W->s2, pos, 5U);
                            }
                            cur = nodes[cur - 1U].next;
                        }
                    }
                }
            }

            /* Weight 6 (|Q| = 2) */
            for (uint32_t a = 0; a < M->n_anchors; a++) {
                uint32_t q0 = M->anchors[a];
                uint32_t blk = pass ^ sbeta[q0];
                uint32_t bs = bstart[blk], be = bstart[blk + 1U];
                uint32_t k0 = sidx[q0];
                syn256_t s0 = syn[q0];
                for (uint32_t idx = bs; idx < be && pi[idx] > (uint16_t)q0; idx++) {
                    W->queries[2]++;
                    uint32_t q2 = pj[idx];
                    uint32_t key = (k0 ^ pidx[idx]) & idx_mask;
                    if (max_t1_hi[key] > (uint8_t)(q2 >> 5)) {
                        uint32_t q1 = pi[idx];
                        syn256_t qsyn = s256_xor(s256_xor(s0, syn[q1]), syn[q2]);
                        uint32_t cur = head[key];
                        while (cur) {
                            uint64_t td = nodes[cur - 1U].t123;
                            uint32_t t1 = (uint32_t)(td & 0xFFFFU);
                            if (t1 <= q2) break;
                            uint32_t t2 = (uint32_t)((td >> 16) & 0xFFFFU);
                            uint32_t t3 = (uint32_t)(td >> 32);
                            if (s256_eq(s256_xor(s256_xor(syn[t1], syn[t2]), syn[t3]), qsyn)) {
                                uint32_t pos[6] = {q0, q1, q2, t1, t2, t3};
                                stage2_lift_general(M->S2, &W->s2, pos, 6U);
                            }
                            cur = nodes[cur - 1U].next;
                        }
                    }
                }
            }

            /* Weight 7 (|Q| = 3) */
            if (M->W >= 7U) {
                for (uint32_t a = 0; a < M->n_anchors; a++) {
                    uint32_t q0 = M->anchors[a];
                    uint32_t b0 = pass ^ sbeta[q0], k0 = sidx[q0];
                    uint64_t s0_w0 = syn[q0].w[0];
                    for (uint32_t q1 = q0 + 1U; q1 < nR; q1++) {
                        uint32_t blk = b0 ^ sbeta[q1];
                        uint32_t bs = bstart[blk], be = bstart[blk + 1U];
                        uint32_t k01 = k0 ^ sidx[q1];
                        uint64_t s01_w0 = s0_w0 ^ syn[q1].w[0];
                        if (q1 + 3U < nR) {
                            uint32_t nb = bstart[b0 ^ sbeta[q1 + 3U]];
                            __builtin_prefetch(pi + nb);
                            __builtin_prefetch(pj + nb);
                            __builtin_prefetch(pidx + nb);
                        }
                        for (uint32_t idx = bs; idx < be && pi[idx] > (uint16_t)q1; idx++) {
                            W->queries[3]++;
                            uint32_t key = (k01 ^ pidx[idx]) & idx_mask;
                            uint32_t q3 = pj[idx];
                            if (max_t1_hi[key] > (uint8_t)(q3 >> 5)) {
                                uint32_t q2 = pi[idx];
                                uint64_t qsyn_w0 = s01_w0 ^ syn[q2].w[0] ^ syn[q3].w[0];
                                uint32_t cur = head[key];
                                while (cur) {
                                    uint64_t td = nodes[cur - 1U].t123;
                                    uint32_t t1 = (uint32_t)(td & 0xFFFFU);
                                    if (t1 <= q3) break;
                                    uint32_t t2 = (uint32_t)((td >> 16) & 0xFFFFU);
                                    uint32_t t3 = (uint32_t)(td >> 32);
                                    if ((syn[t1].w[0] ^ syn[t2].w[0] ^ syn[t3].w[0]) == qsyn_w0) {
                                        syn256_t full_q = s256_xor(s256_xor(syn[q0], syn[q1]), s256_xor(syn[q2], syn[q3]));
                                        syn256_t full_t = s256_xor(s256_xor(syn[t1], syn[t2]), syn[t3]);
                                        if (s256_eq(full_q, full_t)) {
                                            uint32_t pos[7] = {q0, q1, q2, q3, t1, t2, t3};
                                            stage2_lift_w7_noslack(M->S2, &W->s2, pos);
                                        }
                                    }
                                    cur = nodes[cur - 1U].next;
                                }
                            }
                        }
                    }
                }
            }
        }

        for (uint32_t i = 0; i < n_touched; i++) {
            uint32_t k = touched[i];
            max_t1_hi[k] = 0U;
            head[k] = 0U;
        }
        M->pass_done[pass] = 1U;
        uint32_t d = atomic_fetch_add(M->done_passes, 1U) + 1U;
        uint32_t step = M->n_passes >= 20U ? M->n_passes / 20U : 1U;
        if (M->progress && (d % step == 0U || d == M->n_passes))
            fprintf(stderr, "[engine1] progress: %u / %u passes (%.1f s)\n", d, M->n_passes, now_sec() - M->t0);
    }

    free(nodes);
    free(touched);
    free(head);
    free(max_t1_hi);
    W->completed = 1;
    return NULL;
}

/* ------------------------------------------------------------------------------------ Main */

static void print_u32_list(FILE *fp, const uint32_t *a, uint32_t n) {
    fputc('[', fp);
    for (uint32_t i = 0; i < n; i++) {
        if (i) fputs(", ", fp);
        fprintf(fp, "%u", a[i]);
    }
    fputc(']', fp);
}

static void print_u64_list(FILE *fp, const uint64_t *a, uint32_t n) {
    fputc('[', fp);
    for (uint32_t i = 0; i < n; i++) {
        if (i) fputs(", ", fp);
        fprintf(fp, "%" PRIu64, a[i]);
    }
    fputc(']', fp);
}

static void invert_gf2_block(const uint8_t *M, uint8_t *inv, uint32_t bs) {
    uint8_t A[8], I[8];
    for (uint32_t i = 0; i < bs; i++) { A[i] = M[i]; I[i] = (uint8_t)(1U << i); }
    for (uint32_t col = 0; col < bs; col++) {
        int32_t piv = -1;
        for (uint32_t r = col; r < bs; r++) if ((A[r] >> col) & 1U) { piv = (int32_t)r; break; }
        if (piv < 0) die("singular block pivot matrix");
        if ((uint32_t)piv != col) {
            uint8_t ta = A[col]; A[col] = A[piv]; A[piv] = ta;
            uint8_t ti = I[col]; I[col] = I[piv]; I[piv] = ti;
        }
        for (uint32_t r = 0; r < bs; r++) {
            if (r != col && ((A[r] >> col) & 1U)) {
                A[r] ^= A[col];
                I[r] ^= I[col];
            }
        }
    }
    for (uint32_t i = 0; i < bs; i++) inv[i] = I[i];
}

static void rref_cols_m4ri_fwd(uint64_t *mat, uint32_t nrows, uint32_t nw,
                               const uint32_t *cols, uint32_t ncols, const char *err_msg) {
    uint8_t *cb = xmalloc(nrows);
    uint8_t *orig_cb = xmalloc(nrows);
    uint64_t *R_rows = xmalloc((size_t)8U * nw * sizeof(uint64_t));
    uint64_t *T = xmalloc((size_t)256U * nw * sizeof(uint64_t));
    for (uint32_t b0 = 0; b0 < ncols; b0 += 8U) {
        uint32_t bs = (ncols - b0 < 8U) ? (ncols - b0) : 8U;
        for (uint32_t r = 0; r < nrows; r++) {
            uint8_t v = 0;
            const uint64_t *row = mat + (size_t)r * nw;
            for (uint32_t j = 0; j < bs; j++) {
                if (bget(row, cols[b0 + j])) v |= (uint8_t)(1U << j);
            }
            cb[r] = v;
            orig_cb[r] = v;
        }
        for (uint32_t j = 0; j < bs; j++) {
            uint32_t target = b0 + j;
            uint32_t found = target;
            while (found < nrows && !((cb[found] >> j) & 1U)) found++;
            if (found == nrows) die("%s (failed at %u)", err_msg, b0 + j);
            if (found != target) {
                uint64_t *ra = mat + (size_t)target * nw;
                uint64_t *rb = mat + (size_t)found * nw;
                for (uint32_t w = 0; w < nw; w++) { uint64_t tmp = ra[w]; ra[w] = rb[w]; rb[w] = tmp; }
                uint8_t tc = cb[target]; cb[target] = cb[found]; cb[found] = tc;
                uint8_t to = orig_cb[target]; orig_cb[target] = orig_cb[found]; orig_cb[found] = to;
            }
            uint8_t pv = cb[target];
            for (uint32_t r = 0; r < nrows; r++) {
                if (r != target && ((cb[r] >> j) & 1U)) cb[r] ^= pv;
            }
        }
        uint8_t M[8], inv[8];
        for (uint32_t j = 0; j < bs; j++) M[j] = orig_cb[b0 + j];
        invert_gf2_block(M, inv, bs);
        for (uint32_t j = 0; j < bs; j++) {
            uint64_t *dst = R_rows + (size_t)j * nw;
            memset(dst, 0, (size_t)nw * sizeof(uint64_t));
            for (uint32_t a = 0; a < bs; a++) {
                if ((inv[j] >> a) & 1U) bxor(dst, mat + (size_t)(b0 + a) * nw, nw);
            }
        }
        uint32_t tsz = 1U << bs;
        memset(T, 0, (size_t)nw * sizeof(uint64_t));
        for (uint32_t mask = 1U; mask < tsz; mask++) {
            uint32_t lsb = (uint32_t)__builtin_ctz(mask);
            uint32_t prev = mask ^ (1U << lsb);
            const uint64_t *src = T + (size_t)prev * nw;
            const uint64_t *add = R_rows + (size_t)lsb * nw;
            uint64_t *dst = T + (size_t)mask * nw;
            for (uint32_t w = 0; w < nw; w++) dst[w] = src[w] ^ add[w];
        }
        for (uint32_t r = 0; r < nrows; r++) {
            if (r >= b0 && r < b0 + bs) continue;
            uint8_t m = orig_cb[r];
            if (m) bxor(mat + (size_t)r * nw, T + (size_t)m * nw, nw);
        }
        for (uint32_t j = 0; j < bs; j++) {
            memcpy(mat + (size_t)(b0 + j) * nw, R_rows + (size_t)j * nw, (size_t)nw * sizeof(uint64_t));
        }
    }
    free(T); free(R_rows); free(orig_cb); free(cb);
}

int main(int argc, char **argv) {
    const char *design_path = NULL, *json_out = NULL, *tamper_slack_str = "none";
    int max_weight = 7, nt = 3, do_moments = 0, tamper_w4 = 0, tamper_w7 = 0, progress = 0;
    uint32_t pass_bits_opt = 0;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--design") == 0 && i + 1 < argc) design_path = argv[++i];
        else if (strcmp(argv[i], "--json-out") == 0 && i + 1 < argc) json_out = argv[++i];
        else if (strcmp(argv[i], "--max-weight") == 0 && i + 1 < argc) max_weight = atoi(argv[++i]);
        else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) nt = atoi(argv[++i]);
        else if (strcmp(argv[i], "--pass-bits") == 0 && i + 1 < argc) pass_bits_opt = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--check-moments") == 0) do_moments = 1;
        else if (strcmp(argv[i], "--tamper-w4") == 0) tamper_w4 = 1;
        else if (strcmp(argv[i], "--tamper-w7") == 0) tamper_w7 = 1;
        else if (strcmp(argv[i], "--tamper-slack") == 0 && i + 1 < argc) tamper_slack_str = argv[++i];
        else if (strcmp(argv[i], "--progress") == 0) progress = 1;
        else die("unknown argument '%s'", argv[i]);
    }
    if (!design_path) die("missing --design");
    if (max_weight < 4 || max_weight > MAX_W) die("--max-weight must be in 4..7");
    if (nt < 1 || nt > MAX_THREADS) die("--threads must be in 1..%d", MAX_THREADS);
    if (tamper_w4 && tamper_w7) die("cannot specify both --tamper-w4 and --tamper-w7");

    int tamper_slack_id = 0, tamper_slack_wt = 0;
    if (strcmp(tamper_slack_str, "none") == 0) { tamper_slack_id = 0; tamper_slack_wt = 0; }
    else if (strcmp(tamper_slack_str, "P") == 0) { tamper_slack_id = 1; tamper_slack_wt = 1; }
    else if (strcmp(tamper_slack_str, "PP") == 0) { tamper_slack_id = 2; tamper_slack_wt = 2; }
    else if (strcmp(tamper_slack_str, "K") == 0) { tamper_slack_id = 3; tamper_slack_wt = 2; }
    else if (strcmp(tamper_slack_str, "PPP") == 0) { tamper_slack_id = 4; tamper_slack_wt = 3; }
    else if (strcmp(tamper_slack_str, "PK") == 0) { tamper_slack_id = 5; tamper_slack_wt = 3; }
    else die("unknown --tamper-slack '%s'", tamper_slack_str);
    if (tamper_w7 && tamper_slack_id != 0) die("--tamper-w7 requires --tamper-slack none");

    double t_total0 = now_sec();
    design_t D = load_design(design_path);
    uint32_t N = 1U << (uint32_t)D.L;
    uint32_t n_parent = 2U * N;
    uint32_t k = D.n_P;
    if (D.n_Q != 0U || D.s != 0) die("two-stage mode requires s = 0 (no double punctures)");
    uint32_t n_kept = n_parent - k;

    /* 1. Build parent W = {(a, a+b) : a in RM(r, L), b in RM(2, L)} in ascending monomial order */
    uint32_t *mons_A = xmalloc(N * sizeof(uint32_t));
    uint32_t *mons_B = xmalloc(N * sizeof(uint32_t));
    uint32_t dim_A = 0, dim_B = 0;
    for (uint32_t m = 0; m < N; m++) {
        uint32_t pc = (uint32_t)__builtin_popcount(m);
        if (pc <= (uint32_t)D.r) mons_A[dim_A++] = m;
        if (pc <= 2U) mons_B[dim_B++] = m;
    }
    uint32_t N_rows = dim_A + dim_B;
    uint32_t nw_par = (n_parent + 63U) / 64U;
    uint64_t *Wmat = xcalloc((size_t)N_rows * nw_par, sizeof(uint64_t));
    for (uint32_t i = 0; i < dim_A; i++) {
        uint64_t *row = Wmat + (size_t)i * nw_par;
        for (uint32_t x = 0; x < N; x++) {
            if ((x & mons_A[i]) == mons_A[i]) { bset(row, x); bset(row, N + x); }
        }
    }
    for (uint32_t i = 0; i < dim_B; i++) {
        uint64_t *row = Wmat + (size_t)(dim_A + i) * nw_par;
        for (uint32_t x = 0; x < N; x++) {
            if ((x & mons_B[i]) == mons_B[i]) bset(row, N + x);
        }
    }

    /* Forward 8-bit block Gauss-Jordan (M4RI) elimination on punctured coords {(h[i], P[i])} */
    uint32_t *punc_coords = xmalloc(k * sizeof(uint32_t));
    uint8_t *is_punc = xcalloc(n_parent, 1);
    for (uint32_t i = 0; i < k; i++) {
        punc_coords[i] = (uint32_t)D.h[i] * N + D.P[i];
        is_punc[punc_coords[i]] = 1;
    }
    rref_cols_m4ri_fwd(Wmat, N_rows, nw_par, punc_coords, k, "punctured coordinates not independent in W");
    uint32_t r_chk = N_rows - k;
    if (r_chk == 0U || r_chk > 512U) die("r_chk=%u out of supported range [1, 512]", r_chk);

    /* Verify entry-by-entry G_1 = I_k and G_0 = 0 on punctured coordinates */
    int g1_g0_ok = 1;
    for (uint32_t r = 0; r < N_rows; r++) {
        for (uint32_t i = 0; i < k; i++) {
            int want = (r == i) ? 1 : 0;
            if (bget(Wmat + (size_t)r * nw_par, punc_coords[i]) != want) g1_g0_ok = 0;
        }
    }
    if (!g1_g0_ok) die("G1=I / G0=0 verification failed");

    uint32_t *kept_of_par = xmalloc(n_parent * sizeof(uint32_t));
    uint32_t *par_of_kept = xmalloc(n_kept * sizeof(uint32_t));
    uint32_t kc = 0;
    for (uint32_t c = 0; c < n_parent; c++) {
        if (!is_punc[c]) { kept_of_par[c] = kc; par_of_kept[kc] = c; kc++; }
        else kept_of_par[c] = NONE32;
    }
    if (kc != n_kept) die("kept column count mismatch");

    uint32_t nw_kept = (n_kept + 63U) / 64U;
    uint64_t *Gall_kept = xcalloc((size_t)N_rows * nw_kept, sizeof(uint64_t));
    for (uint32_t r = 0; r < N_rows; r++) {
        for (uint32_t j = 0; j < n_kept; j++) {
            if (bget(Wmat + (size_t)r * nw_par, par_of_kept[j]))
                bset(Gall_kept + (size_t)r * nw_kept, j);
        }
    }
    const uint64_t *G1_kept = Gall_kept;
    const uint64_t *G0_kept = Gall_kept + (size_t)k * nw_kept;
    free(Wmat);

    /* 2. Build base code A_0 via forward 8-bit block Gauss-Jordan on A = RM(r, L) */
    uint32_t nw_N = (N + 63U) / 64U;
    uint64_t *Amat = xcalloc((size_t)dim_A * nw_N, sizeof(uint64_t));
    for (uint32_t i = 0; i < dim_A; i++) {
        for (uint32_t x = 0; x < N; x++) if ((x & mons_A[i]) == mons_A[i]) bset(Amat + (size_t)i * nw_N, x);
    }
    rref_cols_m4ri_fwd(Amat, dim_A, nw_N, D.P, k, "H1 violated: rank(A|_P) < |P|");
    uint32_t rank_A_on_P = k;
    uint32_t delta = dim_A - k;
    if (delta == 0U) die("delta == 0 unsupported");
    const uint64_t *A0_rows = Amat + (size_t)k * nw_N;

    /* Verify every folded base check (h | h) lies in rowspace(G_0) */
    echelon_t G0_ech = echelon_build(G0_kept, r_chk, n_kept);
    if (G0_ech.rank != r_chk) die("G0 rank mismatch");
    int fold_ok = 1;
    uint64_t *fvec = xmalloc(nw_kept * sizeof(uint64_t));
    for (uint32_t r = 0; r < delta; r++) {
        memset(fvec, 0, nw_kept * sizeof(uint64_t));
        const uint64_t *hrow = A0_rows + (size_t)r * nw_N;
        for (uint32_t x = 0; x < N; x++) {
            if (!bget(hrow, x)) continue;
            if (kept_of_par[x] != NONE32) bset(fvec, kept_of_par[x]);
            if (kept_of_par[N + x] != NONE32) bset(fvec, kept_of_par[N + x]);
        }
        if (!echelon_contains(&G0_ech, fvec)) fold_ok = 0;
    }
    free(fvec);
    if (!fold_ok) die("folded base checks not in rowspace(G_0)");

    uint8_t *in_P = xcalloc(N, 1);
    int32_t *h_of_pt = xmalloc(N * sizeof(int32_t));
    for (uint32_t x = 0; x < N; x++) h_of_pt[x] = -1;
    for (uint32_t i = 0; i < k; i++) { in_P[D.P[i]] = 1; h_of_pt[D.P[i]] = (int32_t)D.h[i]; }
    uint32_t n_base = N - k;

    /* 2b. Localization polynomial f in RM(loc_max_deg, L) verification */
    uint8_t *f_val = xcalloc(N, 1); /* 0 on Z(f), 1 outside Z(f); when not localized, 0 everywhere so R = K */
    uint8_t *in_R = xcalloc(N, 1);
    uint32_t n_loc_base = 0;
    int loc_verified = 0;
    uint32_t loc_fb_checked = 0;
    if (D.loc_declared) {
        /* Evaluate f(x) via fast Mobius transform from ANF coefficients (ascending bit order) */
        for (uint32_t i = 0; i < D.n_loc_mons; i++) f_val[D.loc_mons[i]] = 1;
        for (int b = 0; b < D.L; b++) {
            uint32_t step = 1U << (uint32_t)b;
            for (uint32_t start = 0; start < N; start += (step << 1)) {
                for (uint32_t off = 0; off < step; off++) f_val[start + step + off] ^= f_val[start + off];
            }
        }
        /* Verify f|_P = 0 */
        for (uint32_t i = 0; i < k; i++) {
            if (f_val[D.P[i]] != 0) die("localization polynomial f does not vanish on P[%u]=%u", i, D.P[i]);
        }
        /* Verify f * m in rowspace(A_0) for every monomial m of RM(2, L) */
        echelon_t A0_ech_loc = echelon_build(A0_rows, delta, N);
        uint64_t *prod = xmalloc(nw_N * sizeof(uint64_t));
        for (uint32_t i = 0; i < dim_B; i++) {
            memset(prod, 0, nw_N * sizeof(uint64_t));
            uint32_t m = mons_B[i];
            for (uint32_t x = 0; x < N; x++) {
                if (f_val[x] && ((x & m) == m)) bset(prod, x);
            }
            if (!echelon_contains(&A0_ech_loc, prod))
                die("f * RM(2, L) membership in rowspace(A_0) failed at basis %u", i);
            loc_fb_checked++;
        }
        free(prod);
        echelon_free(&A0_ech_loc);
        for (uint32_t x = 0; x < N; x++) {
            if (!in_P[x] && f_val[x] == 0) { in_R[x] = 1; n_loc_base++; }
        }
        if (n_loc_base == 0U) die("empty localized base R");
        loc_verified = 1;
    } else {
        for (uint32_t x = 0; x < N; x++) {
            if (!in_P[x]) { in_R[x] = 1; n_loc_base++; }
        }
    }

    /* 3. Verify slack-column injectivity on reconstructed G_0 and B = RM(2, L) */
    uint32_t nw_b = (dim_B + 63U) / 64U;
    uint32_t nw_s = (r_chk + 63U) / 64U;
    uint32_t nw_j = (dim_B + r_chk + 63U) / 64U;
    uint64_t *mat_beta = xcalloc((size_t)N * nw_b, sizeof(uint64_t));
    uint64_t *mat_slk = xcalloc((size_t)N * nw_s, sizeof(uint64_t));
    uint64_t *mat_joint = xcalloc((size_t)N * nw_j, sizeof(uint64_t));
    for (uint32_t x = 0; x < N; x++) {
        for (uint32_t i = 0; i < dim_B; i++) {
            if ((x & mons_B[i]) == mons_B[i]) {
                bset(mat_beta + (size_t)x * nw_b, i);
                bset(mat_joint + (size_t)x * nw_j, i);
            }
        }
        uint32_t c0 = kept_of_par[x], c1 = kept_of_par[N + x];
        for (uint32_t r = 0; r < r_chk; r++) {
            const uint64_t *row = G0_kept + (size_t)r * nw_kept;
            int bit = in_P[x] ? bget(row, (c0 != NONE32) ? c0 : c1) : (bget(row, c0) ^ bget(row, c1));
            if (bit) {
                bset(mat_slk + (size_t)x * nw_s, r);
                bset(mat_joint + (size_t)x * nw_j, dim_B + r);
            }
        }
    }
    uint32_t rk_beta = gf2_rank_rows(mat_beta, N, dim_B);
    uint32_t rk_slk = gf2_rank_rows(mat_slk, N, r_chk);
    uint32_t rk_joint = gf2_rank_rows(mat_joint, N, dim_B + r_chk);
    free(mat_beta); free(mat_slk); free(mat_joint);
    int slack_inj = (rk_beta == dim_B && rk_slk == dim_B && rk_joint == dim_B) ? 1 : 0;
    if (!slack_inj) die("slack-column injectivity failed (%u, %u, %u vs %u)", rk_beta, rk_slk, rk_joint, dim_B);

    /* 4. Symmetry group G verification & BFS closure */
    int aut_verified = 0;
    uint32_t aut_order = 1, max_kept_orb = 1, n_kept_orbs = n_kept;
    uint32_t max_R_orb = 1, n_R_orbs = n_loc_base;
    uint32_t *R_pts = xmalloc(n_loc_base * sizeof(uint32_t));
    uint8_t *is_anchor = xcalloc(n_loc_base, 1);
    uint32_t *anchors = xmalloc(n_loc_base * sizeof(uint32_t));
    uint32_t n_anchors = 0;

    /* For G-orbit-reduced moments, also track canonical P-order and P-anchors */
    uint32_t *P_perm_idx = xmalloc(k * sizeof(uint32_t));
    uint8_t *is_P_anchor = xcalloc(k, 1);
    uint32_t n_P_anchors = 0;
    for (uint32_t i = 0; i < k; i++) { P_perm_idx[i] = i; is_P_anchor[i] = 1; }
    n_P_anchors = k;

    if (D.aut_declared) {
        echelon_t Gall_ech = echelon_build(Gall_kept, N_rows, n_kept);
        echelon_t A0_ech = echelon_build(A0_rows, delta, N);
        uint32_t mask_lo = (1U << (uint32_t)D.aut_field_bits) - 1U;
        uint32_t *gens[2];
        gens[0] = xmalloc(N * sizeof(uint32_t));
        gens[1] = xmalloc(N * sizeof(uint32_t));
        int ng = 0;
        if (D.aut_mul_g != 1U) {
            for (uint32_t x = 0; x < N; x++)
                gens[ng][x] = (x & ~mask_lo) | gf_mul(x & mask_lo, D.aut_mul_g, D.aut_field_bits, D.gf_poly);
            ng++;
        }
        if (D.aut_frobenius > 0) {
            for (uint32_t x = 0; x < N; x++)
                gens[ng][x] = (x & ~mask_lo) | gf_frob(x & mask_lo, D.aut_frobenius, D.aut_field_bits, D.gf_poly);
            ng++;
        }
        uint64_t *tmp_k = xmalloc(nw_kept * sizeof(uint64_t));
        uint64_t *tmp_N = xmalloc(nw_N * sizeof(uint64_t));
        /* Build point -> index in P for explicit G_1 equivariance check */
        int32_t *pidx_of_pt = xmalloc(N * sizeof(int32_t));
        for (uint32_t x = 0; x < N; x++) pidx_of_pt[x] = -1;
        for (uint32_t i = 0; i < k; i++) pidx_of_pt[D.P[i]] = (int32_t)i;

        for (int gi = 0; gi < ng; gi++) {
            for (uint32_t x = 0; x < N; x++) {
                uint32_t y = gens[gi][x];
                if (in_P[x] != in_P[y] || h_of_pt[x] != h_of_pt[y] || f_val[x] != f_val[y])
                    die("generator %d does not preserve (P, h, f)", gi);
            }
            for (uint32_t r = 0; r < r_chk; r++) {
                memset(tmp_k, 0, nw_kept * sizeof(uint64_t));
                const uint64_t *row = G0_kept + (size_t)r * nw_kept;
                for (uint32_t j = 0; j < n_kept; j++) {
                    if (!bget(row, j)) continue;
                    uint32_t pc = par_of_kept[j], c = pc / N, x = pc % N;
                    bset(tmp_k, kept_of_par[c * N + gens[gi][x]]);
                }
                if (!echelon_contains(&G0_ech, tmp_k)) die("generator %d does not preserve rowspace(G0)", gi);
            }
            for (uint32_t r = 0; r < k; r++) {
                memset(tmp_k, 0, nw_kept * sizeof(uint64_t));
                const uint64_t *row = G1_kept + (size_t)r * nw_kept;
                for (uint32_t j = 0; j < n_kept; j++) {
                    if (!bget(row, j)) continue;
                    uint32_t pc = par_of_kept[j], c = pc / N, x = pc % N;
                    bset(tmp_k, kept_of_par[c * N + gens[gi][x]]);
                }
                /* Verify g(r_p) + r_{g(p)} in rowspace(G_0) explicitly! */
                int32_t target_r = pidx_of_pt[gens[gi][D.P[r]]];
                if (target_r < 0) die("generator %d mapped P outside P", gi);
                bxor(tmp_k, G1_kept + (size_t)target_r * nw_kept, nw_kept);
                if (!echelon_contains(&G0_ech, tmp_k))
                    die("generator %d failed G_1 equivariance mod rowspace(G_0) at row %u", gi, r);
            }
            for (uint32_t r = 0; r < delta; r++) {
                memset(tmp_N, 0, nw_N * sizeof(uint64_t));
                const uint64_t *row = A0_rows + (size_t)r * nw_N;
                for (uint32_t x = 0; x < N; x++) if (bget(row, x)) bset(tmp_N, gens[gi][x]);
                if (!echelon_contains(&A0_ech, tmp_N)) die("generator %d does not preserve rowspace(A0)", gi);
            }
        }
        free(pidx_of_pt); free(tmp_k); free(tmp_N);
        echelon_free(&Gall_ech); echelon_free(&A0_ech);
        aut_verified = 1;

        /* BFS group closure */
        uint32_t gcap = 256U;
        uint32_t *g_elems = xmalloc((size_t)gcap * N * sizeof(uint32_t));
        for (uint32_t x = 0; x < N; x++) g_elems[x] = x;
        aut_order = 1U;
        for (uint32_t head = 0; head < aut_order; head++) {
            for (int gi = 0; gi < ng; gi++) {
                uint32_t sig[16];
                for (int b = 0; b < D.L; b++) sig[b] = gens[gi][g_elems[(size_t)head * N + (1U << (uint32_t)b)]];
                int dup = 0;
                for (uint32_t k_i = 0; k_i < aut_order; k_i++) {
                    int eq = 1;
                    for (int b = 0; b < D.L; b++) if (g_elems[(size_t)k_i * N + (1U << (uint32_t)b)] != sig[b]) { eq = 0; break; }
                    if (eq) { dup = 1; break; }
                }
                if (!dup) {
                    if (aut_order == gcap) { gcap *= 2U; g_elems = realloc(g_elems, (size_t)gcap * N * sizeof(uint32_t)); if (!g_elems) die("oom"); }
                    for (uint32_t x = 0; x < N; x++) g_elems[(size_t)aut_order * N + x] = gens[gi][g_elems[(size_t)head * N + x]];
                    aut_order++;
                }
            }
        }
        free(gens[0]); free(gens[1]);

        /* Kept-column orbits */
        uint8_t *vis_k = xcalloc(n_kept, 1);
        n_kept_orbs = 0; max_kept_orb = 0;
        for (uint32_t j = 0; j < n_kept; j++) {
            if (vis_k[j]) continue;
            uint32_t sz = 0, pc = par_of_kept[j], c = pc / N, x = pc % N;
            for (uint32_t g = 0; g < aut_order; g++) {
                uint32_t j2 = kept_of_par[c * N + g_elems[(size_t)g * N + x]];
                if (!vis_k[j2]) { vis_k[j2] = 1; sz++; }
            }
            n_kept_orbs++;
            if (sz > max_kept_orb) max_kept_orb = sz;
        }
        free(vis_k);

        /* Canonical orbit order on R (decreasing orbit size, then ascending min_pt) */
        typedef struct { uint32_t *pts; uint32_t len, min_pt; } orb_t;
        orb_t *rorbs = xmalloc(n_loc_base * sizeof(orb_t));
        uint8_t *vis_pt = xcalloc(N, 1);
        n_R_orbs = 0; max_R_orb = 0;
        for (uint32_t x = 0; x < N; x++) {
            if (!in_R[x] || vis_pt[x]) continue;
            uint32_t *pts = xmalloc(aut_order * sizeof(uint32_t));
            uint32_t sz = 0;
            for (uint32_t g = 0; g < aut_order; g++) {
                uint32_t y = g_elems[(size_t)g * N + x];
                if (!vis_pt[y]) { vis_pt[y] = 1; pts[sz++] = y; }
            }
            sort_u32(pts, sz);
            rorbs[n_R_orbs++] = (orb_t){pts, sz, pts[0]};
            if (sz > max_R_orb) max_R_orb = sz;
        }
        free(vis_pt);
        for (uint32_t a = 0; a < n_R_orbs; a++) {
            for (uint32_t b = a + 1U; b < n_R_orbs; b++) {
                if (rorbs[b].len > rorbs[a].len || (rorbs[b].len == rorbs[a].len && rorbs[b].min_pt < rorbs[a].min_pt)) {
                    orb_t sw = rorbs[a]; rorbs[a] = rorbs[b]; rorbs[b] = sw;
                }
            }
        }
        uint32_t pos = 0;
        for (uint32_t a = 0; a < n_R_orbs; a++) {
            is_anchor[pos] = 1;
            anchors[n_anchors++] = pos;
            for (uint32_t j = 0; j < rorbs[a].len; j++) R_pts[pos++] = rorbs[a].pts[j];
            free(rorbs[a].pts);
        }
        free(rorbs);

        /* Canonical orbit order on P (for orbit-reduced M_3!) */
        int32_t *pidx_of = xmalloc(N * sizeof(int32_t));
        for (uint32_t x = 0; x < N; x++) pidx_of[x] = -1;
        for (uint32_t i = 0; i < k; i++) pidx_of[D.P[i]] = (int32_t)i;
        orb_t *porbs = xmalloc(k * sizeof(orb_t));
        uint8_t *vis_p = xcalloc(N, 1);
        uint32_t n_porbs = 0;
        for (uint32_t i = 0; i < k; i++) {
            uint32_t x = D.P[i];
            if (vis_p[x]) continue;
            uint32_t *pts = xmalloc(aut_order * sizeof(uint32_t));
            uint32_t sz = 0;
            for (uint32_t g = 0; g < aut_order; g++) {
                uint32_t y = g_elems[(size_t)g * N + x];
                if (!vis_p[y]) { vis_p[y] = 1; pts[sz++] = y; }
            }
            sort_u32(pts, sz);
            porbs[n_porbs++] = (orb_t){pts, sz, pts[0]};
        }
        free(vis_p);
        free(g_elems);
        for (uint32_t a = 0; a < n_porbs; a++) {
            for (uint32_t b = a + 1U; b < n_porbs; b++) {
                if (porbs[b].len > porbs[a].len || (porbs[b].len == porbs[a].len && porbs[b].min_pt < porbs[a].min_pt)) {
                    orb_t sw = porbs[a]; porbs[a] = porbs[b]; porbs[b] = sw;
                }
            }
        }
        memset(is_P_anchor, 0, k);
        n_P_anchors = 0;
        uint32_t ppos = 0;
        for (uint32_t a = 0; a < n_porbs; a++) {
            is_P_anchor[ppos] = 1;
            n_P_anchors++;
            for (uint32_t j = 0; j < porbs[a].len; j++) P_perm_idx[ppos++] = (uint32_t)pidx_of[porbs[a].pts[j]];
            free(porbs[a].pts);
        }
        free(porbs);
        free(pidx_of);
    } else {
        uint32_t pos = 0;
        for (uint32_t x = 0; x < N; x++) {
            if (in_R[x]) {
                is_anchor[pos] = 1;
                anchors[n_anchors++] = pos;
                R_pts[pos++] = x;
            }
        }
    }
    echelon_free(&G0_ech);

    /* 5. Exhaustive d(RM(2, L)^perp) = 8 verification */
    bperp_res_t bperp = verify_bperp_d8(D.L, D.F, D.n_F, nt);

    /* 6. Explicit witness check on raw [G_1; G_0] (with strict duplicate-column rejection!) */
    int wit_ok = 0;
    uint32_t wit_w = 0, wit_lbl_w = 0, wit_cols[16] = {0};
    if (D.n_F == 8U) {
        int all_in_P = 1;
        for (uint32_t i = 0; i < 8U; i++) {
            if (D.F[i] >= N || !in_P[D.F[i]]) { all_in_P = 0; break; }
            uint32_t kept_copy = 1U - (uint32_t)h_of_pt[D.F[i]];
            wit_cols[i] = kept_of_par[kept_copy * N + D.F[i]];
            for (uint32_t j = 0; j < i; j++) if (wit_cols[i] == wit_cols[j]) all_in_P = 0;
        }
        if (all_in_P) {
            int g0_zero = 1;
            for (uint32_t r = 0; r < r_chk; r++) {
                const uint64_t *row = G0_kept + (size_t)r * nw_kept;
                int par = 0;
                for (uint32_t i = 0; i < 8U; i++) par ^= bget(row, wit_cols[i]);
                if (par) { g0_zero = 0; break; }
            }
            uint32_t lw = 0;
            for (uint32_t r = 0; r < k; r++) {
                const uint64_t *row = G1_kept + (size_t)r * nw_kept;
                int par = 0;
                for (uint32_t i = 0; i < 8U; i++) par ^= bget(row, wit_cols[i]);
                if (par) lw++;
            }
            wit_ok = (g0_zero && lw > 0U) ? 1 : 0;
            wit_w = 8U;
            wit_lbl_w = lw;
        }
    }

    /* 7. Kept-column moments (optional --check-moments) */
    moments_res_t mom;
    memset(&mom, 0, sizeof(mom));
    if (do_moments) {
        int use_orb_red = (N_rows > 3000U && aut_verified) ? 1 : 0;
        if (use_orb_red) {
            /* Permute G_1 rows into canonical P-orbit order for orbit-reduced M3 */
            uint64_t *Gperm = xmalloc((size_t)N_rows * nw_kept * sizeof(uint64_t));
            for (uint32_t i = 0; i < k; i++)
                memcpy(Gperm + (size_t)i * nw_kept, G1_kept + (size_t)P_perm_idx[i] * nw_kept, nw_kept * sizeof(uint64_t));
            memcpy(Gperm + (size_t)k * nw_kept, G0_kept, (size_t)r_chk * nw_kept * sizeof(uint64_t));
            mom = check_moments(Gperm, N_rows, k, n_kept, 1, is_P_anchor, n_P_anchors, nt);
            free(Gperm);
        } else {
            mom = check_moments(Gall_kept, N_rows, k, n_kept, 0, is_P_anchor, n_P_anchors, nt);
        }
    }
    free(P_perm_idx);
    free(is_P_anchor);

    /* 8. Extract exact localized base code D_R = (A_0|_R)^perp via forward echelon on A_0|_R */
    uint32_t nw_R = (n_loc_base + 63U) / 64U;
    uint64_t *A0R = xcalloc((size_t)delta * nw_R, sizeof(uint64_t));
    for (uint32_t r = 0; r < delta; r++) {
        const uint64_t *hrow = A0_rows + (size_t)r * nw_N;
        uint64_t *dst = A0R + (size_t)r * nw_R;
        for (uint32_t pos = 0; pos < n_loc_base; pos++) {
            if (bget(hrow, R_pts[pos])) bset(dst, pos);
        }
    }
    echelon_t A0R_ech = echelon_build(A0R, delta, n_loc_base);
    free(A0R);
    free(Amat);
    uint32_t r_R = A0R_ech.rank;
    if (r_R == 0U || r_R > 256U) die("r_R=%u out of supported range [1, 256]", r_R);
    if (r_R > delta) die("unexpected r_R=%u > delta = %u", r_R, delta);

    syn256_t *syn_D = xcalloc(n_loc_base, sizeof(syn256_t));
    for (uint32_t pos = 0; pos < n_loc_base; pos++) {
        syn256_t s = s256_zero();
        for (uint32_t r = 0; r < r_R; r++) {
            if (bget(A0R_ech.rows + (size_t)r * nw_R, pos)) s.w[r >> 6] |= 1ULL << (r & 63U);
        }
        syn_D[pos] = s;
    }
    echelon_free(&A0R_ech);

    /* Build Stage 2 context */
    stage2_ctx_t S2;
    memset(&S2, 0, sizeof(S2));
    S2.n_P = k;
    S2.n_base = n_base;
    S2.n_loc_base = n_loc_base;
    S2.r_chk = r_chk;
    S2.max_weight = (uint32_t)max_weight;
    S2.tamper = (tamper_w4 || tamper_w7) ? 1U : 0U;
    S2.p_syn = xcalloc(k, sizeof(syn512_t));
    S2.p_col = xmalloc(k * sizeof(uint32_t));
    S2.k_c0_syn = xcalloc(n_loc_base, sizeof(syn512_t));
    S2.k_c1_syn = xcalloc(n_loc_base, sizeof(syn512_t));
    S2.k_diff_syn = xcalloc(n_loc_base, sizeof(syn512_t));
    S2.k_col0 = xmalloc(n_loc_base * sizeof(uint32_t));
    S2.k_col1 = xmalloc(n_loc_base * sizeof(uint32_t));
    S2.R_pts = R_pts;
    S2.allK_diff_syn = xcalloc(n_base, sizeof(syn512_t));
    S2.allK_col0 = xmalloc(n_base * sizeof(uint32_t));
    S2.allK_col1 = xmalloc(n_base * sizeof(uint32_t));
    S2.allK_pts = xmalloc(n_base * sizeof(uint32_t));
    S2.G0_kept = G0_kept;
    S2.G1_kept = G1_kept;
    S2.n_kept = n_kept;
    S2.nw_kept = nw_kept;

    for (uint32_t i = 0; i < k; i++) {
        uint32_t kept_copy = 1U - (uint32_t)D.h[i];
        uint32_t col = kept_of_par[kept_copy * N + D.P[i]];
        S2.p_col[i] = col;
        syn512_t s = s512_zero();
        for (uint32_t r = 0; r < r_chk; r++) {
            if (bget(G0_kept + (size_t)r * nw_kept, col)) s.w[r >> 6] |= 1ULL << (r & 63U);
        }
        S2.p_syn[i] = s;
    }
    for (uint32_t pos = 0; pos < n_loc_base; pos++) {
        uint32_t x = R_pts[pos];
        uint32_t c0 = kept_of_par[x], c1 = kept_of_par[N + x];
        S2.k_col0[pos] = c0;
        S2.k_col1[pos] = c1;
        syn512_t s0 = s512_zero(), s1 = s512_zero();
        for (uint32_t r = 0; r < r_chk; r++) {
            const uint64_t *row = G0_kept + (size_t)r * nw_kept;
            if (bget(row, c0)) s0.w[r >> 6] |= 1ULL << (r & 63U);
            if (bget(row, c1)) s1.w[r >> 6] |= 1ULL << (r & 63U);
        }
        S2.k_c0_syn[pos] = s0;
        S2.k_c1_syn[pos] = s1;
        S2.k_diff_syn[pos] = s512_xor(s0, s1);
    }
    /* Populate allK arrays: first R_pts in canonical order, then remaining K \ R */
    uint32_t ak = 0;
    for (uint32_t pos = 0; pos < n_loc_base; pos++) {
        S2.allK_pts[ak] = R_pts[pos];
        S2.allK_col0[ak] = S2.k_col0[pos];
        S2.allK_col1[ak] = S2.k_col1[pos];
        S2.allK_diff_syn[ak] = S2.k_diff_syn[pos];
        ak++;
    }
    for (uint32_t x = 0; x < N; x++) {
        if (!in_P[x] && !in_R[x]) {
            uint32_t c0 = kept_of_par[x], c1 = kept_of_par[N + x];
            S2.allK_pts[ak] = x;
            S2.allK_col0[ak] = c0;
            S2.allK_col1[ak] = c1;
            syn512_t sd = s512_zero();
            for (uint32_t r = 0; r < r_chk; r++) {
                const uint64_t *row = G0_kept + (size_t)r * nw_kept;
                if (bget(row, c0) ^ bget(row, c1)) sd.w[r >> 6] |= 1ULL << (r & 63U);
            }
            S2.allK_diff_syn[ak] = sd;
            ak++;
        }
    }
    if (ak != n_base) die("allK count mismatch");

    /* Apply tamper injection if requested */
    uint32_t tamper_base_weight = 0;
    if (tamper_w4 || tamper_w7) {
        uint32_t bw = tamper_w7 ? 7U : (uint32_t)(4 - tamper_slack_wt);
        tamper_base_weight = bw;
        if (bw + 1U >= n_loc_base || k < 3U) die("design too small for tamper");
        syn512_t slk = s512_zero();
        if (tamper_slack_id == 1) slk = S2.p_syn[0];
        else if (tamper_slack_id == 2) slk = s512_xor(S2.p_syn[0], S2.p_syn[1]);
        else if (tamper_slack_id == 3) slk = S2.k_diff_syn[bw];
        else if (tamper_slack_id == 4) slk = s512_xor(s512_xor(S2.p_syn[0], S2.p_syn[1]), S2.p_syn[2]);
        else if (tamper_slack_id == 5) slk = s512_xor(S2.p_syn[0], S2.k_diff_syn[bw]);

        syn256_t sd = s256_zero();
        syn512_t sc0 = slk, sc1 = slk;
        for (uint32_t i = 0; i + 1U < bw; i++) {
            sd = s256_xor(sd, syn_D[i]);
            sc0 = s512_xor(sc0, S2.k_c0_syn[i]);
            sc1 = s512_xor(sc1, S2.k_c1_syn[i]);
        }
        syn_D[bw - 1U] = sd;
        S2.k_c0_syn[bw - 1U] = sc0;
        S2.k_c1_syn[bw - 1U] = sc1;
        S2.k_diff_syn[bw - 1U] = s512_xor(sc0, sc1);
        S2.allK_diff_syn[bw - 1U] = S2.k_diff_syn[bw - 1U];
    }

    stage2_init_tables(&S2);

    /* 9. Run Stage 1 + Streaming Stage 2 on D_R */
    double t_s1 = now_sec();
    stage2_stats_t s2_total;
    stats_init(&s2_total);
    uint64_t all_w1_4[4] = {0, 0, 0, 0};
    search_w1_to_w4(syn_D, n_loc_base, is_anchor, (uint32_t)max_weight, &S2, &s2_total, all_w1_4);

    int anchored_ran = 0;
    uint32_t t_sz = 0, pass_bits = 0;
    uint64_t table_items = 0, table_expected = 0;
    uint64_t queries[4] = {0, 0, 0, 0}, queries_expected[4] = {0, 0, 0, 0};

    if (max_weight >= 5) {
        if (n_loc_base >= 8160U) die("n_loc_base=%u exceeds uint8 max_t1_hi bound (8160)", n_loc_base);
        anchored_ran = 1;
        t_sz = (max_weight >= 6) ? 3U : 2U;
        uint32_t eff_bits = (r_R > 64U) ? 64U : r_R;
        if (pass_bits_opt > 0U) {
            pass_bits = pass_bits_opt;
        } else if (t_sz == 3U && n_loc_base >= 2000U) {
            pass_bits = (eff_bits >= 38U) ? 16U : ((eff_bits >= 22U) ? (eff_bits - 21U) : 14U);
        } else {
            pass_bits = (eff_bits > 8U) ? 8U : ((eff_bits > 2U) ? (eff_bits - 2U) : 1U);
        }
        if (pass_bits >= eff_bits) pass_bits = (eff_bits > 1U) ? (eff_bits - 1U) : 1U;
        if (pass_bits > 20U) pass_bits = 20U;
        uint32_t rem_bits = eff_bits - pass_bits;
        uint32_t idx_bits = (rem_bits > 20U) ? 20U : rem_bits;
        if (idx_bits < 1U) idx_bits = 1U;

        uint32_t n_passes = 1U << pass_bits;
        uint32_t n_idx = 1U << idx_bits;
        uint32_t idx_mask = n_idx - 1U;

        uint32_t *sbeta = xmalloc(n_loc_base * sizeof(uint32_t));
        uint32_t *sidx = xmalloc(n_loc_base * sizeof(uint32_t));
        for (uint32_t i = 0; i < n_loc_base; i++) {
            sbeta[i] = (uint32_t)((syn_D[i].w[0] >> rem_bits) & (uint64_t)(n_passes - 1U));
            sidx[i] = (uint32_t)(syn_D[i].w[0] & (uint64_t)idx_mask);
        }

        uint32_t *sstart = xcalloc((size_t)n_passes + 1U, sizeof(uint32_t));
        for (uint32_t i = 0; i < n_loc_base; i++) sstart[sbeta[i] + 1U]++;
        for (uint32_t p = 0; p < n_passes; p++) sstart[p + 1U] += sstart[p];
        uint16_t *scol = xmalloc(n_loc_base * sizeof(uint16_t));
        {
            uint32_t *sc = xmalloc(n_passes * sizeof(uint32_t));
            memcpy(sc, sstart, n_passes * sizeof(uint32_t));
            for (uint32_t i = 0; i < n_loc_base; i++) scol[sc[sbeta[i]]++] = (uint16_t)i;
            free(sc);
        }

        uint32_t *bstart = xcalloc((size_t)n_passes + 1U, sizeof(uint32_t));
        for (uint32_t i = 0; i < n_loc_base; i++)
            for (uint32_t j = i + 1U; j < n_loc_base; j++)
                bstart[(sbeta[i] ^ sbeta[j]) + 1U]++;
        for (uint32_t p = 0; p < n_passes; p++) bstart[p + 1U] += bstart[p];
        uint32_t npairs = bstart[n_passes];
        uint16_t *pi_arr = xmalloc(npairs * sizeof(uint16_t));
        uint16_t *pj_arr = xmalloc(npairs * sizeof(uint16_t));
        uint32_t *pidx_arr = xmalloc(npairs * sizeof(uint32_t));
        uint32_t *cur = xmalloc(n_passes * sizeof(uint32_t));
        memcpy(cur, bstart, n_passes * sizeof(uint32_t));
        for (uint32_t i = n_loc_base; i > 0U; i--) {
            uint32_t ii = i - 1U, bi = sbeta[ii], ki = sidx[ii];
            for (uint32_t j = ii + 1U; j < n_loc_base; j++) {
                uint32_t pos = cur[bi ^ sbeta[j]]++;
                pi_arr[pos] = (uint16_t)ii;
                pj_arr[pos] = (uint16_t)j;
                pidx_arr[pos] = (ki ^ sidx[j]) & idx_mask;
            }
        }
        free(cur);

        atomic_uint next_pass, done_passes;
        atomic_init(&next_pass, 0U);
        atomic_init(&done_passes, 0U);
        uint8_t *pass_done = xcalloc(n_passes, 1);

        mitm_ctx_t M = {
            .nR = n_loc_base, .r_R = r_R, .W = (uint32_t)max_weight, .t_sz = t_sz,
            .pass_bits = pass_bits, .n_passes = n_passes, .idx_bits = idx_bits, .n_idx = n_idx, .idx_mask = idx_mask,
            .syn_D = syn_D, .sbeta = sbeta, .sidx = sidx, .anchors = anchors, .n_anchors = n_anchors,
            .is_anchor = is_anchor, .sstart = sstart, .scol = scol, .bstart = bstart, .pi_arr = pi_arr, .pj_arr = pj_arr, .pidx_arr = pidx_arr,
            .S2 = &S2, .next_pass = &next_pass, .done_passes = &done_passes, .pass_done = pass_done,
            .progress = progress, .t0 = now_sec()
        };

        mitm_worker_t workers[MAX_THREADS];
        for (int t = 0; t < nt; t++) {
            memset(&workers[t], 0, sizeof(workers[t]));
            workers[t].M = &M;
            stats_init(&workers[t].s2);
        }
        if (run_workers(engine1_pass_worker, workers, sizeof(mitm_worker_t), nt, "engine1_pass_worker") != 0)
            die("anchored search workers failed");

        for (uint32_t p = 0; p < n_passes; p++) if (pass_done[p] != 1U) die("pass %u did not run", p);
        for (int t = 0; t < nt; t++) {
            if (!workers[t].completed) die("worker %d incomplete", t);
            table_items += workers[t].table_items;
            for (int q = 0; q < 4; q++) queries[q] += workers[t].queries[q];
            stats_merge(&s2_total, &workers[t].s2);
        }

        table_expected = binom_u64(n_loc_base, t_sz);
        if (table_items != table_expected)
            die("table_items mismatch: %" PRIu64 " vs expected %" PRIu64, table_items, table_expected);
        for (uint32_t a = 0; a < n_anchors; a++) {
            uint64_t rem = (uint64_t)(n_loc_base - 1U - anchors[a]);
            if (t_sz == 2U) {
                queries_expected[2] += binom_u64(rem, 2U);
            } else {
                queries_expected[1] += rem;
                queries_expected[2] += binom_u64(rem, 2U);
                if (max_weight >= 7) queries_expected[3] += binom_u64(rem, 3U);
            }
        }
        for (int q = 0; q < 4; q++) {
            if (queries[q] != queries_expected[q])
                die("queries[%d] mismatch: %" PRIu64 " vs expected %" PRIu64, q, queries[q], queries_expected[q]);
        }
        free(pass_done); free(pidx_arr); free(pj_arr); free(pi_arr); free(bstart); free(scol); free(sstart); free(sidx); free(sbeta);
    }
    double search_sec = now_sec() - t_s1;

    uint64_t total_unsearched_slack = 0;
    for (uint32_t w = 1U; w <= (uint32_t)max_weight; w++) {
        uint64_t cw = s2_total.canonical_words[w - 1U];
        uint32_t req_slack = (uint32_t)max_weight - w;
        uint32_t searched_slack = (req_slack > MAX_STAGE2_SLACK) ? MAX_STAGE2_SLACK : req_slack;
        uint64_t exp_l = cw ? cw * lifts_per_word_u64(k, n_base, w, searched_slack) : 0ULL;
        if (s2_total.lifts[w - 1U] != exp_l)
            die("lift count mismatch at w=%u: %" PRIu64 " vs %" PRIu64, w, s2_total.lifts[w - 1U], exp_l);
        uint64_t exp_unsearched = (req_slack > MAX_STAGE2_SLACK) ? cw : 0ULL;
        if (s2_total.unsearched_slack_words[w - 1U] != exp_unsearched)
            die("unsearched slack count mismatch at w=%u", w);
        total_unsearched_slack += s2_total.unsearched_slack_words[w - 1U];
    }

    int d_ge[10];
    for (int j = 5; j <= 9; j++) d_ge[j] = -1;
    for (int j = 5; j <= 9; j++) {
        int bad_below = 0;
        int incomplete_below = 0;
        for (int w = 1; w < j && w <= max_weight; w++) {
            if (s2_total.harmful[w - 1] > 0ULL) bad_below = 1;
            if (s2_total.canonical_words[w - 1] > 0ULL && (uint32_t)(j - 1 - w) > MAX_STAGE2_SLACK)
                incomplete_below = 1;
        }
        if (bad_below) d_ge[j] = 0;
        else if (j > 8 && wit_ok && wit_w == 8U) d_ge[j] = 0;
        else if (incomplete_below) d_ge[j] = -1;
        else if (j - 1 <= max_weight && j - 1 < bperp.distance) d_ge[j] = 1;
    }

    double elapsed_sec = now_sec() - t_total0;

    FILE *out = json_out ? open_output_nofollow(json_out) : stdout;
    fprintf(out, "{\n");
    fprintf(out, "  \"schema\": \"msd_phase12_verify_v1\",\n");
    fprintf(out, "  \"engine\": \"%s\",\n", ENGINE_NAME);
    fprintf(out, "  \"algorithm\": \"%s\",\n", ENGINE_ALGO);
    fprintf(out, "  \"family\": \"uuv_rm2\",\n");
    fprintf(out, "  \"mode\": \"%s\",\n", D.loc_declared ? "localized-two-stage" : "two-stage");
    fprintf(out, "  \"L\": %d,\n  \"r\": %d,\n  \"s\": %d,\n", D.L, D.r, D.s);
    fprintf(out, "  \"n\": %u,\n  \"k\": %u,\n  \"r_chk\": %u,\n  \"n_parent\": %u,\n", n_kept, k, r_chk, n_parent);
    fprintf(out, "  \"dim_A\": %u,\n  \"dim_B\": %u,\n", dim_A, dim_B);
    fprintf(out, "  \"G1_identity_and_G0_zero_on_punctures\": %s,\n", g1_g0_ok ? "true" : "false");
    fprintf(out, "  \"aut_declared\": %s,\n  \"aut_group_verified\": %s,\n  \"aut_field_bits\": %d,\n  \"aut_group_order\": %u,\n",
            D.aut_declared ? "true" : "false", aut_verified ? "true" : "false", D.aut_field_bits, aut_order);
    fprintf(out, "  \"max_kept_orbit_size\": %u,\n  \"aut_kept_orbits\": %u,\n", max_kept_orb, n_kept_orbs);
    fprintf(out, "  \"base\": {\n");
    fprintf(out, "    \"n_base\": %u,\n    \"n_loc_base\": %u,\n    \"delta\": %u,\n    \"r_loc_checks\": %u,\n    \"n_P\": %u,\n",
            n_base, n_loc_base, delta, r_R, k);
    fprintf(out, "    \"localized\": %s,\n    \"loc_max_deg\": %d,\n    \"loc_monomials_count\": %u,\n    \"loc_fb_in_A0_checked\": %u,\n    \"loc_verified\": %s,\n",
            D.loc_declared ? "true" : "false", D.loc_declared ? D.loc_max_deg : -1, D.n_loc_mons, loc_fb_checked,
            (D.loc_declared ? (loc_verified ? "true" : "false") : "false"));
    fprintf(out, "    \"rank_A_on_P\": %u,\n    \"hyp_rank_A_on_P_full\": true,\n", rank_A_on_P);
    fprintf(out, "    \"double_punctures\": 0,\n    \"hyp_no_double_punctures\": true,\n");
    fprintf(out, "    \"fold_rows_checked\": %u,\n    \"fold_rows_in_G0_rowspace\": %s,\n", delta, fold_ok ? "true" : "false");
    fprintf(out, "    \"slack_beta_rank\": %u,\n    \"slack_syn_rank\": %u,\n    \"slack_joint_rank\": %u,\n    \"slack_injective\": %s,\n",
            rk_beta, rk_slk, rk_joint, slack_inj ? "true" : "false");
    fprintf(out, "    \"bperp_dim_B\": %u,\n    \"bperp_points\": %u,\n    \"bperp_generators_verified\": %u,\n",
            bperp.dim_B, bperp.points, bperp.gens_verified);
    fprintf(out, "    \"bperp_orbit_chain\": "); print_u32_list(out, bperp.orbit_chain, 4U); fprintf(out, ",\n");
    fprintf(out, "    \"bperp_lookups\": %" PRIu64 ",\n    \"bperp_zero_sum_sets_weight_le_7\": %" PRIu64 ",\n",
            bperp.lookups, bperp.zero_sum_le7);
    fprintf(out, "    \"bperp_weight8_flat_verified\": %s,\n    \"bperp_distance\": %d,\n",
            bperp.flat_verified ? "true" : "false", bperp.distance);
    fprintf(out, "    \"aut_group_verified\": %s,\n    \"aut_group_order\": %u,\n    \"max_orbit_size\": %u,\n    \"orbits\": %u,\n",
            aut_verified ? "true" : "false", aut_order, max_R_orb, n_R_orbs);
    fprintf(out, "    \"hypotheses_verified\": %s\n",
            (fold_ok && slack_inj && bperp.distance == 8 && (!D.loc_declared || loc_verified)) ? "true" : "false");
    fprintf(out, "  },\n");
    fprintf(out, "  \"tamper_w4\": %s,\n  \"tamper_w7\": %s,\n  \"tamper_slack\": \"%s\",\n  \"tamper_base_weight\": %u,\n",
            tamper_w4 ? "true" : "false", tamper_w7 ? "true" : "false", tamper_slack_str, tamper_base_weight);
    fprintf(out, "  \"base_words_all_w1_to_w4\": "); print_u64_list(out, all_w1_4, 4U); fprintf(out, ",\n");
    fprintf(out, "  \"base_words\": "); print_u64_list(out, s2_total.canonical_words, MAX_W); fprintf(out, ",\n");
    for (int j = 5; j <= 9; j++) {
        fprintf(out, "  \"d_ge_%d\": %s,\n", j, d_ge[j] == 1 ? "true" : (d_ge[j] == 0 ? "false" : "null"));
    }
    fprintf(out, "  \"explicit_witness_verified\": %s,\n  \"explicit_witness_weight\": %u,\n  \"explicit_witness_label_weight\": %u,\n",
            wit_ok ? "true" : "false", wit_w, wit_lbl_w);
    fprintf(out, "  \"explicit_witness_cols\": "); print_u32_list(out, wit_cols, wit_ok ? wit_w : 0U); fprintf(out, ",\n");
    fprintf(out, "  \"search\": {\n");
    fprintf(out, "    \"code\": \"%s\",\n    \"columns\": %u,\n    \"syndrome_bits\": %u,\n",
            D.loc_declared ? "localized_D_R" : "base_D", n_loc_base, r_R);
    fprintf(out, "    \"orbit_reduced\": %s,\n    \"anchors\": %u,\n    \"max_weight_requested\": %d,\n",
            aut_verified ? "true" : "false", n_anchors, max_weight);
    fprintf(out, "    \"anchored_ran\": %s,\n    \"table_set_size\": %u,\n    \"pass_bits\": %u,\n",
            anchored_ran ? "true" : "false", t_sz, pass_bits);
    fprintf(out, "    \"table_items\": %" PRIu64 ",\n    \"table_items_expected\": %" PRIu64 ",\n", table_items, table_expected);
    fprintf(out, "    \"queries\": "); print_u64_list(out, queries, 4U); fprintf(out, ",\n");
    fprintf(out, "    \"queries_expected\": "); print_u64_list(out, queries_expected, 4U); fprintf(out, "\n");
    fprintf(out, "  },\n");
    fprintf(out, "  \"stage2\": {\n");
    fprintf(out, "    \"max_total_weight\": %d,\n    \"max_slack_weight\": %u,\n    \"syndrome_bits\": %u,\n",
            max_weight, MAX_STAGE2_SLACK, r_chk);
    fprintf(out, "    \"kept_copies_of_P\": %u,\n    \"base_points\": %u,\n    \"localized_base_points\": %u,\n", k, n_base, n_loc_base);
    fprintf(out, "    \"canonical_words\": "); print_u64_list(out, s2_total.canonical_words, MAX_W); fprintf(out, ",\n");
    fprintf(out, "    \"unsearched_slack_words\": "); print_u64_list(out, s2_total.unsearched_slack_words, MAX_W); fprintf(out, ",\n");
    fprintf(out, "    \"slack_coverage_complete\": %s,\n", total_unsearched_slack == 0ULL ? "true" : "false");
    fprintf(out, "    \"lifts\": "); print_u64_list(out, s2_total.lifts, MAX_W); fprintf(out, ",\n");
    fprintf(out, "    \"accepted\": "); print_u64_list(out, s2_total.accepted, MAX_W); fprintf(out, ",\n");
    fprintf(out, "    \"harmful\": "); print_u64_list(out, s2_total.harmful, MAX_W); fprintf(out, ",\n");
    fprintf(out, "    \"accepted_by_slack\": {\"none\": %" PRIu64 ", \"one_P\": %" PRIu64 ", \"two_P\": %" PRIu64 ", \"pair_K\": %" PRIu64 ", \"three_P\": %" PRIu64 ", \"one_P_and_pair_K\": %" PRIu64 "},\n",
            s2_total.acc_none, s2_total.acc_one_P, s2_total.acc_two_P, s2_total.acc_pair_K, s2_total.acc_three_P, s2_total.acc_one_P_and_pair_K);
    fprintf(out, "    \"least_accepted_weight\": %u,\n    \"least_accepted_cols\": ", s2_total.least_acc_w);
    print_u32_list(out, s2_total.least_acc_cols, s2_total.least_acc_w); fprintf(out, ",\n");
    fprintf(out, "    \"least_base_word_weight\": %u,\n    \"least_base_word_points\": ", s2_total.least_base_w);
    print_u32_list(out, s2_total.least_base_pts, s2_total.least_base_w); fprintf(out, "\n");
    fprintf(out, "  },\n");
    if (mom.ran) {
        fprintf(out, "  \"moments\": {\n");
        fprintf(out, "    \"passed\": %s,\n    \"rows\": %u,\n", mom.passed ? "true" : "false", mom.rows);
        fprintf(out, "    \"singles_checked\": %" PRIu64 ",\n    \"singles_bad\": %" PRIu64 ",\n", mom.singles_checked, mom.singles_bad);
        fprintf(out, "    \"pairs_checked\": %" PRIu64 ",\n    \"pairs_bad\": %" PRIu64 ",\n", mom.pairs_checked, mom.pairs_bad);
        fprintf(out, "    \"triples_direct\": %" PRIu64 ",\n    \"triples_checked\": %" PRIu64 ",\n    \"triples_bad\": %" PRIu64 ",\n",
                mom.triples_direct, mom.triples_covered, mom.triples_bad);
        fprintf(out, "    \"triples_mode\": \"%s\",\n    \"p_anchors\": %u\n  },\n",
                mom.orbit_reduced ? "orbit_reduced_exact" : "exhaustive", mom.p_anchors);
    } else {
        fprintf(out, "  \"moments\": null,\n");
    }
    fprintf(out, "  \"timings_sec\": {\"search_sec\": %.3f, \"moments_sec\": %.3f, \"elapsed_sec\": %.3f}\n",
            search_sec, mom.sec, elapsed_sec);
    fprintf(out, "}\n");
    if (json_out) {
        if (fclose(out) != 0) die("fclose failed on %s", json_out);
    }

    stage2_free_tables(&S2);
    free(S2.p_syn); free(S2.p_col); free(S2.k_c0_syn); free(S2.k_c1_syn); free(S2.k_diff_syn);
    free(S2.k_col0); free(S2.k_col1); free(S2.allK_diff_syn); free(S2.allK_col0); free(S2.allK_col1); free(S2.allK_pts);
    free(syn_D); free(anchors); free(is_anchor); free(R_pts);
    free(in_R); free(f_val); free(h_of_pt); free(in_P); free(Gall_kept); free(par_of_kept); free(kept_of_par);
    free(is_punc); free(punc_coords); free(mons_A); free(mons_B);
    free(D.loc_mons); free(D.P); free(D.Q); free(D.F); free(D.h);
    return 0;
}
