/*
 * msd_phase11_engine1.c -- Independent Exact Verifier Engine 1 for Phase 11 pure-T factories.
 *
 * Algorithm of Engine 1:
 *   1. Matrix builder: ascending monomial evaluation order; forward row Gauss-Jordan elimination
 *      on punctured coordinates to construct [G_1; G_0] and row elimination on A to construct
 *      the base code D = A_0^perp on K = F_2^L \ P.
 *   2. Symmetry group G: forward echelon row-space membership check on G_0, [G_1; G_0], and A_0;
 *      BFS group closure on F_2^L; canonical column order (orbits by decreasing size, ties by
 *      least point; points ascending inside each orbit).
 *   3. Reduction hypotheses: full rank of A on P, zero double punctures, folded base checks
 *      (h | h) in rowspace(G_0), slack-column injectivity (ranks of beta, slack_syn, [beta|slack_syn]),
 *      and exhaustive d(RM(2, L)^perp) = 8 via verified affine generators + orbit chain + sorted
 *      binary search.
 *   4. Kept-column triorthogonality moments M_1, M_2, M_3 (exhaustive): column-major parity
 *      accumulation for triples (i, j, l) with l > j (worker: engine1_moment_worker).
 *   5. Stage 1 + Streaming Stage 2 (weights 1..W, W <= 7):
 *      - Weights 1..min(W, 4): sorted pair array enumeration of all zero-syndrome base words;
 *        canonical words are lifted immediately.
 *      - Weights 5..W: forward anchored MITM (anchor < Q < T) with pair-bucketed pass splitting,
 *        L2-resident quantized max-index filter (uint8_t max_t1_hi) + chained linked-list buckets
 *        (exact full 64-bit syndrome check on every walk), self-join for weight 6, and streaming
 *        Stage 2 verification (worker: engine1_pass_worker).
 *      - Stage 2 slack lookups: open-addressing hash tables for P, K-both, and P-pairs (exact
 *        full 192-bit syndrome verification); 8-wide Gray-code unrolled register scan for zero-slack
 *        weight-W lifts; raw G_0/G_1 verification for every accepted lift (untampered runs).
 *   6. Fail-closed pthread_create / pthread_join checks and worker completion verification.
 */

#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdarg.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define ENGINE_NAME "msd_phase11_engine1"
#define ENGINE_ALGO "forward_gj_plus_chained_buckets_max_t1_filter_plus_open_hash_stage2_gray8"
#define MAX_THREADS 8
#define MAX_W 7
#define NONE32 0xFFFFFFFFU

typedef struct {
    uint64_t w0, w1, w2;
} syn192_t;

static inline syn192_t syn_zero(void) { return (syn192_t){0ULL, 0ULL, 0ULL}; }
static inline syn192_t syn_xor(syn192_t a, syn192_t b) { return (syn192_t){a.w0 ^ b.w0, a.w1 ^ b.w1, a.w2 ^ b.w2}; }
static inline int syn_is_zero(syn192_t a) { return (a.w0 | a.w1 | a.w2) == 0ULL; }
static inline int syn_eq(syn192_t a, syn192_t b) { return a.w0 == b.w0 && a.w1 == b.w1 && a.w2 == b.w2; }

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

/* ------------------------------------------------------------------------------------ JSON parser */

typedef struct {
    int L, r, s;
    uint32_t n_P, n_Q, n_F;
    uint32_t *P, *Q, *F;
    uint8_t *h;
    int aut_declared, aut_field_bits, aut_frobenius;
    uint32_t gf_poly, aut_mul_g;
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
    if (strcmp(fam, "uuv_rm2") != 0) die("unsupported family '%s' (expected uuv_rm2)", fam);
    free(fam);
    D.L = parse_int_key(js, "L", 1, 0);
    D.r = parse_int_key(js, "r", 1, 0);
    D.s = parse_int_key(js, "s", 0, 0);
    if (D.L < 5 || D.L > 15) die("L=%d out of supported range [5, 15]", D.L);
    if (D.r < 1 || 2 * D.r + 2 >= D.L) die("triorthogonality 2r+2 < L violated (L=%d, r=%d)", D.L, D.r);
    D.P = parse_u32_array(js, "points_P", &D.n_P, 1);
    D.Q = parse_u32_array(js, "double_puncture_Q", &D.n_Q, 0);
    D.F = parse_u32_array(js, "witness_flat_F", &D.n_F, 0);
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
        if (D.P[i] >= N) die("point P[%u]=%u >= N=%u", i, D.P[i], N);
        if (seen[D.P[i]]) die("duplicate point %u in P", D.P[i]);
        seen[D.P[i]] = 1;
    }
    free(seen);
    if (find_key(js, "aut_field_bits") != NULL) {
        D.aut_declared = 1;
        D.aut_field_bits = parse_int_key(js, "aut_field_bits", 1, 0);
        D.gf_poly = (uint32_t)parse_int_key(js, "gf_poly", 1, 0);
        D.aut_mul_g = (uint32_t)parse_int_key(js, "aut_mul_g", 1, 1);
        D.aut_frobenius = parse_int_key(js, "aut_frobenius", 0, 0);
        if (D.aut_field_bits < 1 || D.aut_field_bits > D.L) die("aut_field_bits out of range");
    }
    free(js);
    return D;
}

/* ------------------------------------------------------------------------------------ GF(2) echelon */

typedef struct {
    uint32_t nbits, nw, rank;
    uint32_t *piv_col;
    uint64_t *rows; /* rank x nw */
} echelon_t;

static echelon_t echelon_build(const uint64_t *mat, uint32_t nrows, uint32_t nbits) {
    uint32_t nw = (nbits + 63U) / 64U;
    uint64_t *copy = xmalloc((size_t)nrows * nw * sizeof(uint64_t));
    memcpy(copy, mat, (size_t)nrows * nw * sizeof(uint64_t));
    uint32_t *piv = xmalloc(nrows * sizeof(uint32_t));
    uint32_t r = 0;
    for (uint32_t c = 0; c < nbits && r < nrows; c++) {
        uint32_t p = r;
        while (p < nrows && !bget(copy + (size_t)p * nw, c)) p++;
        if (p == nrows) continue;
        if (p != r) {
            for (uint32_t w = 0; w < nw; w++) {
                uint64_t tmp = copy[(size_t)r * nw + w];
                copy[(size_t)r * nw + w] = copy[(size_t)p * nw + w];
                copy[(size_t)p * nw + w] = tmp;
            }
        }
        for (uint32_t i = r + 1U; i < nrows; i++) {
            if (bget(copy + (size_t)i * nw, c)) bxor(copy + (size_t)i * nw, copy + (size_t)r * nw, nw);
        }
        piv[r++] = c;
    }
    echelon_t E = {nbits, nw, r, piv, copy};
    return E;
}

static int echelon_contains(const echelon_t *E, const uint64_t *vec) {
    uint64_t *v = xmalloc(E->nw * sizeof(uint64_t));
    memcpy(v, vec, E->nw * sizeof(uint64_t));
    for (uint32_t i = 0; i < E->rank; i++) {
        if (bget(v, E->piv_col[i])) bxor(v, E->rows + (size_t)i * E->nw, E->nw);
    }
    uint64_t acc = 0;
    for (uint32_t w = 0; w < E->nw; w++) acc |= v[w];
    free(v);
    return acc == 0ULL;
}

static void echelon_free(echelon_t *E) {
    free(E->piv_col);
    free(E->rows);
}

static uint32_t gf2_rank_rows(const uint64_t *mat, uint32_t nrows, uint32_t nbits) {
    echelon_t E = echelon_build(mat, nrows, nbits);
    uint32_t rk = E.rank;
    echelon_free(&E);
    return rk;
}

/* ------------------------------------------------------------------------------------ d(RM(2,L)^perp)=8 */

static int cmp_u128_pair(const void *a, const void *b) {
    const uint64_t *x = (const uint64_t *)a, *y = (const uint64_t *)b;
    if (x[0] != y[0]) return (x[0] > y[0]) - (x[0] < y[0]);
    if (x[1] != y[1]) return (x[1] > y[1]) - (x[1] < y[1]);
    return (x[2] > y[2]) - (x[2] < y[2]);
}

static int bsearch_bcol(const uint64_t (*arr)[3], uint32_t n, uint64_t w0, uint64_t w1, uint32_t min_pt) {
    uint32_t lo = 0, hi = n;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2U;
        if (arr[mid][0] < w0 || (arr[mid][0] == w0 && arr[mid][1] < w1)) lo = mid + 1U;
        else hi = mid;
    }
    while (lo < n && arr[lo][0] == w0 && arr[lo][1] == w1) {
        if (arr[lo][2] >= (uint64_t)min_pt) return 1;
        lo++;
    }
    return 0;
}

typedef struct {
    uint32_t dim_B, points, gens_verified;
    uint32_t orbit_chain[4];
    uint64_t lookups, zero_sum_le7;
    int flat_verified;
    int distance;
} bperp_res_t;

static bperp_res_t verify_bperp_d8(int L, const uint32_t *F, uint32_t n_F) {
    bperp_res_t R;
    memset(&R, 0, sizeof(R));
    uint32_t N = 1U << (uint32_t)L;
    uint32_t mons[160], dim_B = 0;
    for (uint32_t m = 0; m < N; m++) {
        if (__builtin_popcount(m) <= 2) mons[dim_B++] = m;
    }
    if (dim_B > 128U) die("dim(RM(2, %d)) = %u > 128", L, dim_B);
    R.dim_B = dim_B;
    R.points = N;
    uint32_t nw = (N + 63U) / 64U;
    uint64_t *Bmat = xcalloc((size_t)dim_B * nw, sizeof(uint64_t));
    for (uint32_t i = 0; i < dim_B; i++) {
        for (uint32_t x = 0; x < N; x++) {
            if ((x & mons[i]) == mons[i]) bset(Bmat + (size_t)i * nw, x);
        }
    }
    echelon_t BE = echelon_build(Bmat, dim_B, N);
    if (BE.rank != dim_B) die("RM(2, L) rank mismatch");

    /* Verify all L translations and L*(L-1) transvections preserve rowspace(Bmat). */
    uint32_t ngens = (uint32_t)(L + L * (L - 1));
    uint32_t *perm = xmalloc(N * sizeof(uint32_t));
    uint64_t *prow = xmalloc(nw * sizeof(uint64_t));
    uint32_t gidx = 0;
    /* Translations */
    for (int i = 0; i < L; i++) {
        for (uint32_t x = 0; x < N; x++) perm[x] = x ^ (1U << (uint32_t)i);
        for (uint32_t r = 0; r < dim_B; r++) {
            memset(prow, 0, nw * sizeof(uint64_t));
            for (uint32_t x = 0; x < N; x++) if (bget(Bmat + (size_t)r * nw, x)) bset(prow, perm[x]);
            if (!echelon_contains(&BE, prow)) die("translation generator %d failed on RM(2, L)", i);
        }
        gidx++;
    }
    /* Transvections */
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

    /* Orbit chain sizes under verified generators:
     * Fix {} -> orbit of 0 (size N)
     * Fix {0} -> orbit of 1 (size N-1)
     * Fix {0, 1} -> orbit of 2 (size N-2)
     * Fix {0, 1, 2} (also fixes 3) -> orbit of 4 (size N-4)
     */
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
                    /* Check if transvection (i,j) fixes fixed[0..stage-1] */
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

    /* Build column syndromes beta(x) (128-bit) and sorted array for binary search */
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

    /* Check weights 1, 2 (from orbit transitivity: {0} and {0,1}) */
    uint64_t zcnt = 0, lookups = 0;
    if ((bcol[0][0] | bcol[0][1]) == 0ULL) zcnt++;
    if (((bcol[0][0] ^ bcol[1][0]) | (bcol[0][1] ^ bcol[1][1])) == 0ULL) zcnt++;
    /* Inside plane {0,1,2,3}: sets containing {0,1,2} are {0,1,2} and {0,1,2,3} */
    uint64_t s012_0 = bcol[0][0] ^ bcol[1][0] ^ bcol[2][0];
    uint64_t s012_1 = bcol[0][1] ^ bcol[1][1] ^ bcol[2][1];
    if ((s012_0 | s012_1) == 0ULL) zcnt++;
    if (((s012_0 ^ bcol[3][0]) | (s012_1 ^ bcol[3][1])) == 0ULL) zcnt++;
    lookups += 4;
    /* Outside plane: sets containing {0,1,2,4} plus 0, 1, 2, or 3 further points from {3, 5..N-1} */
    uint64_t base0 = s012_0 ^ bcol[4][0], base1 = s012_1 ^ bcol[4][1];
    uint32_t *rem = xmalloc(N * sizeof(uint32_t));
    uint32_t nrem = 0;
    for (uint32_t x = 3; x < N; x++) if (x != 4U) rem[nrem++] = x;
    /* +0 further (weight 4) */
    lookups++;
    if ((base0 | base1) == 0ULL) zcnt++;
    /* +1 further (weight 5): look up base in sorted */
    lookups++;
    if (bsearch_bcol(sorted, N, base0, base1, 3U)) {
        /* confirm not 4 */
        for (uint32_t i = 0; i < nrem; i++)
            if (bcol[rem[i]][0] == base0 && bcol[rem[i]][1] == base1) zcnt++;
    }
    /* +2 further (weight 6): for each i, look up base ^ rem[i] with pt > rem[i] */
    for (uint32_t i = 0; i < nrem; i++) {
        uint32_t xi = rem[i];
        uint64_t t0 = base0 ^ bcol[xi][0], t1 = base1 ^ bcol[xi][1];
        lookups++;
        if (bsearch_bcol(sorted, N, t0, t1, xi + 1U)) {
            for (uint32_t j = i + 1U; j < nrem; j++)
                if (bcol[rem[j]][0] == t0 && bcol[rem[j]][1] == t1) zcnt++;
        }
    }
    /* +3 further (weight 7): for each i < j, look up base ^ rem[i] ^ rem[j] with pt > rem[j] */
    for (uint32_t i = 0; i < nrem; i++) {
        uint32_t xi = rem[i];
        uint64_t b0i = base0 ^ bcol[xi][0], b1i = base1 ^ bcol[xi][1];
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
    R.lookups = lookups;
    R.zero_sum_le7 = zcnt;

    /* Check witness 3-flat */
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

/* ------------------------------------------------------------------------------------ Moments M1,M2,M3 */

typedef struct {
    const uint64_t *row_maj; /* N_rows x nw_col */
    const uint64_t *col_maj; /* n_cols x nw_row */
    uint32_t N_rows, n_cols, nw_col, nw_row;
    atomic_uint *next_i;
    uint64_t pairs_checked, pairs_bad, triples_checked, triples_bad;
    int completed;
} mom_job_t;

void *engine1_moment_worker(void *arg) {
    mom_job_t *J = (mom_job_t *)arg;
    uint32_t nr = J->N_rows, nwc = J->nw_col, nwr = J->nw_row;
    uint64_t *acc = xmalloc(nwr * sizeof(uint64_t));
    for (;;) {
        uint32_t i = atomic_fetch_add(J->next_i, 1U);
        if (i >= nr) break;
        const uint64_t *ri = J->row_maj + (size_t)i * nwc;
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
            /* Check all l > j in acc */
            uint32_t l_start = j + 1U;
            if (l_start < nr) {
                J->triples_checked += (uint64_t)(nr - l_start);
                uint32_t w0 = l_start >> 6, b0 = l_start & 63U;
                uint64_t first = acc[w0] >> b0;
                uint32_t bad = (uint32_t)__builtin_popcountll(first);
                for (uint32_t u = w0 + 1U; u < nwr; u++) bad += (uint32_t)__builtin_popcountll(acc[u]);
                /* Subtract any bits >= nr? No, col_maj only sets bits < nr! */
                J->triples_bad += bad;
            }
        }
    }
    free(acc);
    J->completed = 1;
    return NULL;
}

typedef struct {
    int ran, passed;
    uint32_t rows;
    uint64_t singles_checked, singles_bad, pairs_checked, pairs_bad, triples_checked, triples_bad;
    double sec;
} moments_res_t;

static moments_res_t check_moments(const uint64_t *G_all, uint32_t N_rows, uint32_t k_logical, uint32_t n_cols, int nt) {
    double t0 = now_sec();
    moments_res_t M;
    memset(&M, 0, sizeof(M));
    M.ran = 1;
    M.rows = N_rows;
    uint32_t nwc = (n_cols + 63U) / 64U;
    uint32_t nwr = (N_rows + 63U) / 64U;
    /* Singles: G_1 rows (0..k-1) have odd weight; G_0 rows (k..N_rows-1) have even weight */
    for (uint32_t i = 0; i < N_rows; i++) {
        uint32_t par = 0;
        const uint64_t *ri = G_all + (size_t)i * nwc;
        for (uint32_t w = 0; w < nwc; w++) par ^= (uint32_t)__builtin_parityll(ri[w]);
        M.singles_checked++;
        if (par != (i < k_logical ? 1U : 0U)) M.singles_bad++;
    }
    /* Column-major transpose */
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
        jobs[t].n_cols = n_cols;
        jobs[t].nw_col = nwc;
        jobs[t].nw_row = nwr;
        jobs[t].next_i = &next_i;
    }
    if (run_workers(engine1_moment_worker, jobs, sizeof(mom_job_t), nt, "engine1_moment_worker") != 0)
        die("moment workers failed");
    for (int t = 0; t < nt; t++) {
        if (!jobs[t].completed) die("moment worker %d incomplete", t);
        M.pairs_checked += jobs[t].pairs_checked;
        M.pairs_bad += jobs[t].pairs_bad;
        M.triples_checked += jobs[t].triples_checked;
        M.triples_bad += jobs[t].triples_bad;
    }
    free(col_maj);
    if (M.pairs_checked != binom_u64(N_rows, 2) || M.triples_checked != binom_u64(N_rows, 3))
        die("moment enumeration count mismatch");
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
    uint64_t key_w0;
    uint32_t packed_ij; /* NONE32 if empty; else (i << 16) | j */
} ht2_slot_t;

typedef struct {
    uint32_t n_P, n_base, r_chk, max_weight, tamper;
    syn192_t *p_syn;      /* n_P */
    uint32_t *p_col;      /* n_P (kept col index) */
    syn192_t *k_c0_syn;   /* n_base (in canonical order) */
    syn192_t *k_c1_syn;   /* n_base */
    syn192_t *k_diff_syn; /* n_base */
    uint32_t *k_col0;     /* n_base (kept col index for copy 0) */
    uint32_t *k_col1;     /* n_base (kept col index for copy 1) */
    uint32_t *K_pts;      /* n_base (point index in 0..N-1) */

    /* Raw matrices for exact recheck of accepted lifts */
    const uint64_t *G0_kept; /* r_chk x nw_kept */
    const uint64_t *G1_kept; /* n_P x nw_kept */
    uint32_t n_kept, nw_kept;

    /* Open-addressing hash tables */
    ht1_slot_t *ht_P;
    uint32_t ht_P_mask;
    ht1_slot_t *ht_K;
    uint32_t ht_K_mask;
    ht2_slot_t *ht_PP;
    uint32_t ht_PP_mask;
} stage2_ctx_t;

typedef struct {
    uint64_t canonical_words[MAX_W];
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
    st->least_acc_w = 0;
    st->least_base_w = 0;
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
    for (uint32_t i = 0; i < w; i++) tmp[i] = cols[i];
    sort_u32(tmp, w);
    int is_harmful = 1;
    if (!C->tamper) {
        /* Independent raw G_0 and G_1 check! */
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

static void stage2_build_tables(stage2_ctx_t *C, int need_pp) {
    uint32_t sz_p = next_pow2_u32((uint64_t)C->n_P * 4U + 16U);
    C->ht_P = xmalloc(sz_p * sizeof(ht1_slot_t));
    C->ht_P_mask = sz_p - 1U;
    for (uint32_t i = 0; i < sz_p; i++) C->ht_P[i].val = NONE32;
    for (uint32_t i = 0; i < C->n_P; i++) {
        uint64_t k = C->p_syn[i].w0;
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
        uint64_t k = C->k_diff_syn[i].w0;
        uint32_t h = (uint32_t)mix64(k) & C->ht_K_mask;
        while (C->ht_K[h].val != NONE32) h = (h + 1U) & C->ht_K_mask;
        C->ht_K[h].key_w0 = k;
        C->ht_K[h].val = i;
    }

    C->ht_PP = NULL;
    C->ht_PP_mask = 0;
    if (need_pp && C->n_P >= 2U) {
        uint64_t npp = (uint64_t)C->n_P * (uint64_t)(C->n_P - 1U) / 2U;
        uint32_t sz_pp = next_pow2_u32(npp * 2U + 16U);
        C->ht_PP = xmalloc(sz_pp * sizeof(ht2_slot_t));
        C->ht_PP_mask = sz_pp - 1U;
        for (uint32_t i = 0; i < sz_pp; i++) C->ht_PP[i].packed_ij = NONE32;
        for (uint32_t i = 0; i < C->n_P; i++) {
            uint64_t si = C->p_syn[i].w0;
            for (uint32_t j = i + 1U; j < C->n_P; j++) {
                uint64_t k = si ^ C->p_syn[j].w0;
                uint32_t h = (uint32_t)mix64(k) & C->ht_PP_mask;
                while (C->ht_PP[h].packed_ij != NONE32) h = (h + 1U) & C->ht_PP_mask;
                C->ht_PP[h].key_w0 = k;
                C->ht_PP[h].packed_ij = (i << 16) | j;
            }
        }
    }
}

static void stage2_free_tables(stage2_ctx_t *C) {
    free(C->ht_P);
    free(C->ht_K);
    free(C->ht_PP);
}

/* Fast inline Stage 2 for zero-slack weight-7 canonical word (8-wide Gray-code unrolled) */
static inline void stage2_lift_w7_noslack(const stage2_ctx_t *C, stage2_stats_t *st, const uint32_t pos[7]) {
    st->canonical_words[6]++;
    st->lifts[6] += 128ULL;
    if (st->least_base_w == 0 || st->least_base_w == 7U) {
        uint32_t pts[7];
        for (int i = 0; i < 7; i++) pts[i] = C->K_pts[pos[i]];
        record_base_word(st, pts, 7U);
    }
    uint64_t s = C->k_c0_syn[pos[0]].w0 ^ C->k_c0_syn[pos[1]].w0 ^ C->k_c0_syn[pos[2]].w0
               ^ C->k_c0_syn[pos[3]].w0 ^ C->k_c0_syn[pos[4]].w0 ^ C->k_c0_syn[pos[5]].w0
               ^ C->k_c0_syn[pos[6]].w0;
    uint64_t d0 = C->k_diff_syn[pos[0]].w0, d1 = C->k_diff_syn[pos[1]].w0;
    uint64_t d2 = C->k_diff_syn[pos[2]].w0, d3 = C->k_diff_syn[pos[3]].w0;
    uint64_t d4 = C->k_diff_syn[pos[4]].w0, d5 = C->k_diff_syn[pos[5]].w0;
    uint64_t d6 = C->k_diff_syn[pos[6]].w0;

    uint64_t v0 = s, v1 = s ^ d0, v2 = s ^ d1, v3 = v1 ^ d1;
    uint64_t v4 = v0 ^ d2, v5 = v1 ^ d2, v6 = v2 ^ d2, v7 = v3 ^ d2;
    uint64_t flip[15] = {d3, d4, d3, d5, d3, d4, d3, d6, d3, d4, d3, d5, d3, d4, d3};
    uint32_t gray_hi = 0;
    static const uint32_t gray_bit[15] = {8, 16, 8, 32, 8, 16, 8, 64, 8, 16, 8, 32, 8, 16, 8};

    for (int step = 0; step < 16; step++) {
        if ((!v0) | (!v1) | (!v2) | (!v3) | (!v4) | (!v5) | (!v6) | (!v7)) {
            uint64_t vs[8] = {v0, v1, v2, v3, v4, v5, v6, v7};
            for (uint32_t lo = 0; lo < 8U; lo++) {
                if (vs[lo] == 0ULL) {
                    uint32_t mask = gray_hi | lo;
                    syn192_t full = syn_zero();
                    uint32_t cols[7];
                    for (uint32_t i = 0; i < 7U; i++) {
                        if ((mask >> i) & 1U) { full = syn_xor(full, C->k_c1_syn[pos[i]]); cols[i] = C->k_col1[pos[i]]; }
                        else { full = syn_xor(full, C->k_c0_syn[pos[i]]); cols[i] = C->k_col0[pos[i]]; }
                    }
                    if (syn_is_zero(full)) record_accepted_lift(C, st, cols, 7U, 0);
                }
            }
        }
        if (step < 15) {
            uint64_t f = flip[step];
            v0 ^= f; v1 ^= f; v2 ^= f; v3 ^= f; v4 ^= f; v5 ^= f; v6 ^= f; v7 ^= f;
            gray_hi ^= gray_bit[step];
        }
    }
}

/* General Stage 2 lifter for canonical base word of weight w (slack = max_weight - w <= 3) */
static void stage2_lift_general(const stage2_ctx_t *C, stage2_stats_t *st, const uint32_t *pos, uint32_t w) {
    if (w > C->max_weight) return;
    uint32_t max_slack = C->max_weight - w;
    if (max_slack > 3U) die("base word of weight %u requires slack %u > 3 (unsupported)", w, max_slack);
    if (w == 7U && max_slack == 0U) {
        stage2_lift_w7_noslack(C, st, pos);
        return;
    }
    st->canonical_words[w - 1U]++;
    st->lifts[w - 1U] += lifts_per_word_u64(C->n_P, C->n_base, w, max_slack);
    if (st->least_base_w == 0 || w <= st->least_base_w) {
        uint32_t pts[MAX_W];
        for (uint32_t i = 0; i < w; i++) pts[i] = C->K_pts[pos[i]];
        record_base_word(st, pts, w);
    }

    uint32_t n_masks = 1U << w;
    syn192_t cur = syn_zero();
    for (uint32_t i = 0; i < w; i++) cur = syn_xor(cur, C->k_c0_syn[pos[i]]);
    uint32_t mask = 0;

    for (uint32_t step = 0; step < n_masks; step++) {
        uint32_t base_cols[MAX_W];
        for (uint32_t i = 0; i < w; i++) base_cols[i] = ((mask >> i) & 1U) ? C->k_col1[pos[i]] : C->k_col0[pos[i]];

        /* Slack 0: none */
        if (syn_is_zero(cur)) record_accepted_lift(C, st, base_cols, w, 0);

        /* Slack 1: one kept copy of P */
        if (max_slack >= 1U) {
            uint64_t k = cur.w0;
            uint32_t h = (uint32_t)mix64(k) & C->ht_P_mask;
            while (C->ht_P[h].val != NONE32) {
                if (C->ht_P[h].key_w0 == k) {
                    uint32_t pi = C->ht_P[h].val;
                    if (syn_eq(C->p_syn[pi], cur)) {
                        uint32_t cols[MAX_W + 3];
                        memcpy(cols, base_cols, w * sizeof(uint32_t));
                        cols[w] = C->p_col[pi];
                        record_accepted_lift(C, st, cols, w + 1U, 1);
                    }
                }
                h = (h + 1U) & C->ht_P_mask;
            }
        }

        /* Slack 2: two kept copies of P, or both copies of one further base point K */
        if (max_slack >= 2U) {
            if (C->ht_PP) {
                uint64_t k = cur.w0;
                uint32_t h = (uint32_t)mix64(k) & C->ht_PP_mask;
                while (C->ht_PP[h].packed_ij != NONE32) {
                    if (C->ht_PP[h].key_w0 == k) {
                        uint32_t pi = C->ht_PP[h].packed_ij >> 16, pj = C->ht_PP[h].packed_ij & 0xFFFFU;
                        if (syn_eq(syn_xor(C->p_syn[pi], C->p_syn[pj]), cur)) {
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
                uint64_t k = cur.w0;
                uint32_t h = (uint32_t)mix64(k) & C->ht_K_mask;
                while (C->ht_K[h].val != NONE32) {
                    if (C->ht_K[h].key_w0 == k) {
                        uint32_t kp = C->ht_K[h].val;
                        int in_u = 0;
                        for (uint32_t i = 0; i < w; i++) if (pos[i] == kp) { in_u = 1; break; }
                        if (!in_u && syn_eq(C->k_diff_syn[kp], cur)) {
                            uint32_t cols[MAX_W + 3];
                            memcpy(cols, base_cols, w * sizeof(uint32_t));
                            cols[w] = C->k_col0[kp];
                            cols[w + 1U] = C->k_col1[kp];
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
                syn192_t rem = syn_xor(cur, C->p_syn[p0]);
                uint64_t k = rem.w0;
                if (C->ht_PP) {
                    uint32_t h = (uint32_t)mix64(k) & C->ht_PP_mask;
                    while (C->ht_PP[h].packed_ij != NONE32) {
                        if (C->ht_PP[h].key_w0 == k) {
                            uint32_t p1 = C->ht_PP[h].packed_ij >> 16, p2 = C->ht_PP[h].packed_ij & 0xFFFFU;
                            if (p0 < p1 && syn_eq(syn_xor(C->p_syn[p1], C->p_syn[p2]), rem)) {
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
                            int in_u = 0;
                            for (uint32_t i = 0; i < w; i++) if (pos[i] == kp) { in_u = 1; break; }
                            if (!in_u && syn_eq(C->k_diff_syn[kp], rem)) {
                                uint32_t cols[MAX_W + 3];
                                memcpy(cols, base_cols, w * sizeof(uint32_t));
                                cols[w] = C->p_col[p0];
                                cols[w + 1U] = C->k_col0[kp];
                                cols[w + 2U] = C->k_col1[kp];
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
            cur = syn_xor(cur, C->k_diff_syn[pos[bit]]);
        }
    }
}

/* ------------------------------------------------------------------------------------ Stage 1 Weights 1..4 (Sorted Pair Array) */

typedef struct {
    uint64_t syn;
    uint32_t ij;
} pair_rec_t;

static int cmp_pair_rec(const void *a, const void *b) {
    uint64_t x = ((const pair_rec_t *)a)->syn, y = ((const pair_rec_t *)b)->syn;
    if (x != y) return (x > y) - (x < y);
    uint32_t ix = ((const pair_rec_t *)a)->ij, iy = ((const pair_rec_t *)b)->ij;
    return (ix > iy) - (ix < iy);
}

static void search_w1_to_w4(const uint64_t *syn_D, uint32_t nK, const uint8_t *is_anchor,
                            uint32_t W, const stage2_ctx_t *S2, stage2_stats_t *st, uint64_t all_cnt[4]) {
    memset(all_cnt, 0, 4 * sizeof(uint64_t));
    /* Weight 1 */
    for (uint32_t i = 0; i < nK; i++) {
        if (syn_D[i] == 0ULL) {
            all_cnt[0]++;
            if (is_anchor[i]) { uint32_t p[1] = {i}; stage2_lift_general(S2, st, p, 1U); }
        }
    }
    if (W < 2U) return;

    /* Sort single syndromes for w2 and w3 */
    pair_rec_t *sing = xmalloc(nK * sizeof(pair_rec_t));
    for (uint32_t i = 0; i < nK; i++) sing[i] = (pair_rec_t){syn_D[i], i};
    qsort(sing, nK, sizeof(pair_rec_t), cmp_pair_rec);

    /* Weight 2 */
    for (uint32_t i = 0; i < nK; ) {
        uint32_t j = i + 1U;
        while (j < nK && sing[j].syn == sing[i].syn) j++;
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

    /* Build sorted pair array for w3 and w4 */
    size_t np = (size_t)nK * (size_t)(nK - 1U) / 2U;
    pair_rec_t *pairs = xmalloc(np * sizeof(pair_rec_t));
    size_t idx = 0;
    for (uint32_t i = 0; i < nK; i++) {
        uint64_t si = syn_D[i];
        for (uint32_t j = i + 1U; j < nK; j++) {
            pairs[idx++] = (pair_rec_t){si ^ syn_D[j], (i << 16) | j};
        }
    }
    qsort(pairs, np, sizeof(pair_rec_t), cmp_pair_rec);

    /* Weight 3: match pairs[u] with sing[v] where sing[v].ij > j */
    for (size_t u = 0; u < np; u++) {
        uint64_t target = pairs[u].syn;
        uint32_t i = pairs[u].ij >> 16, j = pairs[u].ij & 0xFFFFU;
        /* binary search sing for target */
        uint32_t lo = 0, hi = nK;
        while (lo < hi) {
            uint32_t mid = lo + (hi - lo) / 2U;
            if (sing[mid].syn < target) lo = mid + 1U;
            else hi = mid;
        }
        while (lo < nK && sing[lo].syn == target) {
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

    /* Weight 4: pairs with equal syndrome and j1 < i2 (unique split of every 4-set!) */
    for (size_t i = 0; i < np; ) {
        size_t j = i + 1U;
        while (j < np && pairs[j].syn == pairs[i].syn) j++;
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
    uint32_t next; /* 0 = end, else idx + 1 */
    uint64_t t123; /* packed (t1 | t2<<16 | t3<<32) or (t1 | t2<<16) for t=2 */
} chain_node_t;

typedef struct {
    uint32_t nK, r_D, W, t_sz;
    uint32_t pass_bits, n_passes, idx_bits, n_idx, idx_mask;
    const uint64_t *syn_D;
    uint32_t *sbeta;
    uint32_t *sidx;
    uint32_t *anchors;
    uint32_t n_anchors;
    const uint8_t *is_anchor;

    /* Pre-bucketed singles (for O(1) weight-5 queries) and pairs (pi DESCENDING inside each pass bucket) */
    uint32_t *sstart;
    uint16_t *scol;
    uint32_t *bstart;
    uint16_t *pi_arr, *pj_arr;
    uint32_t *pidx_arr;

    const stage2_ctx_t *S2;
    atomic_uint *next_pass;
    atomic_uint *done_passes;
    uint8_t *pass_done;
    int progress;
    double t0;
} mitm_ctx_t;

typedef struct {
    const mitm_ctx_t *M;
    uint64_t table_items;
    uint64_t queries[4]; /* |Q| = 0,1,2,3 (queries[1]=w5, queries[2]=w6_self, queries[3]=w7 for t=3) */
    stage2_stats_t s2;
    int completed;
} mitm_worker_t;

void *engine1_pass_worker(void *arg) {
    mitm_worker_t *W = (mitm_worker_t *)arg;
    const mitm_ctx_t *M = W->M;
    uint32_t nK = M->nK, n_idx = M->n_idx, idx_mask = M->idx_mask;
    const uint64_t *syn = M->syn_D;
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
            /* Materialise all pairs in this pass (ascending t1 so linked list is descending t1!) */
            uint32_t bs = bstart[pass], be = bstart[pass + 1U];
            /* pi is descending in bucket, so iterate reverse for ascending t1! */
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

            /* Weight 5 (W == 5): queries {q0, q1, q2} (|Q| = 2) with q2 < t1 */
            for (uint32_t a = 0; a < M->n_anchors; a++) {
                uint32_t q0 = M->anchors[a];
                uint32_t blk = pass ^ sbeta[q0];
                uint32_t bs2 = bstart[blk], be2 = bstart[blk + 1U];
                uint32_t k0 = sidx[q0];
                uint64_t s0 = syn[q0];
                for (uint32_t idx = bs2; idx < be2 && pi[idx] > (uint16_t)q0; idx++) {
                    W->queries[2]++;
                    uint32_t q1 = pi[idx], q2 = pj[idx];
                    uint32_t key = k0 ^ pidx[idx];
                    if (max_t1_hi[key] > (uint8_t)(q2 >> 5)) {
                        uint64_t qsyn = s0 ^ syn[q1] ^ syn[q2];
                        uint32_t cur = head[key];
                        while (cur) {
                            uint64_t td = nodes[cur - 1U].t123;
                            uint32_t t1 = (uint32_t)(td & 0xFFFFU);
                            if (t1 <= q2) break;
                            uint32_t t2 = (uint32_t)((td >> 16) & 0xFFFFU);
                            if ((syn[t1] ^ syn[t2]) == qsyn) {
                                uint32_t pos[5] = {q0, q1, q2, t1, t2};
                                stage2_lift_general(M->S2, &W->s2, pos, 5U);
                            }
                            cur = nodes[cur - 1U].next;
                        }
                    }
                }
            }
        } else {
            /* t_sz == 3: Materialise all triples (t1 < t2 < t3) in this pass, ascending t1! */
            for (uint32_t t1 = 0; t1 < nK; t1++) {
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

            /* Weight 5 (|Q| = 1): queries (q0 < q1) via single-column pass buckets */
            for (uint32_t a = 0; a < M->n_anchors; a++) {
                uint32_t q0 = M->anchors[a];
                uint32_t need_b = pass ^ sbeta[q0];
                uint32_t ss = M->sstart[need_b], se = M->sstart[need_b + 1U];
                if (ss == se) continue;
                uint32_t k0 = sidx[q0];
                uint64_t s0 = syn[q0];
                for (uint32_t u = ss; u < se; u++) {
                    uint32_t q1 = M->scol[u];
                    if (q1 <= q0) continue;
                    W->queries[1]++;
                    uint32_t key = (k0 ^ sidx[q1]) & idx_mask;
                    if (max_t1_hi[key] > (uint8_t)(q1 >> 5)) {
                        uint64_t qsyn = s0 ^ syn[q1];
                        uint32_t cur = head[key];
                        while (cur) {
                            uint64_t td = nodes[cur - 1U].t123;
                            uint32_t t1 = (uint32_t)(td & 0xFFFFU);
                            if (t1 <= q1) break;
                            uint32_t t2 = (uint32_t)((td >> 16) & 0xFFFFU);
                            uint32_t t3 = (uint32_t)(td >> 32);
                            if ((syn[t1] ^ syn[t2] ^ syn[t3]) == qsyn) {
                                uint32_t pos[5] = {q0, q1, t1, t2, t3};
                                stage2_lift_general(M->S2, &W->s2, pos, 5U);
                            }
                            cur = nodes[cur - 1U].next;
                        }
                    }
                }
            }

            /* Weight 6 (|Q| = 2): anchor-triples (q0 < q1 < q2) via pair buckets */
            for (uint32_t a = 0; a < M->n_anchors; a++) {
                uint32_t q0 = M->anchors[a];
                uint32_t blk = pass ^ sbeta[q0];
                uint32_t bs = bstart[blk], be = bstart[blk + 1U];
                uint32_t k0 = sidx[q0];
                uint64_t s0 = syn[q0];
                for (uint32_t idx = bs; idx < be && pi[idx] > (uint16_t)q0; idx++) {
                    W->queries[2]++;
                    uint32_t q2 = pj[idx];
                    uint32_t key = (k0 ^ pidx[idx]) & idx_mask;
                    if (max_t1_hi[key] > (uint8_t)(q2 >> 5)) {
                        uint32_t q1 = pi[idx];
                        uint64_t qsyn = s0 ^ syn[q1] ^ syn[q2];
                        uint32_t cur = head[key];
                        while (cur) {
                            uint64_t td = nodes[cur - 1U].t123;
                            uint32_t t1 = (uint32_t)(td & 0xFFFFU);
                            if (t1 <= q2) break;
                            uint32_t t2 = (uint32_t)((td >> 16) & 0xFFFFU);
                            uint32_t t3 = (uint32_t)(td >> 32);
                            if ((syn[t1] ^ syn[t2] ^ syn[t3]) == qsyn) {
                                uint32_t pos[6] = {q0, q1, q2, t1, t2, t3};
                                stage2_lift_general(M->S2, &W->s2, pos, 6U);
                            }
                            cur = nodes[cur - 1U].next;
                        }
                    }
                }
            }

            /* Weight 7 (|Q| = 3): queries (q0 < q1 < q2 < q3) via pre-bucketed pairs */
            if (M->W >= 7U) {
                for (uint32_t a = 0; a < M->n_anchors; a++) {
                    uint32_t q0 = M->anchors[a];
                    uint32_t b0 = pass ^ sbeta[q0], k0 = sidx[q0];
                    uint64_t s0 = syn[q0];
                    for (uint32_t q1 = q0 + 1U; q1 < nK; q1++) {
                        uint32_t blk = b0 ^ sbeta[q1];
                        uint32_t bs = bstart[blk], be = bstart[blk + 1U];
                        uint32_t k01 = k0 ^ sidx[q1];
                        uint64_t s01 = s0 ^ syn[q1];
                        if (q1 + 3U < nK) {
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
                                uint64_t qsyn = s01 ^ syn[q2] ^ syn[q3];
                                uint32_t cur = head[key];
                                while (cur) {
                                    uint64_t td = nodes[cur - 1U].t123;
                                    uint32_t t1 = (uint32_t)(td & 0xFFFFU);
                                    if (t1 <= q3) break;
                                    uint32_t t2 = (uint32_t)((td >> 16) & 0xFFFFU);
                                    uint32_t t3 = (uint32_t)(td >> 32);
                                    if ((syn[t1] ^ syn[t2] ^ syn[t3]) == qsyn) {
                                        uint32_t pos[7] = {q0, q1, q2, q3, t1, t2, t3};
                                        stage2_lift_w7_noslack(M->S2, &W->s2, pos);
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

    /* Forward Gauss-Jordan elimination on punctured coords {(h[i], P[i])} */
    uint32_t *punc_coords = xmalloc(k * sizeof(uint32_t));
    uint8_t *is_punc = xcalloc(n_parent, 1);
    for (uint32_t i = 0; i < k; i++) {
        punc_coords[i] = (uint32_t)D.h[i] * N + D.P[i];
        is_punc[punc_coords[i]] = 1;
    }
    uint32_t piv_row = 0;
    for (uint32_t i = 0; i < k; i++) {
        uint32_t col = punc_coords[i];
        uint32_t p = piv_row;
        while (p < N_rows && !bget(Wmat + (size_t)p * nw_par, col)) p++;
        if (p == N_rows) die("punctured coordinates not independent in W (failed at %u)", i);
        if (p != piv_row) {
            for (uint32_t w = 0; w < nw_par; w++) {
                uint64_t tmp = Wmat[(size_t)piv_row * nw_par + w];
                Wmat[(size_t)piv_row * nw_par + w] = Wmat[(size_t)p * nw_par + w];
                Wmat[(size_t)p * nw_par + w] = tmp;
            }
        }
        for (uint32_t r = 0; r < N_rows; r++) {
            if (r != piv_row && bget(Wmat + (size_t)r * nw_par, col))
                bxor(Wmat + (size_t)r * nw_par, Wmat + (size_t)piv_row * nw_par, nw_par);
        }
        piv_row++;
    }
    uint32_t r_chk = N_rows - k;
    if (r_chk > 192U) die("r_chk=%u exceeds 192-bit syndrome width", r_chk);

    /* Verify entry-by-entry G_1 = I_k and G_0 = 0 on punctured coordinates */
    int g1_g0_ok = 1;
    for (uint32_t r = 0; r < N_rows; r++) {
        for (uint32_t i = 0; i < k; i++) {
            int want = (r == i) ? 1 : 0;
            if (bget(Wmat + (size_t)r * nw_par, punc_coords[i]) != want) g1_g0_ok = 0;
        }
    }
    if (!g1_g0_ok) die("G1=I / G0=0 verification failed");

    /* Build kept column index map (ascending parent coord c*N + x) */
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

    /* 2. Build base code D = A_0^perp via row Gauss-Jordan on A = RM(r, L) */
    uint32_t nw_N = (N + 63U) / 64U;
    uint64_t *Amat = xcalloc((size_t)dim_A * nw_N, sizeof(uint64_t));
    for (uint32_t i = 0; i < dim_A; i++) {
        for (uint32_t x = 0; x < N; x++) if ((x & mons_A[i]) == mons_A[i]) bset(Amat + (size_t)i * nw_N, x);
    }
    uint32_t rank_A_on_P = 0;
    for (uint32_t i = 0; i < k; i++) {
        uint32_t col = D.P[i];
        uint32_t p = rank_A_on_P;
        while (p < dim_A && !bget(Amat + (size_t)p * nw_N, col)) p++;
        if (p == dim_A) continue;
        if (p != rank_A_on_P) {
            for (uint32_t w = 0; w < nw_N; w++) {
                uint64_t tmp = Amat[(size_t)rank_A_on_P * nw_N + w];
                Amat[(size_t)rank_A_on_P * nw_N + w] = Amat[(size_t)p * nw_N + w];
                Amat[(size_t)p * nw_N + w] = tmp;
            }
        }
        for (uint32_t r = 0; r < dim_A; r++) {
            if (r != rank_A_on_P && bget(Amat + (size_t)r * nw_N, col))
                bxor(Amat + (size_t)r * nw_N, Amat + (size_t)rank_A_on_P * nw_N, nw_N);
        }
        rank_A_on_P++;
    }
    if (rank_A_on_P != k) die("H1 violated: rank(A|_P) = %u != |P| = %u", rank_A_on_P, k);
    uint32_t delta = dim_A - k;
    if (delta == 0U || delta > 64U) die("delta=%u out of supported range [1, 64]", delta);
    const uint64_t *A0_rows = Amat + (size_t)k * nw_N; /* delta rows vanishing on P */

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

    /* Build point maps: P vs K */
    uint8_t *in_P = xcalloc(N, 1);
    int32_t *h_of_pt = xmalloc(N * sizeof(int32_t));
    for (uint32_t x = 0; x < N; x++) h_of_pt[x] = -1;
    for (uint32_t i = 0; i < k; i++) { in_P[D.P[i]] = 1; h_of_pt[D.P[i]] = (int32_t)D.h[i]; }
    uint32_t n_base = N - k;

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
            int bit = 0;
            if (in_P[x]) bit = bget(row, (c0 != NONE32) ? c0 : c1);
            else bit = bget(row, c0) ^ bget(row, c1);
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
    if (!slack_inj) die("slack-column injectivity failed (ranks %u, %u, %u vs dim_B=%u)", rk_beta, rk_slk, rk_joint, dim_B);

    /* 4. Symmetry group G verification & BFS closure */
    int aut_verified = 0;
    uint32_t aut_order = 1, max_kept_orb = 1, n_kept_orbs = n_kept;
    uint32_t max_base_orb = 1, n_base_orbs = n_base;
    uint32_t *K_pts = xmalloc(n_base * sizeof(uint32_t));
    uint8_t *is_anchor = xcalloc(n_base, 1);
    uint32_t *anchors = xmalloc(n_base * sizeof(uint32_t));
    uint32_t n_anchors = 0;

    if (D.aut_declared) {
        echelon_t Gall_ech = echelon_build(Gall_kept, N_rows, n_kept);
        echelon_t A0_ech = echelon_build(A0_rows, delta, N);
        uint32_t mask_lo = (1U << (uint32_t)D.aut_field_bits) - 1U;
        uint32_t gens[2][1U << 15];
        int ng = 0;
        if (D.aut_mul_g != 1U) {
            for (uint32_t x = 0; x < N; x++) gens[ng][x] = (x & ~mask_lo) | gf_mul(x & mask_lo, D.aut_mul_g, D.aut_field_bits, D.gf_poly);
            ng++;
        }
        if (D.aut_frobenius) {
            for (uint32_t x = 0; x < N; x++) {
                uint32_t lo = x & mask_lo;
                gens[ng][x] = (x & ~mask_lo) | gf_mul(lo, lo, D.aut_field_bits, D.gf_poly);
            }
            ng++;
        }
        /* Verify each generator preserves P, copy bits h, rowspace(G0), rowspace([G1;G0]), rowspace(A0) */
        uint64_t *tmp_k = xmalloc(nw_kept * sizeof(uint64_t));
        uint64_t *tmp_N = xmalloc(nw_N * sizeof(uint64_t));
        for (int gi = 0; gi < ng; gi++) {
            for (uint32_t x = 0; x < N; x++) {
                uint32_t y = gens[gi][x];
                if (in_P[x] != in_P[y] || h_of_pt[x] != h_of_pt[y]) die("generator %d does not preserve (P, h)", gi);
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
            for (uint32_t r = 0; r < N_rows; r++) {
                memset(tmp_k, 0, nw_kept * sizeof(uint64_t));
                const uint64_t *row = Gall_kept + (size_t)r * nw_kept;
                for (uint32_t j = 0; j < n_kept; j++) {
                    if (!bget(row, j)) continue;
                    uint32_t pc = par_of_kept[j], c = pc / N, x = pc % N;
                    bset(tmp_k, kept_of_par[c * N + gens[gi][x]]);
                }
                if (!echelon_contains(&Gall_ech, tmp_k)) die("generator %d does not preserve rowspace([G1;G0])", gi);
            }
            for (uint32_t r = 0; r < delta; r++) {
                memset(tmp_N, 0, nw_N * sizeof(uint64_t));
                const uint64_t *row = A0_rows + (size_t)r * nw_N;
                for (uint32_t x = 0; x < N; x++) if (bget(row, x)) bset(tmp_N, gens[gi][x]);
                if (!echelon_contains(&A0_ech, tmp_N)) die("generator %d does not preserve rowspace(A0)", gi);
            }
        }
        free(tmp_k); free(tmp_N);
        echelon_free(&Gall_ech); echelon_free(&A0_ech);
        aut_verified = 1;

        /* BFS group closure on basis points {1<<b : b=0..L-1} */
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

        /* Compute kept-column orbits */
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

        /* Compute K orbits and build canonical order (decreasing size, then least point) */
        typedef struct { uint32_t *pts; uint32_t len, min_pt; } korb_t;
        korb_t *korbs = xmalloc(n_base * sizeof(korb_t));
        uint8_t *vis_pt = xcalloc(N, 1);
        n_base_orbs = 0; max_base_orb = 0;
        for (uint32_t x = 0; x < N; x++) {
            if (in_P[x] || vis_pt[x]) continue;
            uint32_t *pts = xmalloc(aut_order * sizeof(uint32_t));
            uint32_t sz = 0;
            for (uint32_t g = 0; g < aut_order; g++) {
                uint32_t y = g_elems[(size_t)g * N + x];
                if (!vis_pt[y]) { vis_pt[y] = 1; pts[sz++] = y; }
            }
            sort_u32(pts, sz);
            korbs[n_base_orbs++] = (korb_t){pts, sz, pts[0]};
            if (sz > max_base_orb) max_base_orb = sz;
        }
        free(vis_pt);
        free(g_elems);
        /* Sort korbs by decreasing len, ties by ascending min_pt */
        for (uint32_t a = 0; a < n_base_orbs; a++) {
            for (uint32_t b = a + 1U; b < n_base_orbs; b++) {
                if (korbs[b].len > korbs[a].len || (korbs[b].len == korbs[a].len && korbs[b].min_pt < korbs[a].min_pt)) {
                    korb_t sw = korbs[a]; korbs[a] = korbs[b]; korbs[b] = sw;
                }
            }
        }
        uint32_t pos = 0;
        for (uint32_t a = 0; a < n_base_orbs; a++) {
            is_anchor[pos] = 1;
            anchors[n_anchors++] = pos;
            for (uint32_t j = 0; j < korbs[a].len; j++) K_pts[pos++] = korbs[a].pts[j];
            free(korbs[a].pts);
        }
        free(korbs);
    } else {
        uint32_t pos = 0;
        for (uint32_t x = 0; x < N; x++) {
            if (!in_P[x]) {
                is_anchor[pos] = 1;
                anchors[n_anchors++] = pos;
                K_pts[pos++] = x;
            }
        }
    }
    echelon_free(&G0_ech);

    /* 5. Exhaustive d(RM(2, L)^perp) = 8 verification */
    bperp_res_t bperp = verify_bperp_d8(D.L, D.F, D.n_F);

    /* 6. Explicit witness check on raw [G_1; G_0] */
    int wit_ok = 0;
    uint32_t wit_w = 0, wit_lbl_w = 0, wit_cols[16] = {0};
    if (D.n_F == 8U) {
        int all_in_P = 1;
        for (uint32_t i = 0; i < 8U; i++) {
            if (!in_P[D.F[i]]) { all_in_P = 0; break; }
            uint32_t kept_copy = 1U - (uint32_t)h_of_pt[D.F[i]];
            wit_cols[i] = kept_of_par[kept_copy * N + D.F[i]];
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
    if (do_moments) mom = check_moments(Gall_kept, N_rows, k, n_kept, nt);

    /* 8. Prepare Stage 1 D-syndromes and Stage 2 G0-syndromes */
    uint64_t *syn_D = xcalloc(n_base, sizeof(uint64_t));
    for (uint32_t pos = 0; pos < n_base; pos++) {
        uint32_t x = K_pts[pos];
        uint64_t s = 0;
        for (uint32_t r = 0; r < delta; r++) if (bget(A0_rows + (size_t)r * nw_N, x)) s |= 1ULL << r;
        syn_D[pos] = s;
    }
    free(Amat);

    stage2_ctx_t S2;
    memset(&S2, 0, sizeof(S2));
    S2.n_P = k;
    S2.n_base = n_base;
    S2.r_chk = r_chk;
    S2.max_weight = (uint32_t)max_weight;
    S2.tamper = (tamper_w4 || tamper_w7) ? 1U : 0U;
    S2.p_syn = xcalloc(k, sizeof(syn192_t));
    S2.p_col = xmalloc(k * sizeof(uint32_t));
    S2.k_c0_syn = xcalloc(n_base, sizeof(syn192_t));
    S2.k_c1_syn = xcalloc(n_base, sizeof(syn192_t));
    S2.k_diff_syn = xcalloc(n_base, sizeof(syn192_t));
    S2.k_col0 = xmalloc(n_base * sizeof(uint32_t));
    S2.k_col1 = xmalloc(n_base * sizeof(uint32_t));
    S2.K_pts = K_pts;
    S2.G0_kept = G0_kept;
    S2.G1_kept = G1_kept;
    S2.n_kept = n_kept;
    S2.nw_kept = nw_kept;

    for (uint32_t i = 0; i < k; i++) {
        uint32_t kept_copy = 1U - (uint32_t)D.h[i];
        uint32_t col = kept_of_par[kept_copy * N + D.P[i]];
        S2.p_col[i] = col;
        syn192_t s = syn_zero();
        for (uint32_t r = 0; r < r_chk; r++) {
            if (bget(G0_kept + (size_t)r * nw_kept, col)) {
                if (r < 64U) s.w0 |= 1ULL << r;
                else if (r < 128U) s.w1 |= 1ULL << (r - 64U);
                else s.w2 |= 1ULL << (r - 128U);
            }
        }
        S2.p_syn[i] = s;
    }
    for (uint32_t pos = 0; pos < n_base; pos++) {
        uint32_t x = K_pts[pos];
        uint32_t c0 = kept_of_par[x], c1 = kept_of_par[N + x];
        S2.k_col0[pos] = c0;
        S2.k_col1[pos] = c1;
        syn192_t s0 = syn_zero(), s1 = syn_zero();
        for (uint32_t r = 0; r < r_chk; r++) {
            const uint64_t *row = G0_kept + (size_t)r * nw_kept;
            if (bget(row, c0)) {
                if (r < 64U) s0.w0 |= 1ULL << r;
                else if (r < 128U) s0.w1 |= 1ULL << (r - 64U);
                else s0.w2 |= 1ULL << (r - 128U);
            }
            if (bget(row, c1)) {
                if (r < 64U) s1.w0 |= 1ULL << r;
                else if (r < 128U) s1.w1 |= 1ULL << (r - 64U);
                else s1.w2 |= 1ULL << (r - 128U);
            }
        }
        S2.k_c0_syn[pos] = s0;
        S2.k_c1_syn[pos] = s1;
        S2.k_diff_syn[pos] = syn_xor(s0, s1);
    }

    /* Apply tamper injection if requested */
    uint32_t tamper_base_weight = 0;
    if (tamper_w4 || tamper_w7) {
        uint32_t bw = tamper_w7 ? 7U : (uint32_t)(4 - tamper_slack_wt);
        tamper_base_weight = bw;
        if (bw + 1U >= n_base || k < 3U) die("design too small for tamper");
        syn192_t slk = syn_zero();
        if (tamper_slack_id == 1) slk = S2.p_syn[0];
        else if (tamper_slack_id == 2) slk = syn_xor(S2.p_syn[0], S2.p_syn[1]);
        else if (tamper_slack_id == 3) slk = S2.k_diff_syn[bw];
        else if (tamper_slack_id == 4) slk = syn_xor(syn_xor(S2.p_syn[0], S2.p_syn[1]), S2.p_syn[2]);
        else if (tamper_slack_id == 5) slk = syn_xor(S2.p_syn[0], S2.k_diff_syn[bw]);

        uint64_t sd = 0;
        syn192_t sc0 = slk, sc1 = slk;
        for (uint32_t i = 0; i + 1U < bw; i++) {
            sd ^= syn_D[i];
            sc0 = syn_xor(sc0, S2.k_c0_syn[i]);
            sc1 = syn_xor(sc1, S2.k_c1_syn[i]);
        }
        syn_D[bw - 1U] = sd;
        S2.k_c0_syn[bw - 1U] = sc0;
        S2.k_c1_syn[bw - 1U] = sc1;
        S2.k_diff_syn[bw - 1U] = syn_xor(sc0, sc1);
    }

    stage2_build_tables(&S2, (max_weight >= 4) ? 1 : 0);

    /* 9. Run Stage 1 + Streaming Stage 2 */
    double t_s1 = now_sec();
    stage2_stats_t s2_total;
    stats_init(&s2_total);
    uint64_t all_w1_4[4] = {0, 0, 0, 0};
    search_w1_to_w4(syn_D, n_base, is_anchor, (uint32_t)max_weight, &S2, &s2_total, all_w1_4);

    int anchored_ran = 0;
    uint32_t t_sz = 0, pass_bits = 0;
    uint64_t table_items = 0, table_expected = 0;
    uint64_t queries[4] = {0, 0, 0, 0}, queries_expected[4] = {0, 0, 0, 0};

    if (max_weight >= 5) {
        anchored_ran = 1;
        t_sz = (max_weight >= 6) ? 3U : 2U;
        if (pass_bits_opt > 0U) {
            pass_bits = pass_bits_opt;
        } else if (t_sz == 3U && n_base >= 2000U) {
            pass_bits = (delta >= 22U && delta <= 38U) ? (delta - 21U) : 16U;
        } else {
            pass_bits = (delta > 8U) ? 8U : ((delta > 2U) ? (delta - 2U) : 1U);
        }
        if (pass_bits >= delta) pass_bits = (delta > 1U) ? (delta - 1U) : 1U;
        if (pass_bits > 20U) pass_bits = 20U;
        uint32_t rem_bits = delta - pass_bits;
        uint32_t idx_bits = (rem_bits > 21U) ? 21U : rem_bits;
        if (idx_bits < 1U) idx_bits = 1U;

        uint32_t n_passes = 1U << pass_bits;
        uint32_t n_idx = 1U << idx_bits;
        uint32_t idx_mask = n_idx - 1U;

        uint32_t *sbeta = xmalloc(n_base * sizeof(uint32_t));
        uint32_t *sidx = xmalloc(n_base * sizeof(uint32_t));
        for (uint32_t i = 0; i < n_base; i++) {
            sbeta[i] = (uint32_t)(syn_D[i] >> rem_bits);
            sidx[i] = (uint32_t)(syn_D[i] & (uint64_t)idx_mask);
        }

        /* Pre-bucket singles by sbeta */
        uint32_t *sstart = xcalloc((size_t)n_passes + 1U, sizeof(uint32_t));
        for (uint32_t i = 0; i < n_base; i++) sstart[sbeta[i] + 1U]++;
        for (uint32_t p = 0; p < n_passes; p++) sstart[p + 1U] += sstart[p];
        uint16_t *scol = xmalloc(n_base * sizeof(uint16_t));
        {
            uint32_t *sc = xmalloc(n_passes * sizeof(uint32_t));
            memcpy(sc, sstart, n_passes * sizeof(uint32_t));
            for (uint32_t i = 0; i < n_base; i++) scol[sc[sbeta[i]]++] = (uint16_t)i;
            free(sc);
        }

        /* Pre-bucket pairs (pi descending inside each bucket) */
        uint32_t *bstart = xcalloc((size_t)n_passes + 1U, sizeof(uint32_t));
        for (uint32_t i = 0; i < n_base; i++)
            for (uint32_t j = i + 1U; j < n_base; j++)
                bstart[(sbeta[i] ^ sbeta[j]) + 1U]++;
        for (uint32_t p = 0; p < n_passes; p++) bstart[p + 1U] += bstart[p];
        uint32_t npairs = bstart[n_passes];
        uint16_t *pi_arr = xmalloc(npairs * sizeof(uint16_t));
        uint16_t *pj_arr = xmalloc(npairs * sizeof(uint16_t));
        uint32_t *pidx_arr = xmalloc(npairs * sizeof(uint32_t));
        uint32_t *cur = xmalloc(n_passes * sizeof(uint32_t));
        memcpy(cur, bstart, n_passes * sizeof(uint32_t));
        for (uint32_t i = n_base; i > 0U; i--) {
            uint32_t ii = i - 1U, bi = sbeta[ii], ki = sidx[ii];
            for (uint32_t j = ii + 1U; j < n_base; j++) {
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
            .nK = n_base, .r_D = delta, .W = (uint32_t)max_weight, .t_sz = t_sz,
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

        /* Verify exact binomial totals! */
        table_expected = binom_u64(n_base, t_sz);
        if (table_items != table_expected)
            die("table_items mismatch: %" PRIu64 " vs expected %" PRIu64, table_items, table_expected);
        for (uint32_t a = 0; a < n_anchors; a++) {
            uint64_t rem = (uint64_t)(n_base - 1U - anchors[a]);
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

    /* Verify exact lift totals against closed form */
    for (uint32_t w = 1U; w <= (uint32_t)max_weight; w++) {
        uint64_t exp_l = s2_total.canonical_words[w - 1U] * lifts_per_word_u64(k, n_base, w, (uint32_t)max_weight - w);
        if (s2_total.lifts[w - 1U] != exp_l)
            die("lift count mismatch at w=%u: %" PRIu64 " vs %" PRIu64, w, s2_total.lifts[w - 1U], exp_l);
    }

    /* Compute d_ge_j verdicts (j = 5..9) */
    int d_ge[10];
    for (int j = 5; j <= 9; j++) d_ge[j] = -1; /* -1 = null / not established */
    for (int j = 5; j <= 9; j++) {
        int bad_below = 0;
        for (int w = 1; w < j && w <= max_weight; w++) if (s2_total.harmful[w - 1] > 0ULL) bad_below = 1;
        if (bad_below) {
            d_ge[j] = 0;
        } else if (j - 1 <= max_weight && j - 1 < bperp.distance) {
            d_ge[j] = 1;
        } else if (j > 8 && wit_ok && wit_w == 8U) {
            d_ge[j] = 0;
        }
    }

    double elapsed_sec = now_sec() - t_total0;

    /* Emit JSON output */
    FILE *out = stdout;
    if (json_out) {
        out = fopen(json_out, "wb");
        if (!out) die("cannot open %s for writing: %s", json_out, strerror(errno));
    }
    fprintf(out, "{\n");
    fprintf(out, "  \"schema\": \"msd_phase11_verify_v1\",\n");
    fprintf(out, "  \"engine\": \"%s\",\n", ENGINE_NAME);
    fprintf(out, "  \"algorithm\": \"%s\",\n", ENGINE_ALGO);
    fprintf(out, "  \"family\": \"uuv_rm2\",\n");
    fprintf(out, "  \"mode\": \"two-stage\",\n");
    fprintf(out, "  \"L\": %d,\n  \"r\": %d,\n  \"s\": %d,\n", D.L, D.r, D.s);
    fprintf(out, "  \"n\": %u,\n  \"k\": %u,\n  \"r_chk\": %u,\n  \"n_parent\": %u,\n", n_kept, k, r_chk, n_parent);
    fprintf(out, "  \"dim_A\": %u,\n  \"dim_B\": %u,\n", dim_A, dim_B);
    fprintf(out, "  \"G1_identity_and_G0_zero_on_punctures\": %s,\n", g1_g0_ok ? "true" : "false");
    fprintf(out, "  \"aut_declared\": %s,\n  \"aut_group_verified\": %s,\n  \"aut_field_bits\": %d,\n  \"aut_group_order\": %u,\n",
            D.aut_declared ? "true" : "false", aut_verified ? "true" : "false", D.aut_field_bits, aut_order);
    fprintf(out, "  \"max_kept_orbit_size\": %u,\n  \"aut_kept_orbits\": %u,\n", max_kept_orb, n_kept_orbs);
    fprintf(out, "  \"base\": {\n");
    fprintf(out, "    \"n_base\": %u,\n    \"delta\": %u,\n    \"n_P\": %u,\n", n_base, delta, k);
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
            aut_verified ? "true" : "false", aut_order, max_base_orb, n_base_orbs);
    fprintf(out, "    \"hypotheses_verified\": %s\n",
            (fold_ok && slack_inj && bperp.distance == 8) ? "true" : "false");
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
    fprintf(out, "    \"code\": \"base_D\",\n    \"columns\": %u,\n    \"syndrome_bits\": %u,\n", n_base, delta);
    fprintf(out, "    \"orbit_reduced\": %s,\n    \"anchors\": %u,\n    \"max_weight_requested\": %d,\n",
            aut_verified ? "true" : "false", n_anchors, max_weight);
    fprintf(out, "    \"anchored_ran\": %s,\n    \"table_set_size\": %u,\n    \"pass_bits\": %u,\n",
            anchored_ran ? "true" : "false", t_sz, pass_bits);
    fprintf(out, "    \"table_items\": %" PRIu64 ",\n    \"table_items_expected\": %" PRIu64 ",\n", table_items, table_expected);
    fprintf(out, "    \"queries\": "); print_u64_list(out, queries, 4U); fprintf(out, ",\n");
    fprintf(out, "    \"queries_expected\": "); print_u64_list(out, queries_expected, 4U); fprintf(out, "\n");
    fprintf(out, "  },\n");
    fprintf(out, "  \"stage2\": {\n");
    fprintf(out, "    \"max_total_weight\": %d,\n    \"max_slack_weight\": 3,\n    \"syndrome_bits\": %u,\n", max_weight, r_chk);
    fprintf(out, "    \"kept_copies_of_P\": %u,\n    \"base_points\": %u,\n", k, n_base);
    fprintf(out, "    \"canonical_words\": "); print_u64_list(out, s2_total.canonical_words, MAX_W); fprintf(out, ",\n");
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
        fprintf(out, "    \"triples_checked\": %" PRIu64 ",\n    \"triples_bad\": %" PRIu64 ",\n", mom.triples_checked, mom.triples_bad);
        fprintf(out, "    \"triples_exhaustive\": true\n  },\n");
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
    free(S2.k_col0); free(S2.k_col1);
    free(syn_D); free(anchors); free(is_anchor); free(K_pts);
    free(h_of_pt); free(in_P); free(Gall_kept); free(par_of_kept); free(kept_of_par);
    free(is_punc); free(punc_coords); free(mons_A); free(mons_B);
    free(D.P); free(D.Q); free(D.F); free(D.h);
    return 0;
}
