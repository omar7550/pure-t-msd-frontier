/*
 * msd_phase12_engine2.c -- Independent Exact Verifier Engine 2 for Phase 12 pure-T factories.
 *
 * Written independently of Engine 1 (msd_phase12_engine1.c), using distinct algorithms and data
 * structures at every stage:
 *   1. Matrix builder: descending monomial evaluation order; reverse-order RREF eliminating
 *      punctured coordinates from last to first and taking pivots from the bottom.
 *   2. Localization polynomial f: direct monomial-sum evaluation on every x in F_2^L (no Mobius
 *      transform); highest-bit reduced basis (rbasis_t) check that f * m in rowspace(A_0) for
 *      every m in RM(2, L).
 *   3. Base code D_R: NO row elimination on A.  Point evaluation vectors of P are inserted into a
 *      fully reduced echelon basis indexed by lowest monomial, yielding A_0 from the free monomials.
 *      A_0|_R is reduced via highest-bit basis (rbasis_t) and multiplied by a verified-invertible
 *      deterministic GF(2) r_R x r_R scrambling matrix so pass splitting uses independent check
 *      combinations.
 *   4. Symmetry group G: highest-bit reduced basis checks on G_0, G_1 equivariance mod G_0, and A_0;
 *      union-find for kept-column, R, and P orbits; plain list closure.
 *   5. d(RM(2, L)^perp) = 8: verified affine generators + orbit chain + parallel open-addressing
 *      hash set (no sorting; worker: engine2_bperp_worker).
 *   6. Kept-column moments M_1, M_2, M_3 (worker: engine2_moment_worker):
 *      exhaustive M_1 and M_2; exhaustive M_3 (l < i opposite direction) when N_rows <= 3000, or
 *      exact G-orbit-reduced M_3 in reversed anchor/row order covering 100% of C(N_rows, 3).
 *   7. Stage 1 + Streaming Stage 2 on D_R (weights 1..W, W <= 7):
 *      - Weights 1..min(W, 4): open-addressing hash tables of singles and pairs (no sorting).
 *      - Weights 5..W: MIRRORED canonical column order (T < Q < anchor), flat contiguous
 *        counting-sorted arrays per pass (no linked lists) ordered by (key, t3 ascending) with
 *        L2-resident uint8_t min_t3_lo filter (valid for |R| < 8192), exact 256-bit verify, and
 *        streaming Stage 2 (worker: engine2_pass_worker).
 *      - Stage 2 slack lookups: sorted arrays + binary search for P, K-both, and lazy sorted
 *        P-pairs (exact full 512-bit verification); counting-order 4-wide weight-7 scan checking
 *        w[1] (or w[0] if r_chk <= 64) first; strict duplicate-column rejection and raw G_0/G_1 check.
 *   8. Fail-closed pthread_create / pthread_join checks and symlink-safe output writes.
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

#define ENGINE_NAME "msd_phase12_engine2"
#define ENGINE_ALGO "reverse_rref_point_eval_loc_scrambled_mirrored_flat_sorted_min_t3_bsearch_stage2"
#define MAX_THR 8
#define W_LIM 7
#define NO_IDX 0xFFFFFFFFU

typedef struct { uint64_t q[4]; } s256_t;
typedef struct { uint64_t q[8]; } s512_t;

static inline s256_t z256(void) { return (s256_t){{0, 0, 0, 0}}; }
static inline s256_t x256(s256_t a, s256_t b) {
    return (s256_t){{a.q[0] ^ b.q[0], a.q[1] ^ b.q[1], a.q[2] ^ b.q[2], a.q[3] ^ b.q[3]}};
}
static inline int isz256(s256_t a) { return (a.q[0] | a.q[1] | a.q[2] | a.q[3]) == 0ULL; }
static inline int eq256(s256_t a, s256_t b) {
    return a.q[0] == b.q[0] && a.q[1] == b.q[1] && a.q[2] == b.q[2] && a.q[3] == b.q[3];
}

static inline s512_t z512(void) { return (s512_t){{0, 0, 0, 0, 0, 0, 0, 0}}; }
static inline s512_t x512(s512_t a, s512_t b) {
    s512_t r;
    for (int i = 0; i < 8; i++) r.q[i] = a.q[i] ^ b.q[i];
    return r;
}
static inline int isz512(s512_t a) {
    return (a.q[0] | a.q[1] | a.q[2] | a.q[3] | a.q[4] | a.q[5] | a.q[6] | a.q[7]) == 0ULL;
}
static inline int cmp512(s512_t a, s512_t b) {
    for (int i = 0; i < 8; i++) {
        if (a.q[i] != b.q[i]) return (a.q[i] > b.q[i]) - (a.q[i] < b.q[i]);
    }
    return 0;
}

/* ------------------------------------------------------------------------------------ helpers */

static _Noreturn void fatal(const char *fmt, ...) __attribute__((format(printf, 1, 2)));
static _Noreturn void fatal(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    fputs("ERROR: ", stderr);
    vfprintf(stderr, fmt, ap);
    fputc('\n', stderr);
    va_end(ap);
    exit(1);
}

static void *zalloc(size_t n, size_t sz) {
    void *p = calloc(n ? n : 1U, sz ? sz : 1U);
    if (!p) fatal("out of memory (%zu x %zu)", n, sz);
    return p;
}

static void *alloc_b(size_t sz) {
    void *p = malloc(sz ? sz : 1U);
    if (!p) fatal("out of memory (%zu)", sz);
    return p;
}

static double wall_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static inline int tbit(const uint64_t *v, size_t i) { return (int)((v[i / 64U] >> (i % 64U)) & 1ULL); }
static inline void sbit(uint64_t *v, size_t i) { v[i / 64U] |= 1ULL << (i % 64U); }
static inline void vxor(uint64_t *dst, const uint64_t *src, size_t nw) {
    for (size_t i = 0; i < nw; i++) dst[i] ^= src[i];
}
static inline uint64_t hash64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
static inline uint64_t hash256(s256_t a) {
    return hash64(a.q[0] ^ hash64(a.q[1] ^ hash64(a.q[2] ^ hash64(a.q[3]))));
}

static uint64_t choose_u64(uint64_t n, uint32_t k) {
    if ((uint64_t)k > n) return 0;
    unsigned __int128 acc = 1;
    for (uint32_t i = 0; i < k; i++) {
        acc = acc * (unsigned __int128)(n - i) / (unsigned __int128)(i + 1U);
        if (acc > (unsigned __int128)UINT64_MAX) fatal("binomial overflow");
    }
    return (uint64_t)acc;
}

static uint64_t lifts_formula(uint32_t np, uint32_t nb, uint32_t w, uint32_t ms) {
    unsigned __int128 tot = 0;
    for (uint32_t sk = 0; 2U * sk <= ms; sk++) {
        uint64_t ck = choose_u64((uint64_t)(nb - w), sk);
        for (uint32_t sp = 0; sp + 2U * sk <= ms; sp++) {
            tot += (unsigned __int128)choose_u64((uint64_t)np, sp) * (unsigned __int128)ck;
        }
    }
    tot <<= w;
    if (tot > (unsigned __int128)UINT64_MAX) fatal("lift overflow");
    return (uint64_t)tot;
}

static uint32_t fmul(uint32_t a, uint32_t b, int bits, uint32_t poly) {
    uint32_t acc = 0;
    for (int i = 0; i < bits; i++) {
        if ((b >> (uint32_t)i) & 1U) acc ^= a;
        a <<= 1;
        if ((a >> (uint32_t)bits) & 1U) a ^= poly;
    }
    return acc;
}

static uint32_t ffrob(uint32_t a, int exp, int bits, uint32_t poly) {
    uint32_t y = a;
    for (int i = 0; i < exp; i++) y = fmul(y, y, bits, poly);
    return y;
}

static int spawn_join(void *(*entry)(void *), void *jobs, size_t stride, int nt, const char *what) {
    pthread_t tid[MAX_THR];
    int started = 0, bad = 0;
    if (nt < 1 || nt > MAX_THR) return -1;
    for (int t = 0; t < nt; t++) {
        int rc = pthread_create(&tid[t], NULL, entry, (char *)jobs + (size_t)t * stride);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_create failed for %s[%d] (rc=%d: %s)\n", what, t, rc, strerror(rc));
            bad = 1;
            break;
        }
        started++;
    }
    for (int t = 0; t < started; t++) {
        int rc = pthread_join(tid[t], NULL);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_join failed for %s[%d] (rc=%d: %s)\n", what, t, rc, strerror(rc));
            bad = 1;
        }
    }
    if (started != nt) bad = 1;
    return bad ? -1 : 0;
}

static FILE *open_out_safe(const char *path) {
    struct stat st;
    if (lstat(path, &st) == 0 && S_ISLNK(st.st_mode))
        fatal("refusing to write through symlink '%s'", path);
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC | O_NOFOLLOW, 0644);
    if (fd < 0) fatal("cannot open %s: %s", path, strerror(errno));
    FILE *fp = fdopen(fd, "wb");
    if (!fp) { close(fd); fatal("fdopen failed"); }
    return fp;
}

/* ------------------------------------------------------------------------------------ JSON reader */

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
} spec_t;

static char *slurp(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) fatal("cannot open %s: %s", path, strerror(errno));
    if (fseek(fp, 0, SEEK_END) != 0) fatal("fseek failed");
    long n = ftell(fp);
    if (n < 0) fatal("ftell failed");
    rewind(fp);
    char *s = alloc_b((size_t)n + 1U);
    if (n > 0 && fread(s, 1U, (size_t)n, fp) != (size_t)n) fatal("short read");
    s[n] = '\0';
    fclose(fp);
    if (memchr(s, '\r', (size_t)n) != NULL) fatal("CR/CRLF line endings not allowed");
    return s;
}

static const char *seek_field(const char *js, const char *k) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", k);
    const char *p = strstr(js, pat);
    if (!p) return NULL;
    p += strlen(pat);
    while (*p && (isspace((unsigned char)*p) || *p == ':')) p++;
    return p;
}

static int read_int(const char *js, const char *k, int req, int defv) {
    const char *p = seek_field(js, k);
    if (!p) { if (req) fatal("missing key '%s'", k); return defv; }
    char *e = NULL;
    long v = strtol(p, &e, 10);
    if (e == p) fatal("bad int for '%s'", k);
    return (int)v;
}

static char *read_str(const char *js, const char *k, int req) {
    const char *p = seek_field(js, k);
    if (!p) { if (req) fatal("missing key '%s'", k); return NULL; }
    if (*p != '"') fatal("expected string for '%s'", k);
    p++;
    const char *q = strchr(p, '"');
    if (!q) fatal("unterminated string for '%s'", k);
    size_t len = (size_t)(q - p);
    char *out = alloc_b(len + 1U);
    memcpy(out, p, len);
    out[len] = '\0';
    return out;
}

static uint32_t *read_u32_arr(const char *js, const char *k, uint32_t *nout, int req) {
    const char *p = seek_field(js, k);
    if (!p) { if (req) fatal("missing array '%s'", k); *nout = 0; return NULL; }
    if (*p != '[') fatal("expected '[' for '%s'", k);
    p++;
    uint32_t cap = 64, n = 0;
    uint32_t *a = alloc_b(cap * sizeof(uint32_t));
    while (*p) {
        while (*p && (isspace((unsigned char)*p) || *p == ',')) p++;
        if (*p == ']') { p++; break; }
        char *e = NULL;
        unsigned long v = strtoul(p, &e, 10);
        if (e == p) fatal("bad array element in '%s'", k);
        if (n == cap) { cap *= 2U; a = realloc(a, cap * sizeof(uint32_t)); if (!a) fatal("oom"); }
        a[n++] = (uint32_t)v;
        p = e;
    }
    *nout = n;
    return a;
}

static spec_t load_spec(const char *path) {
    char *js = slurp(path);
    spec_t S;
    memset(&S, 0, sizeof(S));
    char *fam = read_str(js, "family", 1);
    if (strcmp(fam, "uuv_rm2") != 0) fatal("expected family uuv_rm2, got '%s'", fam);
    free(fam);
    S.L = read_int(js, "L", 1, 0);
    S.r = read_int(js, "r", 1, 0);
    S.s = read_int(js, "s", 0, 0);
    if (S.L < 5 || S.L > 15) fatal("L=%d out of range", S.L);
    if (S.r < 1 || 2 * S.r + 2 >= S.L) fatal("2r+2 < L violated");
    S.P = read_u32_arr(js, "points_P", &S.n_P, 1);
    S.Q = read_u32_arr(js, "double_puncture_Q", &S.n_Q, 0);
    S.F = read_u32_arr(js, "witness_flat_F", &S.n_F, 0);
    if (S.n_P > 65535U) fatal("n_P=%u exceeds uint16 bound", S.n_P);
    char *hb = read_str(js, "copies_h_bits", 1);
    if (strlen(hb) != S.n_P) fatal("copies_h_bits length mismatch");
    S.h = alloc_b(S.n_P);
    for (uint32_t i = 0; i < S.n_P; i++) {
        if (hb[i] != '0' && hb[i] != '1') fatal("invalid copy bit");
        S.h[i] = (uint8_t)(hb[i] - '0');
    }
    free(hb);
    uint32_t N = 1U << (uint32_t)S.L;
    uint8_t *chk = zalloc(N, 1);
    for (uint32_t i = 0; i < S.n_P; i++) {
        if (S.P[i] >= N || chk[S.P[i]]) fatal("invalid or duplicate point in P");
        chk[S.P[i]] = 1;
    }
    free(chk);
    if (seek_field(js, "aut_field_bits") != NULL) {
        S.aut_declared = 1;
        S.aut_field_bits = read_int(js, "aut_field_bits", 1, 0);
        S.gf_poly = (uint32_t)read_int(js, "gf_poly", 1, 0);
        S.aut_mul_g = (uint32_t)read_int(js, "aut_mul_g", 1, 1);
        S.aut_frobenius = read_int(js, "aut_frobenius", 0, 0);
        if (S.aut_field_bits < 1 || S.aut_field_bits > S.L) fatal("bad aut_field_bits");
        if (S.aut_frobenius < 0 || S.aut_frobenius > S.aut_field_bits) fatal("bad aut_frobenius");
    }
    if (seek_field(js, "loc_monomials") != NULL) {
        S.loc_declared = 1;
        S.loc_max_deg = read_int(js, "loc_max_deg", 1, 0);
        S.loc_mons = read_u32_arr(js, "loc_monomials", &S.n_loc_mons, 1);
        if (S.loc_max_deg < 0 || S.loc_max_deg + 2 > S.r) fatal("invalid loc_max_deg");
        if (S.n_loc_mons == 0U) fatal("empty loc_monomials");
        for (uint32_t i = 0; i < S.n_loc_mons; i++) {
            uint32_t m = S.loc_mons[i];
            if (m >= N || __builtin_popcount(m) > S.loc_max_deg) fatal("bad loc monomial %u", m);
            if (i > 0U && m <= S.loc_mons[i - 1U]) fatal("loc_monomials not strictly sorted");
        }
    }
    free(js);
    return S;
}

/* ------------------------------------------------------------------------------------ Highest-bit Reduced Basis */

typedef struct {
    uint32_t nbits, nw, rank;
    int32_t *piv_of_bit;
    uint64_t *basis;
} rbasis_t;

static rbasis_t rbasis_init(uint32_t nbits, uint32_t max_rows) {
    rbasis_t B;
    B.nbits = nbits;
    B.nw = (nbits + 63U) / 64U;
    B.rank = 0;
    B.piv_of_bit = alloc_b(nbits * sizeof(int32_t));
    for (uint32_t i = 0; i < nbits; i++) B.piv_of_bit[i] = -1;
    B.basis = zalloc((size_t)(max_rows ? max_rows : 1U) * B.nw, sizeof(uint64_t));
    return B;
}

static int rbasis_insert(rbasis_t *B, const uint64_t *vec) {
    uint64_t *v = alloc_b(B->nw * sizeof(uint64_t));
    memcpy(v, vec, B->nw * sizeof(uint64_t));
    for (int w = (int)B->nw - 1; w >= 0; w--) {
        while (v[w]) {
            uint32_t hb = 63U - (uint32_t)__builtin_clzll(v[w]);
            uint32_t bit = ((uint32_t)w << 6) + hb;
            int32_t rid = B->piv_of_bit[bit];
            if (rid >= 0) {
                vxor(v, B->basis + (size_t)rid * B->nw, (size_t)w + 1U);
            } else {
                uint32_t nr = B->rank++;
                memcpy(B->basis + (size_t)nr * B->nw, v, B->nw * sizeof(uint64_t));
                B->piv_of_bit[bit] = (int32_t)nr;
                free(v);
                return 1;
            }
        }
    }
    free(v);
    return 0;
}

static int rbasis_member(const rbasis_t *B, const uint64_t *vec) {
    uint64_t *v = alloc_b(B->nw * sizeof(uint64_t));
    memcpy(v, vec, B->nw * sizeof(uint64_t));
    for (int w = (int)B->nw - 1; w >= 0; w--) {
        while (v[w]) {
            uint32_t hb = 63U - (uint32_t)__builtin_clzll(v[w]);
            uint32_t bit = ((uint32_t)w << 6) + hb;
            int32_t rid = B->piv_of_bit[bit];
            if (rid < 0) { free(v); return 0; }
            vxor(v, B->basis + (size_t)rid * B->nw, (size_t)w + 1U);
        }
    }
    free(v);
    return 1;
}

static void rbasis_free(rbasis_t *B) {
    free(B->piv_of_bit);
    free(B->basis);
}

static uint32_t rank_via_rbasis(const uint64_t *mat, uint32_t nrows, uint32_t nbits) {
    uint32_t max_r = (nrows < nbits) ? nrows : nbits;
    rbasis_t B = rbasis_init(nbits, max_r + 1U);
    uint32_t nw = B.nw;
    for (uint32_t r = 0; r < nrows; r++) rbasis_insert(&B, mat + (size_t)r * nw);
    uint32_t rk = B.rank;
    rbasis_free(&B);
    return rk;
}

/* ------------------------------------------------------------------------------------ Union-Find */

static uint32_t uf_find(uint32_t *par, uint32_t x) {
    while (par[x] != x) { par[x] = par[par[x]]; x = par[x]; }
    return x;
}

static void uf_union(uint32_t *par, uint32_t a, uint32_t b) {
    a = uf_find(par, a); b = uf_find(par, b);
    if (a != b) { if (a < b) par[b] = a; else par[a] = b; }
}

/* ------------------------------------------------------------------------------------ d(RM(2, L)^perp) = 8 (Parallel Hash Set) */

typedef struct {
    uint64_t lo, hi;
    uint32_t pt; /* NO_IDX if empty */
} bset_slot_t;

static inline int bset_has_gt(const bset_slot_t *ht, uint32_t mask, uint64_t lo, uint64_t hi, uint32_t min_pt) {
    uint32_t h = (uint32_t)hash64(lo ^ hash64(hi)) & mask;
    while (ht[h].pt != NO_IDX) {
        if (ht[h].lo == lo && ht[h].hi == hi && ht[h].pt >= min_pt) return 1;
        h = (h + 1U) & mask;
    }
    return 0;
}

typedef struct {
    const uint64_t (*bcol)[2];
    const bset_slot_t *ht;
    uint32_t ht_mask, nrem;
    const uint32_t *rem;
    uint64_t base0, base1;
    atomic_uint *next_i;
    uint64_t lookups, zcnt;
    int completed;
} bp_job_t;

void *engine2_bperp_worker(void *arg) {
    bp_job_t *J = (bp_job_t *)arg;
    const uint64_t (*bcol)[2] = J->bcol;
    const bset_slot_t *ht = J->ht;
    const uint32_t *rem = J->rem;
    uint32_t mask = J->ht_mask, nrem = J->nrem;
    uint64_t base0 = J->base0, base1 = J->base1;
    uint64_t lookups = 0, zcnt = 0;

    for (;;) {
        uint32_t i = atomic_fetch_add(J->next_i, 1U);
        if (i >= nrem) break;
        uint32_t xi = rem[i];
        uint64_t b0i = base0 ^ bcol[xi][0], b1i = base1 ^ bcol[xi][1];
        lookups++;
        if (bset_has_gt(ht, mask, b0i, b1i, xi + 1U)) {
            for (uint32_t j = i + 1U; j < nrem; j++)
                if (bcol[rem[j]][0] == b0i && bcol[rem[j]][1] == b1i) zcnt++;
        }
        for (uint32_t j = i + 1U; j < nrem; j++) {
            uint32_t xj = rem[j];
            uint64_t t0 = b0i ^ bcol[xj][0], t1 = b1i ^ bcol[xj][1];
            lookups++;
            if (bset_has_gt(ht, mask, t0, t1, xj + 1U)) {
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
} bp_res_t;

static bp_res_t check_bperp_d8(int L, const uint32_t *F, uint32_t n_F, int nt) {
    bp_res_t R;
    memset(&R, 0, sizeof(R));
    uint32_t N = 1U << (uint32_t)L;
    uint32_t nw = (N + 63U) / 64U;
    uint32_t dim_B = 1U + (uint32_t)L + (uint32_t)(L * (L - 1) / 2);
    if (dim_B > 128U) fatal("dim_B > 128");
    R.dim_B = dim_B;
    R.points = N;

    /* Descending monomial order */
    uint32_t *mons = alloc_b(dim_B * sizeof(uint32_t));
    uint32_t idx = 0;
    for (uint32_t m = N; m > 0U; m--) {
        uint32_t mm = m - 1U;
        if (__builtin_popcount(mm) <= 2) mons[idx++] = mm;
    }
    uint64_t *Bmat = zalloc((size_t)dim_B * nw, sizeof(uint64_t));
    for (uint32_t i = 0; i < dim_B; i++) {
        uint64_t *row = Bmat + (size_t)i * nw;
        for (uint32_t x = 0; x < N; x++) if ((x & mons[i]) == mons[i]) sbit(row, x);
    }
    free(mons);
    rbasis_t RB = rbasis_init(N, dim_B + 1U);
    for (uint32_t i = 0; i < dim_B; i++) rbasis_insert(&RB, Bmat + (size_t)i * nw);
    if (RB.rank != dim_B) fatal("RM(2,L) rank error");

    uint32_t *perm = alloc_b(N * sizeof(uint32_t));
    uint64_t *prow = alloc_b(nw * sizeof(uint64_t));
    uint32_t gcnt = 0;
    for (int i = 0; i < L; i++) {
        for (uint32_t x = 0; x < N; x++) perm[x] = x ^ (1U << (uint32_t)i);
        for (uint32_t r = 0; r < dim_B; r++) {
            memset(prow, 0, nw * sizeof(uint64_t));
            for (uint32_t x = 0; x < N; x++) if (tbit(Bmat + (size_t)r * nw, x)) sbit(prow, perm[x]);
            if (!rbasis_member(&RB, prow)) fatal("translation %d failed", i);
        }
        gcnt++;
    }
    for (int i = 0; i < L; i++) {
        for (int j = 0; j < L; j++) {
            if (i == j) continue;
            for (uint32_t x = 0; x < N; x++) perm[x] = x ^ (((x >> (uint32_t)j) & 1U) << (uint32_t)i);
            for (uint32_t r = 0; r < dim_B; r++) {
                memset(prow, 0, nw * sizeof(uint64_t));
                for (uint32_t x = 0; x < N; x++) if (tbit(Bmat + (size_t)r * nw, x)) sbit(prow, perm[x]);
                if (!rbasis_member(&RB, prow)) fatal("transvection (%d,%d) failed", i, j);
            }
            gcnt++;
        }
    }
    R.gens_verified = gcnt;
    free(prow); free(perm); rbasis_free(&RB);

    /* Orbit chain via union-find */
    uint32_t fixed[4] = {0U, 1U, 2U, 4U};
    uint32_t *par = alloc_b(N * sizeof(uint32_t));
    for (int st = 0; st < 4; st++) {
        for (uint32_t x = 0; x < N; x++) par[x] = x;
        if (st == 0) {
            for (int i = 0; i < L; i++)
                for (uint32_t x = 0; x < N; x++) uf_union(par, x, x ^ (1U << (uint32_t)i));
        }
        for (int i = 0; i < L; i++) {
            for (int j = 0; j < L; j++) {
                if (i == j) continue;
                int ok = 1;
                for (int s = 0; s < st; s++) {
                    uint32_t p = fixed[s];
                    if ((p ^ (((p >> (uint32_t)j) & 1U) << (uint32_t)i)) != p) { ok = 0; break; }
                }
                if (!ok) continue;
                for (uint32_t x = 0; x < N; x++) uf_union(par, x, x ^ (((x >> (uint32_t)j) & 1U) << (uint32_t)i));
            }
        }
        uint32_t root = uf_find(par, fixed[st]), cnt = 0;
        for (uint32_t x = 0; x < N; x++) if (uf_find(par, x) == root) cnt++;
        R.orbit_chain[st] = cnt;
    }
    free(par);
    if (R.orbit_chain[0] != N || R.orbit_chain[1] != N - 1U || R.orbit_chain[2] != N - 2U || R.orbit_chain[3] != N - 4U)
        fatal("orbit chain mismatch");

    uint64_t (*bcol)[2] = zalloc(N, sizeof(*bcol));
    uint32_t ht_sz = 16U;
    while (ht_sz < N * 4U) ht_sz <<= 1;
    uint32_t ht_mask = ht_sz - 1U;
    bset_slot_t *ht = alloc_b(ht_sz * sizeof(bset_slot_t));
    for (uint32_t i = 0; i < ht_sz; i++) ht[i].pt = NO_IDX;
    for (uint32_t x = 0; x < N; x++) {
        uint64_t lo = 0, hi = 0;
        for (uint32_t i = 0; i < dim_B; i++) {
            if (tbit(Bmat + (size_t)i * nw, x)) {
                if (i < 64U) lo |= 1ULL << i;
                else hi |= 1ULL << (i - 64U);
            }
        }
        bcol[x][0] = lo; bcol[x][1] = hi;
        uint32_t h = (uint32_t)hash64(lo ^ hash64(hi)) & ht_mask;
        while (ht[h].pt != NO_IDX) h = (h + 1U) & ht_mask;
        ht[h] = (bset_slot_t){lo, hi, x};
    }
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
    uint32_t *rem = alloc_b(N * sizeof(uint32_t));
    uint32_t nrem = 0;
    for (uint32_t x = 3; x < N; x++) if (x != 4U) rem[nrem++] = x;
    lookups++;
    if ((base0 | base1) == 0ULL) zcnt++;
    lookups++;
    if (bset_has_gt(ht, ht_mask, base0, base1, 3U)) {
        for (uint32_t i = 0; i < nrem; i++)
            if (bcol[rem[i]][0] == base0 && bcol[rem[i]][1] == base1) zcnt++;
    }

    atomic_uint next_i;
    atomic_init(&next_i, 0U);
    bp_job_t jobs[MAX_THR];
    memset(jobs, 0, sizeof(jobs));
    for (int t = 0; t < nt; t++) {
        jobs[t].bcol = bcol; jobs[t].ht = ht; jobs[t].ht_mask = ht_mask;
        jobs[t].rem = rem; jobs[t].nrem = nrem;
        jobs[t].base0 = base0; jobs[t].base1 = base1; jobs[t].next_i = &next_i;
    }
    if (spawn_join(engine2_bperp_worker, jobs, sizeof(bp_job_t), nt, "engine2_bperp_worker") != 0)
        fatal("bperp workers failed");
    for (int t = 0; t < nt; t++) {
        if (!jobs[t].completed) fatal("bperp worker %d incomplete", t);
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
    free(rem); free(ht); free(bcol);
    return R;
}

/* ------------------------------------------------------------------------------------ Moments M1, M2, M3 (Opposite Direction) */

typedef struct {
    const uint64_t *row_maj, *col_maj;
    uint32_t N_rows, k_logical, n_cols, nw_col, nw_row;
    int orbit_reduced;
    const uint8_t *is_P_anchor_rev; /* k_logical in REVERSED canonical P order (anchor at end of each orbit!) */
    atomic_uint *next_idx;
    uint64_t pairs_checked, pairs_bad, triples_direct, triples_bad;
    int completed;
} mom2_job_t;

void *engine2_moment_worker(void *arg) {
    mom2_job_t *J = (mom2_job_t *)arg;
    uint32_t nr = J->N_rows, k = J->k_logical, nwc = J->nw_col, nwr = J->nw_row;
    uint64_t *acc = alloc_b(nwr * sizeof(uint64_t));

    for (;;) {
        uint32_t seq = atomic_fetch_add(J->next_idx, 1U);
        if (seq >= nr) break;
        /* Process rows in reverse order j = nr - 1 - seq */
        uint32_t j = nr - 1U - seq;
        const uint64_t *rj = J->row_maj + (size_t)j * nwc;

        if (!J->orbit_reduced) {
            /* Exhaustive: pairs (i < j), check l < i! */
            for (uint32_t i = 0; i < j; i++) {
                const uint64_t *ri = J->row_maj + (size_t)i * nwc;
                uint32_t u_lim = (i + 63U) / 64U;
                if (u_lim > 0U) memset(acc, 0, (size_t)u_lim * sizeof(uint64_t));
                uint32_t par = 0;
                for (uint32_t w = 0; w < nwc; w++) {
                    uint64_t both = ri[w] & rj[w];
                    if (!both) continue;
                    par ^= (uint32_t)__builtin_parityll(both);
                    if (u_lim > 0U) {
                        uint32_t base = w << 6;
                        while (both) {
                            uint32_t tz = (uint32_t)__builtin_ctzll(both);
                            both &= both - 1ULL;
                            const uint64_t *cm = J->col_maj + (size_t)(base + tz) * nwr;
                            for (uint32_t u = 0; u < u_lim; u++) acc[u] ^= cm[u];
                        }
                    }
                }
                J->pairs_checked++;
                if (par) J->pairs_bad++;
                if (i > 0U) {
                    J->triples_direct += (uint64_t)i;
                    uint32_t full_w = i >> 6, rem_b = i & 63U;
                    uint32_t bad = 0;
                    for (uint32_t u = 0; u < full_w; u++) bad += (uint32_t)__builtin_popcountll(acc[u]);
                    if (rem_b) bad += (uint32_t)__builtin_popcountll(acc[full_w] & ((1ULL << rem_b) - 1ULL));
                    J->triples_bad += bad;
                }
            }
        } else {
            /* Mirrored exact G-orbit-reduced M3:
             * Row layout: [0..k-1] = G_1 in REVERSED canonical P-orbit order (anchors at end of each orbit); [k..nr-1] = G_0.
             * Pairs (i < j):
             *   - Case 1 (G_0, G_0, all): i >= k, j > i -> check l in [0..k-1] and l in [k..i-1].
             *   - Case 2 (G_1_anchor, G_0, G_1): i < k && is_P_anchor_rev[i], j >= k -> check l in [0..k-1] \ {i}.
             *   - Case 3 (G_1, G_1_anchor, G_1): i < j < k && is_P_anchor_rev[j] -> check l in [0..i-1].
             */
            int j_is_anc = (j < k && J->is_P_anchor_rev[j]) ? 1 : 0;
            for (uint32_t i = 0; i < j; i++) {
                const uint64_t *ri = J->row_maj + (size_t)i * nwc;
                int need_m3 = 0;
                uint32_t u_lim = 0;
                if (i >= k) {
                    need_m3 = 1;
                    u_lim = (i + 63U) / 64U;
                } else if (j >= k && J->is_P_anchor_rev[i]) {
                    need_m3 = 2;
                    u_lim = (k + 63U) / 64U;
                } else if (j_is_anc) {
                    need_m3 = 3;
                    u_lim = (i + 63U) / 64U;
                }

                uint32_t par = 0;
                if (!need_m3) {
                    for (uint32_t w = 0; w < nwc; w++) par ^= (uint32_t)__builtin_parityll(ri[w] & rj[w]);
                } else {
                    if (u_lim > 0U) memset(acc, 0, (size_t)u_lim * sizeof(uint64_t));
                    for (uint32_t w = 0; w < nwc; w++) {
                        uint64_t both = ri[w] & rj[w];
                        if (!both) continue;
                        par ^= (uint32_t)__builtin_parityll(both);
                        if (u_lim > 0U) {
                            uint32_t base = w << 6;
                            while (both) {
                                uint32_t tz = (uint32_t)__builtin_ctzll(both);
                                both &= both - 1ULL;
                                const uint64_t *cm = J->col_maj + (size_t)(base + tz) * nwr;
                                for (uint32_t u = 0; u < u_lim; u++) acc[u] ^= cm[u];
                            }
                        }
                    }
                    if (need_m3 == 1) {
                        /* Check l in [0..i-1] (covers [0..k-1] and [k..i-1]!) */
                        uint32_t full_w = i >> 6, rem_b = i & 63U;
                        uint32_t bad = 0;
                        for (uint32_t u = 0; u < full_w; u++) bad += (uint32_t)__builtin_popcountll(acc[u]);
                        if (rem_b) bad += (uint32_t)__builtin_popcountll(acc[full_w] & ((1ULL << rem_b) - 1ULL));
                        J->triples_direct += (uint64_t)i;
                        J->triples_bad += bad;
                    } else if (need_m3 == 2) {
                        acc[i >> 6] &= ~(1ULL << (i & 63U));
                        uint32_t k_w = k >> 6, k_b = k & 63U;
                        uint32_t bad = 0;
                        for (uint32_t u = 0; u < k_w; u++) bad += (uint32_t)__builtin_popcountll(acc[u]);
                        if (k_b) bad += (uint32_t)__builtin_popcountll(acc[k_w] & ((1ULL << k_b) - 1ULL));
                        J->triples_direct += (uint64_t)(k - 1U);
                        J->triples_bad += bad;
                    } else if (i > 0U) {
                        uint32_t full_w = i >> 6, rem_b = i & 63U;
                        uint32_t bad = 0;
                        for (uint32_t u = 0; u < full_w; u++) bad += (uint32_t)__builtin_popcountll(acc[u]);
                        if (rem_b) bad += (uint32_t)__builtin_popcountll(acc[full_w] & ((1ULL << rem_b) - 1ULL));
                        J->triples_direct += (uint64_t)i;
                        J->triples_bad += bad;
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
} mom2_res_t;

static mom2_res_t verify_moments_e2(const uint64_t *G_all, uint32_t N_rows, uint32_t k_logical, uint32_t n_cols,
                                    int orbit_reduced, const uint8_t *is_P_anchor_rev, uint32_t n_P_anchors, int nt) {
    double t0 = wall_sec();
    mom2_res_t M;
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

    uint64_t *col_maj = zalloc((size_t)n_cols * nwr, sizeof(uint64_t));
    for (uint32_t i = 0; i < N_rows; i++) {
        const uint64_t *ri = G_all + (size_t)i * nwc;
        for (uint32_t w = 0; w < nwc; w++) {
            uint64_t x = ri[w];
            uint32_t base = w << 6;
            while (x) {
                uint32_t tz = (uint32_t)__builtin_ctzll(x);
                x &= x - 1ULL;
                sbit(col_maj + (size_t)(base + tz) * nwr, i);
            }
        }
    }

    atomic_uint next_idx;
    atomic_init(&next_idx, 0U);
    mom2_job_t jobs[MAX_THR];
    memset(jobs, 0, sizeof(jobs));
    for (int t = 0; t < nt; t++) {
        jobs[t].row_maj = G_all; jobs[t].col_maj = col_maj;
        jobs[t].N_rows = N_rows; jobs[t].k_logical = k_logical;
        jobs[t].n_cols = n_cols; jobs[t].nw_col = nwc; jobs[t].nw_row = nwr;
        jobs[t].orbit_reduced = orbit_reduced;
        jobs[t].is_P_anchor_rev = is_P_anchor_rev;
        jobs[t].next_idx = &next_idx;
    }
    if (spawn_join(engine2_moment_worker, jobs, sizeof(mom2_job_t), nt, "engine2_moment_worker") != 0)
        fatal("moment workers failed");
    for (int t = 0; t < nt; t++) {
        if (!jobs[t].completed) fatal("moment worker %d incomplete", t);
        M.pairs_checked += jobs[t].pairs_checked;
        M.pairs_bad += jobs[t].pairs_bad;
        M.triples_direct += jobs[t].triples_direct;
        M.triples_bad += jobs[t].triples_bad;
    }
    free(col_maj);
    if (M.pairs_checked != choose_u64(N_rows, 2)) fatal("moment pair mismatch");
    M.triples_covered = choose_u64(N_rows, 3);
    if (!orbit_reduced && M.triples_direct != M.triples_covered) fatal("moment triple mismatch");
    M.passed = (M.singles_bad == 0 && M.pairs_bad == 0 && M.triples_bad == 0) ? 1 : 0;
    M.sec = wall_sec() - t0;
    return M;
}

/* ------------------------------------------------------------------------------------ Stage 2 (Sorted Arrays + Binary Search) */

typedef struct { s512_t syn; uint32_t idx; } s512_ent_t;
typedef struct { uint64_t key_q0; uint32_t packed_ij; } pp_ent_t;

static int cmp_s512_ent(const void *a, const void *b) {
    const s512_ent_t *x = (const s512_ent_t *)a, *y = (const s512_ent_t *)b;
    int c = cmp512(x->syn, y->syn);
    return c ? c : ((x->idx > y->idx) - (x->idx < y->idx));
}

static int cmp_pp_ent(const void *a, const void *b) {
    const pp_ent_t *x = (const pp_ent_t *)a, *y = (const pp_ent_t *)b;
    if (x->key_q0 != y->key_q0) return (x->key_q0 > y->key_q0) - (x->key_q0 < y->key_q0);
    return (x->packed_ij > y->packed_ij) - (x->packed_ij < y->packed_ij);
}

typedef struct {
    uint32_t n_P, n_base, n_loc_base, r_chk, max_weight, tamper;
    s512_t *p_syn;
    uint32_t *p_col;
    s512_t *k_c0, *k_c1, *k_diff; /* mirrored R order */
    uint32_t *k_col0, *k_col1, *R_pts_m;

    s512_t *allK_diff;
    uint32_t *allK_col0, *allK_col1, *allK_pts;

    const uint64_t *G0_kept, *G1_kept;
    uint32_t n_kept, nw_kept;

    s512_ent_t *p_sorted;
    s512_ent_t *k_sorted;
    pp_ent_t *pp_sorted;
    uint64_t n_pp;
    pthread_mutex_t pp_mu;
    atomic_int pp_built;
} s2_ctx_t;

#define MAX_S2_SLACK 3U

typedef struct {
    uint64_t canonical_words[W_LIM];
    uint64_t unsearched_slack_words[W_LIM];
    uint64_t lifts[W_LIM];
    uint64_t accepted[W_LIM];
    uint64_t harmful[W_LIM];
    uint64_t acc_none, acc_one_P, acc_two_P, acc_pair_K, acc_three_P, acc_one_P_and_pair_K;
    uint32_t least_acc_w, least_acc_cols[W_LIM];
    uint32_t least_base_w, least_base_pts[W_LIM];
} s2_stat_t;

static void isort_u32(uint32_t *a, uint32_t n) {
    for (uint32_t i = 1; i < n; i++) {
        uint32_t v = a[i], j = i;
        while (j > 0 && a[j - 1U] > v) { a[j] = a[j - 1U]; j--; }
        a[j] = v;
    }
}

static void rec_base_e2(s2_stat_t *st, const uint32_t *pts, uint32_t w) {
    uint32_t tmp[W_LIM];
    for (uint32_t i = 0; i < w; i++) tmp[i] = pts[i];
    isort_u32(tmp, w);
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

static void rec_acc_e2(const s2_ctx_t *C, s2_stat_t *st, const uint32_t *cols, uint32_t w, int skind) {
    uint32_t tmp[W_LIM];
    for (uint32_t i = 0; i < w; i++) {
        if (cols[i] >= C->n_kept) fatal("accepted col out of range");
        tmp[i] = cols[i];
    }
    isort_u32(tmp, w);
    for (uint32_t i = 1U; i < w; i++) {
        if (tmp[i] == tmp[i - 1U]) fatal("duplicate column %u in accepted witness", tmp[i]);
    }
    int harm = 1;
    if (!C->tamper) {
        for (uint32_t r = 0; r < C->r_chk; r++) {
            const uint64_t *row = C->G0_kept + (size_t)r * C->nw_kept;
            int par = 0;
            for (uint32_t i = 0; i < w; i++) par ^= tbit(row, tmp[i]);
            if (par) fatal("accepted lift failed raw G_0 recheck");
        }
        uint32_t lw = 0;
        for (uint32_t r = 0; r < C->n_P; r++) {
            const uint64_t *row = C->G1_kept + (size_t)r * C->nw_kept;
            int par = 0;
            for (uint32_t i = 0; i < w; i++) par ^= tbit(row, tmp[i]);
            if (par) { lw = 1; break; }
        }
        harm = (lw > 0) ? 1 : 0;
    }
    st->accepted[w - 1U]++;
    if (harm) st->harmful[w - 1U]++;
    switch (skind) {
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

static void merge_stat_e2(s2_stat_t *d, const s2_stat_t *s) {
    for (int i = 0; i < W_LIM; i++) {
        d->canonical_words[i] += s->canonical_words[i];
        d->unsearched_slack_words[i] += s->unsearched_slack_words[i];
        d->lifts[i] += s->lifts[i];
        d->accepted[i] += s->accepted[i];
        d->harmful[i] += s->harmful[i];
    }
    d->acc_none += s->acc_none;
    d->acc_one_P += s->acc_one_P;
    d->acc_two_P += s->acc_two_P;
    d->acc_pair_K += s->acc_pair_K;
    d->acc_three_P += s->acc_three_P;
    d->acc_one_P_and_pair_K += s->acc_one_P_and_pair_K;
    if (s->least_base_w > 0) rec_base_e2(d, s->least_base_pts, s->least_base_w);
    if (s->least_acc_w > 0) {
        uint32_t w = s->least_acc_w;
        if (d->least_acc_w == 0 || w < d->least_acc_w) {
            d->least_acc_w = w;
            memcpy(d->least_acc_cols, s->least_acc_cols, w * sizeof(uint32_t));
        } else if (w == d->least_acc_w) {
            for (uint32_t i = 0; i < w; i++) {
                if (s->least_acc_cols[i] != d->least_acc_cols[i]) {
                    if (s->least_acc_cols[i] < d->least_acc_cols[i]) memcpy(d->least_acc_cols, s->least_acc_cols, w * sizeof(uint32_t));
                    break;
                }
            }
        }
    }
}

static void s2_init_sorted(s2_ctx_t *C) {
    C->p_sorted = alloc_b(C->n_P * sizeof(s512_ent_t));
    for (uint32_t i = 0; i < C->n_P; i++) C->p_sorted[i] = (s512_ent_t){C->p_syn[i], i};
    qsort(C->p_sorted, C->n_P, sizeof(s512_ent_t), cmp_s512_ent);

    C->k_sorted = alloc_b(C->n_base * sizeof(s512_ent_t));
    for (uint32_t i = 0; i < C->n_base; i++) C->k_sorted[i] = (s512_ent_t){C->allK_diff[i], i};
    qsort(C->k_sorted, C->n_base, sizeof(s512_ent_t), cmp_s512_ent);

    C->pp_sorted = NULL;
    C->n_pp = 0;
    pthread_mutex_init(&C->pp_mu, NULL);
    atomic_init(&C->pp_built, 0);
}

static inline uint64_t rotl64_e2(uint64_t x, unsigned r) {
    return (x << r) | (x >> (64U - r));
}

static inline uint64_t fold64_e2(s512_t s) {
    return s.q[0] ^ rotl64_e2(s.q[1], 11U) ^ rotl64_e2(s.q[2], 23U) ^ rotl64_e2(s.q[3], 31U) ^
           rotl64_e2(s.q[4], 41U) ^ rotl64_e2(s.q[5], 47U) ^ rotl64_e2(s.q[6], 59U) ^ rotl64_e2(s.q[7], 5U);
}

static void s2_ensure_pp_sorted(s2_ctx_t *C) {
    if (atomic_load_explicit(&C->pp_built, memory_order_acquire)) return;
    pthread_mutex_lock(&C->pp_mu);
    if (!atomic_load_explicit(&C->pp_built, memory_order_relaxed)) {
        if (C->n_P >= 2U) {
            uint64_t npp = (uint64_t)C->n_P * (uint64_t)(C->n_P - 1U) / 2U;
            C->n_pp = npp;
            C->pp_sorted = alloc_b((size_t)npp * sizeof(pp_ent_t));
            uint64_t *pf = alloc_b(C->n_P * sizeof(uint64_t));
            for (uint32_t i = 0; i < C->n_P; i++) pf[i] = fold64_e2(C->p_syn[i]);
            uint64_t idx = 0;
            for (uint32_t i = 0; i < C->n_P; i++) {
                uint64_t si = pf[i];
                for (uint32_t j = i + 1U; j < C->n_P; j++) {
                    C->pp_sorted[idx++] = (pp_ent_t){si ^ pf[j], (i << 16) | j};
                }
            }
            free(pf);
            qsort(C->pp_sorted, (size_t)npp, sizeof(pp_ent_t), cmp_pp_ent);
        }
        atomic_store_explicit(&C->pp_built, 1, memory_order_release);
    }
    pthread_mutex_unlock(&C->pp_mu);
}

static void s2_free_sorted(s2_ctx_t *C) {
    free(C->p_sorted);
    free(C->k_sorted);
    free(C->pp_sorted);
    pthread_mutex_destroy(&C->pp_mu);
}

static inline uint32_t lb_s512(const s512_ent_t *a, uint32_t n, s512_t target) {
    uint32_t lo = 0, hi = n;
    while (lo < hi) {
        uint32_t m = lo + ((hi - lo) >> 1);
        if (cmp512(a[m].syn, target) < 0) lo = m + 1U;
        else hi = m;
    }
    return lo;
}

static inline uint64_t lb_pp(const pp_ent_t *a, uint64_t n, uint64_t key) {
    uint64_t lo = 0, hi = n;
    while (lo < hi) {
        uint64_t m = lo + ((hi - lo) >> 1);
        if (a[m].key_q0 < key) lo = m + 1U;
        else hi = m;
    }
    return lo;
}

static inline void s2_lift_w7_count4(const s2_ctx_t *C, s2_stat_t *st, const uint32_t mp[7]) {
    st->canonical_words[6]++;
    st->lifts[6] += 128ULL;
    uint32_t pts[7];
    for (int i = 0; i < 7; i++) pts[i] = C->R_pts_m[mp[i]];
    if (st->least_base_w == 0 || st->least_base_w >= 7U) rec_base_e2(st, pts, 7U);

    uint64_t b = fold64_e2(C->k_c0[mp[0]]) ^ fold64_e2(C->k_c0[mp[1]]) ^ fold64_e2(C->k_c0[mp[2]]) ^
                 fold64_e2(C->k_c0[mp[3]]) ^ fold64_e2(C->k_c0[mp[4]]) ^ fold64_e2(C->k_c0[mp[5]]) ^
                 fold64_e2(C->k_c0[mp[6]]);
    uint64_t d0 = fold64_e2(C->k_diff[mp[0]]), d1 = fold64_e2(C->k_diff[mp[1]]);
    uint64_t d2 = fold64_e2(C->k_diff[mp[2]]), d3 = fold64_e2(C->k_diff[mp[3]]);
    uint64_t d4 = fold64_e2(C->k_diff[mp[4]]), d5 = fold64_e2(C->k_diff[mp[5]]), d6 = fold64_e2(C->k_diff[mp[6]]);

    for (uint32_t hi = 0; hi < 32U; hi++) {
        uint64_t cur = b ^ ((hi & 1U) ? d2 : 0ULL) ^ ((hi & 2U) ? d3 : 0ULL) ^
                       ((hi & 4U) ? d4 : 0ULL) ^ ((hi & 8U) ? d5 : 0ULL) ^ ((hi & 16U) ? d6 : 0ULL);
        uint64_t v0 = cur, v1 = cur ^ d0, v2 = cur ^ d1, v3 = v1 ^ d1;
        if ((v0 == 0ULL) | (v1 == 0ULL) | (v2 == 0ULL) | (v3 == 0ULL)) {
            uint64_t vs[4] = {v0, v1, v2, v3};
            for (uint32_t lo = 0; lo < 4U; lo++) {
                if (vs[lo] == 0ULL) {
                    uint32_t m = (hi << 2) | lo;
                    s512_t full = z512();
                    uint32_t cols[7];
                    for (int i = 0; i < 7; i++) {
                        if ((m >> (uint32_t)i) & 1U) { full = x512(full, C->k_c1[mp[i]]); cols[i] = C->k_col1[mp[i]]; }
                        else { full = x512(full, C->k_c0[mp[i]]); cols[i] = C->k_col0[mp[i]]; }
                    }
                    if (isz512(full)) rec_acc_e2(C, st, cols, 7U, 0);
                }
            }
        }
    }
}

static void s2_lift_general(s2_ctx_t *C, s2_stat_t *st, const uint32_t *mp, uint32_t w) {
    uint32_t ms = (C->max_weight > w) ? (C->max_weight - w) : 0U;
    uint32_t ss = (ms > MAX_S2_SLACK) ? MAX_S2_SLACK : ms;
    if (ms > MAX_S2_SLACK) st->unsearched_slack_words[w - 1U]++;
    if (ss >= 2U) s2_ensure_pp_sorted(C);
    st->canonical_words[w - 1U]++;
    st->lifts[w - 1U] += lifts_formula(C->n_P, C->n_base, w, ss);
    uint32_t pts[W_LIM];
    for (uint32_t i = 0; i < w; i++) pts[i] = C->R_pts_m[mp[i]];
    if (st->least_base_w == 0 || w <= st->least_base_w) rec_base_e2(st, pts, w);

    uint32_t n_masks = 1U << w;
    for (uint32_t mask = 0; mask < n_masks; mask++) {
        s512_t cur = z512();
        uint32_t base_cols[W_LIM];
        for (uint32_t i = 0; i < w; i++) {
            if ((mask >> i) & 1U) { cur = x512(cur, C->k_c1[mp[i]]); base_cols[i] = C->k_col1[mp[i]]; }
            else { cur = x512(cur, C->k_c0[mp[i]]); base_cols[i] = C->k_col0[mp[i]]; }
        }
        if (isz512(cur)) rec_acc_e2(C, st, base_cols, w, 0);

        if (ms >= 1U) {
            uint32_t lo = lb_s512(C->p_sorted, C->n_P, cur);
            while (lo < C->n_P && cmp512(C->p_sorted[lo].syn, cur) == 0) {
                uint32_t cols[W_LIM + 3];
                memcpy(cols, base_cols, w * sizeof(uint32_t));
                cols[w] = C->p_col[C->p_sorted[lo].idx];
                rec_acc_e2(C, st, cols, w + 1U, 1);
                lo++;
            }
        }
        if (ms >= 2U) {
            if (C->pp_sorted) {
                uint64_t fk = fold64_e2(cur);
                uint64_t lo = lb_pp(C->pp_sorted, C->n_pp, fk);
                while (lo < C->n_pp && C->pp_sorted[lo].key_q0 == fk) {
                    uint32_t pi = C->pp_sorted[lo].packed_ij >> 16, pj = C->pp_sorted[lo].packed_ij & 0xFFFFU;
                    if (cmp512(x512(C->p_syn[pi], C->p_syn[pj]), cur) == 0) {
                        uint32_t cols[W_LIM + 3];
                        memcpy(cols, base_cols, w * sizeof(uint32_t));
                        cols[w] = C->p_col[pi]; cols[w + 1U] = C->p_col[pj];
                        rec_acc_e2(C, st, cols, w + 2U, 2);
                    }
                    lo++;
                }
            }
            uint32_t lo = lb_s512(C->k_sorted, C->n_base, cur);
            while (lo < C->n_base && cmp512(C->k_sorted[lo].syn, cur) == 0) {
                uint32_t kp = C->k_sorted[lo].idx;
                uint32_t kpt = C->allK_pts[kp];
                int in_u = 0;
                for (uint32_t i = 0; i < w; i++) if (pts[i] == kpt) { in_u = 1; break; }
                if (!in_u) {
                    uint32_t cols[W_LIM + 3];
                    memcpy(cols, base_cols, w * sizeof(uint32_t));
                    cols[w] = C->allK_col0[kp]; cols[w + 1U] = C->allK_col1[kp];
                    rec_acc_e2(C, st, cols, w + 2U, 3);
                }
                lo++;
            }
        }
        if (ms >= 3U) {
            for (uint32_t p0 = 0; p0 < C->n_P; p0++) {
                s512_t rem = x512(cur, C->p_syn[p0]);
                if (C->pp_sorted) {
                    uint64_t rfk = fold64_e2(rem);
                    uint64_t lo = lb_pp(C->pp_sorted, C->n_pp, rfk);
                    while (lo < C->n_pp && C->pp_sorted[lo].key_q0 == rfk) {
                        uint32_t p1 = C->pp_sorted[lo].packed_ij >> 16, p2 = C->pp_sorted[lo].packed_ij & 0xFFFFU;
                        if (p0 < p1 && cmp512(x512(C->p_syn[p1], C->p_syn[p2]), rem) == 0) {
                            uint32_t cols[W_LIM + 3];
                            memcpy(cols, base_cols, w * sizeof(uint32_t));
                            cols[w] = C->p_col[p0]; cols[w + 1U] = C->p_col[p1]; cols[w + 2U] = C->p_col[p2];
                            rec_acc_e2(C, st, cols, w + 3U, 4);
                        }
                        lo++;
                    }
                }
                uint32_t lo = lb_s512(C->k_sorted, C->n_base, rem);
                while (lo < C->n_base && cmp512(C->k_sorted[lo].syn, rem) == 0) {
                    uint32_t kp = C->k_sorted[lo].idx;
                    uint32_t kpt = C->allK_pts[kp];
                    int in_u = 0;
                    for (uint32_t i = 0; i < w; i++) if (pts[i] == kpt) { in_u = 1; break; }
                    if (!in_u) {
                        uint32_t cols[W_LIM + 3];
                        memcpy(cols, base_cols, w * sizeof(uint32_t));
                        cols[w] = C->p_col[p0]; cols[w + 1U] = C->allK_col0[kp]; cols[w + 2U] = C->allK_col1[kp];
                        rec_acc_e2(C, st, cols, w + 3U, 5);
                    }
                    lo++;
                }
            }
        }
    }
}

/* ------------------------------------------------------------------------------------ Stage 1 Weights 1..4 (Open-Addressing Hash Tables) */

typedef struct { s256_t syn; uint32_t val; } htab_slot_t;

static void search_w1_to_w4_hash(const s256_t *syn_m, uint32_t nR, const uint8_t *is_anc_m,
                                 uint32_t W, s2_ctx_t *S2, s2_stat_t *st, uint64_t all_cnt[4]) {
    memset(all_cnt, 0, 4 * sizeof(uint64_t));
    for (uint32_t i = 0; i < nR; i++) {
        if (isz256(syn_m[i])) {
            all_cnt[0]++;
            if (is_anc_m[i]) { uint32_t p[1] = {i}; s2_lift_general(S2, st, p, 1U); }
        }
    }
    if (W < 2U) return;

    uint32_t ssz = 16U;
    while (ssz < nR * 4U) ssz <<= 1;
    uint32_t smask = ssz - 1U;
    htab_slot_t *sh = alloc_b(ssz * sizeof(htab_slot_t));
    for (uint32_t i = 0; i < ssz; i++) sh[i].val = NO_IDX;
    for (uint32_t j = 0; j < nR; j++) {
        s256_t s = syn_m[j];
        uint32_t h = (uint32_t)hash256(s) & smask;
        while (sh[h].val != NO_IDX) {
            if (eq256(sh[h].syn, s)) {
                all_cnt[1]++;
                if (is_anc_m[j]) { uint32_t p[2] = {sh[h].val, j}; s2_lift_general(S2, st, p, 2U); }
            }
            h = (h + 1U) & smask;
        }
        sh[h] = (htab_slot_t){s, j};
    }
    if (W < 3U) { free(sh); return; }

    for (uint32_t i = 0; i < nR; i++) {
        for (uint32_t j = i + 1U; j < nR; j++) {
            s256_t target = x256(syn_m[i], syn_m[j]);
            uint32_t h = (uint32_t)hash256(target) & smask;
            while (sh[h].val != NO_IDX) {
                if (eq256(sh[h].syn, target) && sh[h].val > j) {
                    all_cnt[2]++;
                    uint32_t k = sh[h].val;
                    if (is_anc_m[k]) { uint32_t p[3] = {i, j, k}; s2_lift_general(S2, st, p, 3U); }
                }
                h = (h + 1U) & smask;
            }
        }
    }
    free(sh);
    if (W < 4U) return;

    uint64_t np = (uint64_t)nR * (uint64_t)(nR - 1U) / 2U;
    uint64_t psz = 16ULL;
    while (psz < np * 2U + 16ULL) psz <<= 1;
    if (psz > (1ULL << 29)) fatal("pair hash too large");
    uint32_t pmask = (uint32_t)(psz - 1ULL);
    htab_slot_t *ph = alloc_b((size_t)psz * sizeof(htab_slot_t));
    for (size_t i = 0; i < (size_t)psz; i++) ph[i].val = NO_IDX;

    for (uint32_t a = 0; a < nR; a++) {
        s256_t sa = syn_m[a];
        for (uint32_t j2 = a + 1U; j2 < nR; j2++) {
            s256_t target = x256(sa, syn_m[j2]);
            uint32_t h = (uint32_t)hash256(target) & pmask;
            while (ph[h].val != NO_IDX) {
                if (eq256(ph[h].syn, target)) {
                    uint32_t i1 = ph[h].val >> 16, j1 = ph[h].val & 0xFFFFU;
                    all_cnt[3]++;
                    if (is_anc_m[j2]) { uint32_t p[4] = {i1, j1, a, j2}; s2_lift_general(S2, st, p, 4U); }
                }
                h = (h + 1U) & pmask;
            }
        }
        for (uint32_t i1 = 0; i1 < a; i1++) {
            s256_t s = x256(syn_m[i1], sa);
            uint32_t h = (uint32_t)hash256(s) & pmask;
            while (ph[h].val != NO_IDX) h = (h + 1U) & pmask;
            ph[h] = (htab_slot_t){s, (i1 << 16) | a};
        }
    }
    free(ph);
}

/* ------------------------------------------------------------------------------------ Stage 1 Weights 5..7 (Mirrored Flat Counting-Sorted + min_t3_lo) */

typedef struct {
    uint32_t nR, r_R, W, t_sz;
    uint32_t pass_bits, n_passes, idx_bits, n_idx, idx_mask;
    const s256_t *syn_m;
    uint32_t *sbeta, *sidx;
    uint32_t *anchors_m;
    uint32_t n_anchors;
    const uint8_t *is_anc_m;

    uint32_t *sstart;
    uint16_t *scol;
    uint32_t *bstart;
    uint16_t *pi_arr, *pj_arr;
    uint32_t *pidx_arr;

    s2_ctx_t *S2;
    atomic_uint *next_pass, *done_passes;
    uint8_t *pass_done;
    int progress;
    double t0;
} mir_ctx_t;

typedef struct {
    const mir_ctx_t *M;
    uint64_t table_items;
    uint64_t queries[4];
    s2_stat_t s2;
    int completed;
} mir_worker_t;

void *engine2_pass_worker(void *arg) {
    mir_worker_t *W = (mir_worker_t *)arg;
    const mir_ctx_t *M = W->M;
    uint32_t nR = M->nR, n_idx = M->n_idx, idx_mask = M->idx_mask;
    const s256_t *syn = M->syn_m;
    const uint32_t *sbeta = M->sbeta, *sidx = M->sidx;
    const uint32_t *bstart = M->bstart;
    const uint16_t *pi = M->pi_arr, *pj = M->pj_arr;
    const uint32_t *pidx = M->pidx_arr;

    uint8_t *min_t3_lo = alloc_b(n_idx * sizeof(uint8_t));
    memset(min_t3_lo, 0xFF, n_idx * sizeof(uint8_t));
    uint32_t *cnt = zalloc(n_idx, sizeof(uint32_t));
    uint32_t *off = zalloc(n_idx, sizeof(uint32_t));
    uint32_t touched_cap = 65536U, raw_cap = 65536U;
    uint32_t *touched = alloc_b(touched_cap * sizeof(uint32_t));
    uint32_t *raw_key = alloc_b(raw_cap * sizeof(uint32_t));
    uint64_t *raw_val = alloc_b(raw_cap * sizeof(uint64_t));
    uint64_t *sorted = alloc_b(raw_cap * sizeof(uint64_t));

    for (;;) {
        uint32_t pass = atomic_fetch_add(M->next_pass, 1U);
        if (pass >= M->n_passes) break;

        uint32_t n_raw = 0, n_touched = 0;

        if (M->t_sz == 2U) {
            uint32_t bs = bstart[pass], be = bstart[pass + 1U];
            for (uint32_t idx = bs; idx < be; idx++) {
                uint32_t t1 = pi[idx], t2 = pj[idx], key = pidx[idx];
                if (cnt[key] == 0U) {
                    if (n_touched == touched_cap) { touched_cap *= 2U; touched = realloc(touched, touched_cap * sizeof(uint32_t)); if (!touched) fatal("oom"); }
                    touched[n_touched++] = key;
                }
                cnt[key]++;
                uint8_t lo_v = (uint8_t)(t2 >> 5);
                if (lo_v < min_t3_lo[key]) min_t3_lo[key] = lo_v;
                if (n_raw == raw_cap) {
                    raw_cap *= 2U;
                    raw_key = realloc(raw_key, raw_cap * sizeof(uint32_t));
                    raw_val = realloc(raw_val, raw_cap * sizeof(uint64_t));
                    sorted = realloc(sorted, raw_cap * sizeof(uint64_t));
                    if (!raw_key || !raw_val || !sorted) fatal("oom");
                }
                raw_key[n_raw] = key;
                raw_val[n_raw] = (uint64_t)t1 | ((uint64_t)t2 << 16);
                n_raw++;
            }
            uint32_t pos = 0;
            for (uint32_t i = 0; i < n_touched; i++) { uint32_t k = touched[i]; off[k] = pos; pos += cnt[k]; cnt[k] = 0U; }
            for (uint32_t i = 0; i < n_raw; i++) { uint32_t k = raw_key[i]; sorted[off[k] + cnt[k]++] = raw_val[i]; }
            W->table_items += n_raw;

            for (uint32_t a = 0; a < M->n_anchors; a++) {
                uint32_t anc = M->anchors_m[a];
                uint32_t blk = pass ^ sbeta[anc];
                uint32_t bs2 = bstart[blk], be2 = bstart[blk + 1U];
                uint32_t ka = sidx[anc];
                s256_t sa = syn[anc];
                for (uint32_t idx = bs2; idx < be2 && pj[idx] < (uint16_t)anc; idx++) {
                    W->queries[2]++;
                    uint32_t q0 = pi[idx], q1 = pj[idx];
                    uint32_t key = (ka ^ pidx[idx]) & idx_mask;
                    if (min_t3_lo[key] <= (uint8_t)(q0 >> 5)) {
                        s256_t qsyn = x256(x256(sa, syn[q0]), syn[q1]);
                        uint32_t s = off[key], e = s + cnt[key];
                        for (uint32_t u = s; u < e; u++) {
                            uint64_t td = sorted[u];
                            uint32_t t2 = (uint32_t)((td >> 16) & 0xFFFFU);
                            if (t2 >= q0) break;
                            uint32_t t1 = (uint32_t)(td & 0xFFFFU);
                            if (eq256(x256(syn[t1], syn[t2]), qsyn)) {
                                uint32_t mp[5] = {t1, t2, q0, q1, anc};
                                s2_lift_general(M->S2, &W->s2, mp, 5U);
                            }
                        }
                    }
                }
            }
        } else {
            for (uint32_t t3 = 0; t3 < nR; t3++) {
                uint32_t blk = pass ^ sbeta[t3];
                uint32_t bs = bstart[blk], be = bstart[blk + 1U];
                uint32_t k3 = sidx[t3];
                uint8_t lo_v = (uint8_t)(t3 >> 5);
                for (uint32_t idx = bs; idx < be && pj[idx] < (uint16_t)t3; idx++) {
                    uint32_t key = (k3 ^ pidx[idx]) & idx_mask;
                    if (cnt[key] == 0U) {
                        if (n_touched == touched_cap) { touched_cap *= 2U; touched = realloc(touched, touched_cap * sizeof(uint32_t)); if (!touched) fatal("oom"); }
                        touched[n_touched++] = key;
                        min_t3_lo[key] = lo_v;
                    }
                    cnt[key]++;
                    if (n_raw == raw_cap) {
                        raw_cap *= 2U;
                        raw_key = realloc(raw_key, raw_cap * sizeof(uint32_t));
                        raw_val = realloc(raw_val, raw_cap * sizeof(uint64_t));
                        sorted = realloc(sorted, raw_cap * sizeof(uint64_t));
                        if (!raw_key || !raw_val || !sorted) fatal("oom");
                    }
                    raw_key[n_raw] = key;
                    raw_val[n_raw] = (uint64_t)pi[idx] | ((uint64_t)pj[idx] << 16) | ((uint64_t)t3 << 32);
                    n_raw++;
                }
            }
            uint32_t pos = 0;
            for (uint32_t i = 0; i < n_touched; i++) { uint32_t k = touched[i]; off[k] = pos; pos += cnt[k]; cnt[k] = 0U; }
            for (uint32_t i = 0; i < n_raw; i++) { uint32_t k = raw_key[i]; sorted[off[k] + cnt[k]++] = raw_val[i]; }
            W->table_items += n_raw;

            /* Weight 5 (|Q| = 1) */
            for (uint32_t a = 0; a < M->n_anchors; a++) {
                uint32_t anc = M->anchors_m[a];
                uint32_t need_b = pass ^ sbeta[anc];
                uint32_t ss = M->sstart[need_b], se = M->sstart[need_b + 1U];
                if (ss == se) continue;
                uint32_t ka = sidx[anc];
                s256_t sa = syn[anc];
                for (uint32_t u = ss; u < se; u++) {
                    uint32_t q0 = M->scol[u];
                    if (q0 >= anc) continue;
                    W->queries[1]++;
                    uint32_t key = (ka ^ sidx[q0]) & idx_mask;
                    if (min_t3_lo[key] <= (uint8_t)(q0 >> 5)) {
                        s256_t qsyn = x256(sa, syn[q0]);
                        uint32_t s = off[key], e = s + cnt[key];
                        for (uint32_t v = s; v < e; v++) {
                            uint64_t td = sorted[v];
                            uint32_t t3 = (uint32_t)(td >> 32);
                            if (t3 >= q0) break;
                            uint32_t t1 = (uint32_t)(td & 0xFFFFU), t2 = (uint32_t)((td >> 16) & 0xFFFFU);
                            if (eq256(x256(x256(syn[t1], syn[t2]), syn[t3]), qsyn)) {
                                uint32_t mp[5] = {t1, t2, t3, q0, anc};
                                s2_lift_general(M->S2, &W->s2, mp, 5U);
                            }
                        }
                    }
                }
            }

            /* Weight 6 (|Q| = 2) */
            for (uint32_t a = 0; a < M->n_anchors; a++) {
                uint32_t anc = M->anchors_m[a];
                uint32_t blk = pass ^ sbeta[anc];
                uint32_t bs = bstart[blk], be = bstart[blk + 1U];
                uint32_t ka = sidx[anc];
                s256_t sa = syn[anc];
                for (uint32_t idx = bs; idx < be && pj[idx] < (uint16_t)anc; idx++) {
                    W->queries[2]++;
                    uint32_t q0 = pi[idx];
                    uint32_t key = (ka ^ pidx[idx]) & idx_mask;
                    if (min_t3_lo[key] <= (uint8_t)(q0 >> 5)) {
                        uint32_t q1 = pj[idx];
                        s256_t qsyn = x256(x256(sa, syn[q0]), syn[q1]);
                        uint32_t s = off[key], e = s + cnt[key];
                        for (uint32_t v = s; v < e; v++) {
                            uint64_t td = sorted[v];
                            uint32_t t3 = (uint32_t)(td >> 32);
                            if (t3 >= q0) break;
                            uint32_t t1 = (uint32_t)(td & 0xFFFFU), t2 = (uint32_t)((td >> 16) & 0xFFFFU);
                            if (eq256(x256(x256(syn[t1], syn[t2]), syn[t3]), qsyn)) {
                                uint32_t mp[6] = {t1, t2, t3, q0, q1, anc};
                                s2_lift_general(M->S2, &W->s2, mp, 6U);
                            }
                        }
                    }
                }
            }

            /* Weight 7 (|Q| = 3) */
            if (M->W >= 7U) {
                for (uint32_t a = 0; a < M->n_anchors; a++) {
                    uint32_t anc = M->anchors_m[a];
                    uint32_t ba = pass ^ sbeta[anc], ka = sidx[anc];
                    uint64_t sa_q0 = syn[anc].q[0];
                    for (uint32_t q2 = 0; q2 < anc; q2++) {
                        uint32_t blk = ba ^ sbeta[q2];
                        uint32_t bs = bstart[blk], be = bstart[blk + 1U];
                        uint32_t k2a = ka ^ sidx[q2];
                        uint64_t s2a_q0 = sa_q0 ^ syn[q2].q[0];
                        if (q2 + 3U < anc) {
                            uint32_t nb = bstart[ba ^ sbeta[q2 + 3U]];
                            __builtin_prefetch(pi + nb);
                            __builtin_prefetch(pj + nb);
                            __builtin_prefetch(pidx + nb);
                        }
                        for (uint32_t idx = bs; idx < be && pj[idx] < (uint16_t)q2; idx++) {
                            W->queries[3]++;
                            uint32_t key = (k2a ^ pidx[idx]) & idx_mask;
                            uint32_t q0 = pi[idx];
                            if (min_t3_lo[key] <= (uint8_t)(q0 >> 5)) {
                                uint32_t q1 = pj[idx];
                                uint64_t qsyn_q0 = s2a_q0 ^ syn[q0].q[0] ^ syn[q1].q[0];
                                uint32_t s = off[key], e = s + cnt[key];
                                for (uint32_t u = s; u < e; u++) {
                                    uint64_t td = sorted[u];
                                    uint32_t t3 = (uint32_t)(td >> 32);
                                    if (t3 >= q0) break;
                                    uint32_t t1 = (uint32_t)(td & 0xFFFFU), t2 = (uint32_t)((td >> 16) & 0xFFFFU);
                                    if ((syn[t1].q[0] ^ syn[t2].q[0] ^ syn[t3].q[0]) == qsyn_q0) {
                                        s256_t full_q = x256(x256(syn[q0], syn[q1]), x256(syn[q2], syn[anc]));
                                        s256_t full_t = x256(x256(syn[t1], syn[t2]), syn[t3]);
                                        if (eq256(full_q, full_t)) {
                                            uint32_t mp[7] = {t1, t2, t3, q0, q1, q2, anc};
                                            s2_lift_w7_count4(M->S2, &W->s2, mp);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        for (uint32_t i = 0; i < n_touched; i++) {
            uint32_t k = touched[i];
            min_t3_lo[k] = 0xFFU;
            cnt[k] = 0U;
        }
        M->pass_done[pass] = 1U;
        uint32_t d = atomic_fetch_add(M->done_passes, 1U) + 1U;
        uint32_t step = M->n_passes >= 20U ? M->n_passes / 20U : 1U;
        if (M->progress && (d % step == 0U || d == M->n_passes))
            fprintf(stderr, "[engine2] progress: %u / %u passes (%.1f s)\n", d, M->n_passes, wall_sec() - M->t0);
    }

    free(sorted); free(raw_val); free(raw_key); free(touched); free(off); free(cnt); free(min_t3_lo);
    W->completed = 1;
    return NULL;
}

/* ------------------------------------------------------------------------------------ Deterministic Invertible GF(2) Scrambler (up to 256 bits) */

static inline uint64_t splitmix64_next(uint64_t *state) {
    uint64_t z = (*state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void build_invertible_scramble256(uint32_t r_R, s256_t *mat) {
    uint64_t rng = 0x5A17C0DE2026ULL;
    for (uint32_t attempt = 0; attempt < 1000U; attempt++) {
        s256_t piv[256];
        uint8_t has[256] = {0};
        uint32_t rk = 0;
        for (uint32_t r = 0; r < r_R; r++) {
            s256_t v = z256();
            for (uint32_t w = 0; w < 4U; w++) {
                uint32_t lo = w * 64U;
                if (lo >= r_R) break;
                uint64_t word = splitmix64_next(&rng);
                uint32_t rem = r_R - lo;
                uint64_t mask = (rem >= 64U) ? ~0ULL : ((1ULL << rem) - 1ULL);
                v.q[w] = word & mask;
            }
            mat[r] = v;
            s256_t u = v;
            for (int b = (int)r_R - 1; b >= 0; b--) {
                if ((u.q[(uint32_t)b >> 6] >> ((uint32_t)b & 63U)) & 1ULL) {
                    if (has[b]) u = x256(u, piv[b]);
                    else { piv[b] = u; has[b] = 1; rk++; break; }
                }
            }
        }
        if (rk == r_R) return;
    }
    fatal("failed to generate invertible GF(2) check scrambler");
}

static inline s256_t apply_scramble256(const s256_t *mat, uint32_t r_R, s256_t x) {
    s256_t y = z256();
    for (uint32_t r = 0; r < r_R; r++) {
        uint64_t p = (mat[r].q[0] & x.q[0]) ^ (mat[r].q[1] & x.q[1]) ^
                     (mat[r].q[2] & x.q[2]) ^ (mat[r].q[3] & x.q[3]);
        if (__builtin_parityll(p)) y.q[r >> 6] |= 1ULL << (r & 63U);
    }
    return y;
}

/* ------------------------------------------------------------------------------------ Main */

static void print_u32_arr(FILE *fp, const uint32_t *a, uint32_t n) {
    fputc('[', fp);
    for (uint32_t i = 0; i < n; i++) { if (i) fputs(", ", fp); fprintf(fp, "%u", a[i]); }
    fputc(']', fp);
}

static void print_u64_arr(FILE *fp, const uint64_t *a, uint32_t n) {
    fputc('[', fp);
    for (uint32_t i = 0; i < n; i++) { if (i) fputs(", ", fp); fprintf(fp, "%" PRIu64, a[i]); }
    fputc(']', fp);
}

static void invert_gf2_block6(const uint8_t *M, uint8_t *inv, uint32_t bs) {
    uint8_t A[6], I[6];
    for (uint32_t i = 0; i < bs; i++) { A[i] = M[i]; I[i] = (uint8_t)(1U << i); }
    for (uint32_t col = 0; col < bs; col++) {
        int32_t piv = -1;
        for (uint32_t r = col; r < bs; r++) if ((A[r] >> col) & 1U) { piv = (int32_t)r; break; }
        if (piv < 0) fatal("singular reverse block pivot matrix");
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

static void rref_cols_m4ri_rev(uint64_t *mat, uint32_t nrows, uint32_t nw,
                               const uint32_t *cols, uint32_t ncols, uint32_t r_chk) {
    uint8_t *cb = alloc_b(nrows);
    uint8_t *orig_cb = alloc_b(nrows);
    uint64_t *R_rows = alloc_b((size_t)6U * nw * sizeof(uint64_t));
    uint64_t *T = alloc_b((size_t)64U * nw * sizeof(uint64_t));
    uint32_t step = ncols;
    while (step > 0U) {
        uint32_t bs = (step < 6U) ? step : 6U;
        uint32_t c_blk[6];
        for (uint32_t j = 0; j < bs; j++) c_blk[j] = cols[step - 1U - j];
        for (uint32_t r = 0; r < nrows; r++) {
            uint8_t v = 0;
            const uint64_t *row = mat + (size_t)r * nw;
            for (uint32_t j = 0; j < bs; j++) {
                if (tbit(row, c_blk[j])) v |= (uint8_t)(1U << j);
            }
            cb[r] = v;
            orig_cb[r] = v;
        }
        for (uint32_t j = 0; j < bs; j++) {
            uint32_t target = r_chk + step - 1U - j;
            int32_t found = -1;
            for (int32_t r = (int32_t)target; r >= 0; r--) {
                if ((cb[r] >> j) & 1U) { found = r; break; }
            }
            if (found < 0) fatal("puncture %u dependent in W", step - 1U - j);
            if ((uint32_t)found != target) {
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
        uint8_t M[6], inv[6];
        for (uint32_t j = 0; j < bs; j++) M[j] = orig_cb[r_chk + step - 1U - j];
        invert_gf2_block6(M, inv, bs);
        for (uint32_t j = 0; j < bs; j++) {
            uint64_t *dst = R_rows + (size_t)j * nw;
            memset(dst, 0, (size_t)nw * sizeof(uint64_t));
            for (uint32_t a = 0; a < bs; a++) {
                if ((inv[j] >> a) & 1U) vxor(dst, mat + (size_t)(r_chk + step - 1U - a) * nw, nw);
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
        uint32_t lo_t = r_chk + step - bs, hi_t = r_chk + step;
        for (uint32_t r = 0; r < nrows; r++) {
            if (r >= lo_t && r < hi_t) continue;
            uint8_t m = orig_cb[r];
            if (m) vxor(mat + (size_t)r * nw, T + (size_t)m * nw, nw);
        }
        for (uint32_t j = 0; j < bs; j++) {
            memcpy(mat + (size_t)(r_chk + step - 1U - j) * nw, R_rows + (size_t)j * nw, (size_t)nw * sizeof(uint64_t));
        }
        step -= bs;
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
        else fatal("unknown argument '%s'", argv[i]);
    }
    if (!design_path) fatal("missing --design");
    if (max_weight < 4 || max_weight > W_LIM) fatal("--max-weight must be in 4..7");
    if (nt < 1 || nt > MAX_THR) fatal("--threads must be in 1..%d", MAX_THR);
    if (tamper_w4 && tamper_w7) fatal("cannot combine --tamper-w4 and --tamper-w7");

    int t_sid = 0, t_swt = 0;
    if (strcmp(tamper_slack_str, "none") == 0) { t_sid = 0; t_swt = 0; }
    else if (strcmp(tamper_slack_str, "P") == 0) { t_sid = 1; t_swt = 1; }
    else if (strcmp(tamper_slack_str, "PP") == 0) { t_sid = 2; t_swt = 2; }
    else if (strcmp(tamper_slack_str, "K") == 0) { t_sid = 3; t_swt = 2; }
    else if (strcmp(tamper_slack_str, "PPP") == 0) { t_sid = 4; t_swt = 3; }
    else if (strcmp(tamper_slack_str, "PK") == 0) { t_sid = 5; t_swt = 3; }
    else fatal("unknown --tamper-slack '%s'", tamper_slack_str);
    if (tamper_w7 && t_sid != 0) fatal("--tamper-w7 requires --tamper-slack none");

    double t0 = wall_sec();
    spec_t S = load_spec(design_path);
    uint32_t N = 1U << (uint32_t)S.L;
    uint32_t n_parent = 2U * N;
    uint32_t k = S.n_P;
    if (S.n_Q != 0U || S.s != 0) fatal("two-stage mode requires s = 0");
    uint32_t n_kept = n_parent - k;

    /* 1. Build parent W in DESCENDING monomial order */
    uint32_t *mons_A = alloc_b(N * sizeof(uint32_t));
    uint32_t *mons_B = alloc_b(N * sizeof(uint32_t));
    uint32_t dim_A = 0, dim_B = 0;
    for (uint32_t m = N; m > 0U; m--) {
        uint32_t mm = m - 1U;
        uint32_t pc = (uint32_t)__builtin_popcount(mm);
        if (pc <= (uint32_t)S.r) mons_A[dim_A++] = mm;
        if (pc <= 2U) mons_B[dim_B++] = mm;
    }
    uint32_t N_rows = dim_A + dim_B;
    uint32_t nw_par = (n_parent + 63U) / 64U;
    uint64_t *Wmat = zalloc((size_t)N_rows * nw_par, sizeof(uint64_t));
    for (uint32_t i = 0; i < dim_B; i++) {
        uint64_t *row = Wmat + (size_t)i * nw_par;
        for (uint32_t x = 0; x < N; x++) if ((x & mons_B[i]) == mons_B[i]) sbit(row, N + x);
    }
    for (uint32_t i = 0; i < dim_A; i++) {
        uint64_t *row = Wmat + (size_t)(dim_B + i) * nw_par;
        for (uint32_t x = 0; x < N; x++) if ((x & mons_A[i]) == mons_A[i]) { sbit(row, x); sbit(row, N + x); }
    }

    /* Reverse-order 6-bit block RREF: eliminate punctured coordinates from last to first, pivots from bottom */
    uint32_t *punc_coords = alloc_b(k * sizeof(uint32_t));
    uint8_t *is_punc = zalloc(n_parent, 1);
    for (uint32_t i = 0; i < k; i++) {
        punc_coords[i] = (uint32_t)S.h[i] * N + S.P[i];
        is_punc[punc_coords[i]] = 1;
    }
    uint32_t r_chk = N_rows - k;
    if (r_chk == 0U || r_chk > 512U) fatal("r_chk=%u out of [1, 512]", r_chk);
    rref_cols_m4ri_rev(Wmat, N_rows, nw_par, punc_coords, k, r_chk);

    /* Rows [0..r_chk-1] are G_0; rows [r_chk..N_rows-1] are G_1 */
    int g1_g0_ok = 1;
    for (uint32_t r = 0; r < r_chk; r++)
        for (uint32_t i = 0; i < k; i++) if (tbit(Wmat + (size_t)r * nw_par, punc_coords[i]) != 0) g1_g0_ok = 0;
    for (uint32_t r = 0; r < k; r++)
        for (uint32_t i = 0; i < k; i++) if (tbit(Wmat + (size_t)(r_chk + r) * nw_par, punc_coords[i]) != (r == i ? 1 : 0)) g1_g0_ok = 0;
    if (!g1_g0_ok) fatal("G1/G0 puncture property failed");

    uint32_t *kept_of_par = alloc_b(n_parent * sizeof(uint32_t));
    uint32_t *par_of_kept = alloc_b(n_kept * sizeof(uint32_t));
    uint32_t kc = 0;
    for (uint32_t c = 0; c < n_parent; c++) {
        if (!is_punc[c]) { kept_of_par[c] = kc; par_of_kept[kc] = c; kc++; }
        else kept_of_par[c] = NO_IDX;
    }
    uint32_t nw_kept = (n_kept + 63U) / 64U;
    /* Pack [G_1; G_0] onto kept columns */
    uint64_t *Gall_kept = zalloc((size_t)N_rows * nw_kept, sizeof(uint64_t));
    for (uint32_t i = 0; i < k; i++) {
        for (uint32_t j = 0; j < n_kept; j++)
            if (tbit(Wmat + (size_t)(r_chk + i) * nw_par, par_of_kept[j])) sbit(Gall_kept + (size_t)i * nw_kept, j);
    }
    for (uint32_t i = 0; i < r_chk; i++) {
        for (uint32_t j = 0; j < n_kept; j++)
            if (tbit(Wmat + (size_t)i * nw_par, par_of_kept[j])) sbit(Gall_kept + (size_t)(k + i) * nw_kept, j);
    }
    const uint64_t *G1_kept = Gall_kept;
    const uint64_t *G0_kept = Gall_kept + (size_t)k * nw_kept;
    free(Wmat);

    /* 2. Build A_0 via upper-triangular POINT-EVALUATION BASIS + top-down triangular solve (NO row elimination on A!) */
    uint32_t nw_A = (dim_A + 63U) / 64U;
    uint64_t *pbasis = zalloc((size_t)dim_A * nw_A, sizeof(uint64_t));
    uint8_t *has_piv = zalloc(dim_A, 1);
    uint64_t *ev = alloc_b(nw_A * sizeof(uint64_t));
    uint32_t rank_A_on_P = 0;
    for (uint32_t i = 0; i < k; i++) {
        uint32_t x = S.P[i];
        memset(ev, 0, nw_A * sizeof(uint64_t));
        for (uint32_t m = 0; m < dim_A; m++) if ((x & mons_A[m]) == mons_A[m]) sbit(ev, m);
        for (uint32_t w = 0; w < nw_A; w++) {
            uint64_t v = ev[w];
            while (v) {
                uint32_t bit = (w << 6) | (uint32_t)__builtin_ctzll(v);
                if (has_piv[bit]) {
                    const uint64_t *pb = pbasis + (size_t)bit * nw_A;
                    for (uint32_t u = w; u < nw_A; u++) ev[u] ^= pb[u];
                    v = ev[w];
                } else {
                    memcpy(pbasis + (size_t)bit * nw_A, ev, nw_A * sizeof(uint64_t));
                    has_piv[bit] = 1;
                    rank_A_on_P++;
                    goto next_pt;
                }
            }
        }
        next_pt:;
    }
    free(ev);
    if (rank_A_on_P != k) fatal("H1 failed: rank_A_on_P=%u != k=%u", rank_A_on_P, k);
    uint32_t delta = dim_A - k;
    if (delta == 0U) fatal("delta == 0 unsupported");

    /* Extract free monomials and solve upper-triangular pbasis * c = 0 top-down for each free monomial */
    uint32_t *free_m = alloc_b(delta * sizeof(uint32_t));
    uint32_t nfm = 0;
    for (uint32_t m = 0; m < dim_A; m++) if (!has_piv[m]) free_m[nfm++] = m;
    if (nfm != delta) fatal("free monomial count mismatch");

    uint32_t nw_N = (N + 63U) / 64U;
    uint64_t *A0_rows = zalloc((size_t)delta * nw_N, sizeof(uint64_t));
    uint64_t *mon_evals = zalloc((size_t)dim_A * nw_N, sizeof(uint64_t));
    for (uint32_t m = 0; m < dim_A; m++) {
        uint64_t *mr = mon_evals + (size_t)m * nw_N;
        uint32_t mm = mons_A[m];
        for (uint32_t x = 0; x < N; x++) if ((x & mm) == mm) sbit(mr, x);
    }
    uint64_t *cvec = alloc_b(nw_A * sizeof(uint64_t));
    for (uint32_t r = 0; r < delta; r++) {
        uint32_t fm = free_m[r];
        memset(cvec, 0, nw_A * sizeof(uint64_t));
        sbit(cvec, fm);
        for (uint32_t b = dim_A; b > 0U; b--) {
            uint32_t bi = b - 1U;
            if (!has_piv[bi]) continue;
            const uint64_t *pb = pbasis + (size_t)bi * nw_A;
            uint32_t w0 = bi >> 6;
            uint64_t acc = 0ULL;
            for (uint32_t w = w0; w < nw_A; w++) acc ^= pb[w] & cvec[w];
            if (__builtin_parityll(acc)) sbit(cvec, bi);
        }
        uint64_t *dst = A0_rows + (size_t)r * nw_N;
        for (uint32_t m = 0; m < dim_A; m++) {
            if (tbit(cvec, m)) vxor(dst, mon_evals + (size_t)m * nw_N, nw_N);
        }
    }
    free(cvec); free(mon_evals); free(free_m); free(has_piv); free(pbasis);

    /* Verify every A_0 row vanishes on P and its fold (h|h) lies in rowspace(G_0) via rbasis_t */
    uint8_t *in_P = zalloc(N, 1);
    int32_t *h_of_pt = alloc_b(N * sizeof(int32_t));
    for (uint32_t x = 0; x < N; x++) h_of_pt[x] = -1;
    for (uint32_t i = 0; i < k; i++) { in_P[S.P[i]] = 1; h_of_pt[S.P[i]] = (int32_t)S.h[i]; }
    uint32_t n_base = N - k;

    rbasis_t G0_rb = rbasis_init(n_kept, r_chk + 1U);
    for (uint32_t r = 0; r < r_chk; r++) rbasis_insert(&G0_rb, G0_kept + (size_t)r * nw_kept);
    if (G0_rb.rank != r_chk) fatal("G0 rank error");

    rbasis_t A0_rb = rbasis_init(N, delta + 1U);
    uint64_t *fvec = alloc_b(nw_kept * sizeof(uint64_t));
    int fold_ok = 1;
    for (uint32_t r = 0; r < delta; r++) {
        const uint64_t *hrow = A0_rows + (size_t)r * nw_N;
        for (uint32_t i = 0; i < k; i++) if (tbit(hrow, S.P[i])) fatal("A_0 row does not vanish on P");
        rbasis_insert(&A0_rb, hrow);
        memset(fvec, 0, nw_kept * sizeof(uint64_t));
        for (uint32_t x = 0; x < N; x++) {
            if (!tbit(hrow, x)) continue;
            if (kept_of_par[x] != NO_IDX) sbit(fvec, kept_of_par[x]);
            if (kept_of_par[N + x] != NO_IDX) sbit(fvec, kept_of_par[N + x]);
        }
        if (!rbasis_member(&G0_rb, fvec)) fold_ok = 0;
    }
    free(fvec);
    if (!fold_ok || A0_rb.rank != delta) fatal("folded checks or A_0 rank failed");

    /* 2b. Localization polynomial f: DIRECT monomial sum evaluation (no Mobius transform!) */
    uint8_t *f_val = zalloc(N, 1);
    uint8_t *in_R = zalloc(N, 1);
    uint32_t n_loc_base = 0;
    int loc_verified = 0;
    uint32_t loc_fb_checked = 0;
    if (S.loc_declared) {
        for (uint32_t x = 0; x < N; x++) {
            uint8_t v = 0;
            for (uint32_t i = 0; i < S.n_loc_mons; i++) {
                uint32_t m = S.loc_mons[i];
                if ((x & m) == m) v ^= 1U;
            }
            f_val[x] = v;
        }
        for (uint32_t i = 0; i < k; i++) {
            if (f_val[S.P[i]] != 0) fatal("f does not vanish on P");
        }
        uint64_t *prod = alloc_b(nw_N * sizeof(uint64_t));
        for (uint32_t i = 0; i < dim_B; i++) {
            memset(prod, 0, nw_N * sizeof(uint64_t));
            uint32_t m = mons_B[i];
            for (uint32_t x = 0; x < N; x++) if (f_val[x] && ((x & m) == m)) sbit(prod, x);
            if (!rbasis_member(&A0_rb, prod)) fatal("f * RM(2,L) not in rowspace(A_0)");
            loc_fb_checked++;
        }
        free(prod);
        for (uint32_t x = 0; x < N; x++) {
            if (!in_P[x] && f_val[x] == 0) { in_R[x] = 1; n_loc_base++; }
        }
        if (n_loc_base == 0U) fatal("empty localized R");
        loc_verified = 1;
    } else {
        for (uint32_t x = 0; x < N; x++) if (!in_P[x]) { in_R[x] = 1; n_loc_base++; }
    }

    /* 3. Slack-column injectivity via rbasis_t */
    uint32_t nw_b = (dim_B + 63U) / 64U, nw_s = (r_chk + 63U) / 64U, nw_j = (dim_B + r_chk + 63U) / 64U;
    uint64_t *mat_beta = zalloc((size_t)N * nw_b, sizeof(uint64_t));
    uint64_t *mat_slk = zalloc((size_t)N * nw_s, sizeof(uint64_t));
    uint64_t *mat_joint = zalloc((size_t)N * nw_j, sizeof(uint64_t));
    for (uint32_t x = 0; x < N; x++) {
        for (uint32_t i = 0; i < dim_B; i++) {
            if ((x & mons_B[i]) == mons_B[i]) {
                sbit(mat_beta + (size_t)x * nw_b, i);
                sbit(mat_joint + (size_t)x * nw_j, i);
            }
        }
        uint32_t c0 = kept_of_par[x], c1 = kept_of_par[N + x];
        for (uint32_t r = 0; r < r_chk; r++) {
            const uint64_t *row = G0_kept + (size_t)r * nw_kept;
            int bit = in_P[x] ? tbit(row, (c0 != NO_IDX) ? c0 : c1) : (tbit(row, c0) ^ tbit(row, c1));
            if (bit) {
                sbit(mat_slk + (size_t)x * nw_s, r);
                sbit(mat_joint + (size_t)x * nw_j, dim_B + r);
            }
        }
    }
    uint32_t rk_beta = rank_via_rbasis(mat_beta, N, dim_B);
    uint32_t rk_slk = rank_via_rbasis(mat_slk, N, r_chk);
    uint32_t rk_joint = rank_via_rbasis(mat_joint, N, dim_B + r_chk);
    free(mat_beta); free(mat_slk); free(mat_joint);
    int slack_inj = (rk_beta == dim_B && rk_slk == dim_B && rk_joint == dim_B) ? 1 : 0;
    if (!slack_inj) fatal("slack-column injectivity failed");

    /* 4. Symmetry group G verification & union-find orbits */
    int aut_verified = 0;
    uint32_t aut_order = 1, max_kept_orb = 1, n_kept_orbs = n_kept;
    uint32_t max_R_orb = 1, n_R_orbs = n_loc_base;
    uint32_t *R_pts_fwd = alloc_b(n_loc_base * sizeof(uint32_t));
    uint32_t *R_pts_m = alloc_b(n_loc_base * sizeof(uint32_t));
    uint8_t *is_anc_m = zalloc(n_loc_base, 1);
    uint32_t *anchors_m = alloc_b(n_loc_base * sizeof(uint32_t));
    uint32_t n_anchors = 0;

    uint32_t *P_perm_rev = alloc_b(k * sizeof(uint32_t));
    uint8_t *is_P_anc_rev = zalloc(k, 1);
    uint32_t n_P_anchors = k;
    for (uint32_t i = 0; i < k; i++) { P_perm_rev[i] = i; is_P_anc_rev[i] = 1; }

    if (S.aut_declared) {
        uint32_t mask_lo = (1U << (uint32_t)S.aut_field_bits) - 1U;
        uint32_t *gens[2];
        gens[0] = alloc_b(N * sizeof(uint32_t));
        gens[1] = alloc_b(N * sizeof(uint32_t));
        int ng = 0;
        if (S.aut_mul_g != 1U) {
            for (uint32_t x = 0; x < N; x++) gens[ng][x] = (x & ~mask_lo) | fmul(x & mask_lo, S.aut_mul_g, S.aut_field_bits, S.gf_poly);
            ng++;
        }
        if (S.aut_frobenius > 0) {
            for (uint32_t x = 0; x < N; x++) gens[ng][x] = (x & ~mask_lo) | ffrob(x & mask_lo, S.aut_frobenius, S.aut_field_bits, S.gf_poly);
            ng++;
        }
        int32_t *pidx_of = alloc_b(N * sizeof(int32_t));
        for (uint32_t x = 0; x < N; x++) pidx_of[x] = -1;
        for (uint32_t i = 0; i < k; i++) pidx_of[S.P[i]] = (int32_t)i;

        uint64_t *tmp_k = alloc_b(nw_kept * sizeof(uint64_t));
        uint64_t *tmp_N = alloc_b(nw_N * sizeof(uint64_t));
        for (int gi = 0; gi < ng; gi++) {
            for (uint32_t x = 0; x < N; x++) {
                uint32_t y = gens[gi][x];
                if (in_P[x] != in_P[y] || h_of_pt[x] != h_of_pt[y] || f_val[x] != f_val[y])
                    fatal("generator %d failed (P, h, f) invariance", gi);
            }
            for (uint32_t r = 0; r < r_chk; r++) {
                memset(tmp_k, 0, nw_kept * sizeof(uint64_t));
                const uint64_t *row = G0_kept + (size_t)r * nw_kept;
                for (uint32_t j = 0; j < n_kept; j++) {
                    if (!tbit(row, j)) continue;
                    uint32_t pc = par_of_kept[j], c = pc / N, x = pc % N;
                    sbit(tmp_k, kept_of_par[c * N + gens[gi][x]]);
                }
                if (!rbasis_member(&G0_rb, tmp_k)) fatal("generator %d failed G_0 invariance", gi);
            }
            for (uint32_t r = 0; r < k; r++) {
                memset(tmp_k, 0, nw_kept * sizeof(uint64_t));
                const uint64_t *row = G1_kept + (size_t)r * nw_kept;
                for (uint32_t j = 0; j < n_kept; j++) {
                    if (!tbit(row, j)) continue;
                    uint32_t pc = par_of_kept[j], c = pc / N, x = pc % N;
                    sbit(tmp_k, kept_of_par[c * N + gens[gi][x]]);
                }
                int32_t tr = pidx_of[gens[gi][S.P[r]]];
                if (tr < 0) fatal("generator %d mapped P outside P", gi);
                vxor(tmp_k, G1_kept + (size_t)tr * nw_kept, nw_kept);
                if (!rbasis_member(&G0_rb, tmp_k)) fatal("generator %d failed G_1 equivariance mod G_0", gi);
            }
            for (uint32_t r = 0; r < delta; r++) {
                memset(tmp_N, 0, nw_N * sizeof(uint64_t));
                const uint64_t *row = A0_rows + (size_t)r * nw_N;
                for (uint32_t x = 0; x < N; x++) if (tbit(row, x)) sbit(tmp_N, gens[gi][x]);
                if (!rbasis_member(&A0_rb, tmp_N)) fatal("generator %d failed A_0 invariance", gi);
            }
        }
        free(tmp_k); free(tmp_N);
        aut_verified = 1;

        /* Group order via plain list closure on basis points */
        uint32_t gcap = 256U;
        uint32_t *g_elems = alloc_b((size_t)gcap * N * sizeof(uint32_t));
        for (uint32_t x = 0; x < N; x++) g_elems[x] = x;
        aut_order = 1U;
        for (uint32_t head = 0; head < aut_order; head++) {
            for (int gi = 0; gi < ng; gi++) {
                uint32_t sig[16];
                for (int b = 0; b < S.L; b++) sig[b] = gens[gi][g_elems[(size_t)head * N + (1U << (uint32_t)b)]];
                int dup = 0;
                for (uint32_t ki = 0; ki < aut_order; ki++) {
                    int eq = 1;
                    for (int b = 0; b < S.L; b++) if (g_elems[(size_t)ki * N + (1U << (uint32_t)b)] != sig[b]) { eq = 0; break; }
                    if (eq) { dup = 1; break; }
                }
                if (!dup) {
                    if (aut_order == gcap) { gcap *= 2U; g_elems = realloc(g_elems, (size_t)gcap * N * sizeof(uint32_t)); if (!g_elems) fatal("oom"); }
                    for (uint32_t x = 0; x < N; x++) g_elems[(size_t)aut_order * N + x] = gens[gi][g_elems[(size_t)head * N + x]];
                    aut_order++;
                }
            }
        }
        free(g_elems);

        /* Union-find orbits on kept columns */
        uint32_t *uf_k = alloc_b(n_kept * sizeof(uint32_t));
        for (uint32_t j = 0; j < n_kept; j++) uf_k[j] = j;
        for (int gi = 0; gi < ng; gi++) {
            for (uint32_t j = 0; j < n_kept; j++) {
                uint32_t pc = par_of_kept[j], c = pc / N, x = pc % N;
                uf_union(uf_k, j, kept_of_par[c * N + gens[gi][x]]);
            }
        }
        uint32_t *kcnt = zalloc(n_kept, sizeof(uint32_t));
        n_kept_orbs = 0; max_kept_orb = 0;
        for (uint32_t j = 0; j < n_kept; j++) kcnt[uf_find(uf_k, j)]++;
        for (uint32_t j = 0; j < n_kept; j++) if (kcnt[j]) { n_kept_orbs++; if (kcnt[j] > max_kept_orb) max_kept_orb = kcnt[j]; }
        free(kcnt); free(uf_k);

        /* Union-find orbits on F_2^L */
        uint32_t *uf_pt = alloc_b(N * sizeof(uint32_t));
        for (uint32_t x = 0; x < N; x++) uf_pt[x] = x;
        for (int gi = 0; gi < ng; gi++) for (uint32_t x = 0; x < N; x++) uf_union(uf_pt, x, gens[gi][x]);
        free(gens[0]); free(gens[1]);

        /* Collect R orbits */
        typedef struct { uint32_t *pts; uint32_t len, min_pt; } uorb_t;
        uint32_t *rcnt = zalloc(N, sizeof(uint32_t));
        for (uint32_t x = 0; x < N; x++) if (in_R[x]) rcnt[uf_find(uf_pt, x)]++;
        uorb_t *rorbs = alloc_b(n_loc_base * sizeof(uorb_t));
        int32_t *rmap = alloc_b(N * sizeof(int32_t));
        for (uint32_t x = 0; x < N; x++) rmap[x] = -1;
        n_R_orbs = 0; max_R_orb = 0;
        for (uint32_t x = 0; x < N; x++) {
            if (rcnt[x]) {
                rmap[x] = (int32_t)n_R_orbs;
                rorbs[n_R_orbs] = (uorb_t){alloc_b(rcnt[x] * sizeof(uint32_t)), 0U, x};
                if (rcnt[x] > max_R_orb) max_R_orb = rcnt[x];
                n_R_orbs++;
            }
        }
        for (uint32_t x = 0; x < N; x++) {
            if (in_R[x]) {
                int32_t oi = rmap[uf_find(uf_pt, x)];
                rorbs[oi].pts[rorbs[oi].len++] = x;
            }
        }
        free(rmap); free(rcnt);
        for (uint32_t a = 0; a < n_R_orbs; a++) {
            for (uint32_t b = a + 1U; b < n_R_orbs; b++) {
                if (rorbs[b].len > rorbs[a].len || (rorbs[b].len == rorbs[a].len && rorbs[b].min_pt < rorbs[a].min_pt)) {
                    uorb_t sw = rorbs[a]; rorbs[a] = rorbs[b]; rorbs[b] = sw;
                }
            }
        }
        /* Build forward canonical order, then MIRROR it! */
        uint8_t *is_anc_fwd = zalloc(n_loc_base, 1);
        uint32_t pos = 0;
        for (uint32_t a = 0; a < n_R_orbs; a++) {
            is_anc_fwd[pos] = 1;
            for (uint32_t j = 0; j < rorbs[a].len; j++) R_pts_fwd[pos++] = rorbs[a].pts[j];
            free(rorbs[a].pts);
        }
        free(rorbs);
        for (uint32_t i = 0; i < n_loc_base; i++) {
            uint32_t mi = n_loc_base - 1U - i;
            R_pts_m[mi] = R_pts_fwd[i];
            if (is_anc_fwd[i]) { is_anc_m[mi] = 1; }
        }
        for (uint32_t mi = 0; mi < n_loc_base; mi++) if (is_anc_m[mi]) anchors_m[n_anchors++] = mi;
        free(is_anc_fwd);

        /* Collect P orbits in REVERSED canonical order (anchors at end of each orbit!) */
        uint32_t *pcnt = zalloc(N, sizeof(uint32_t));
        for (uint32_t i = 0; i < k; i++) pcnt[uf_find(uf_pt, S.P[i])]++;
        uorb_t *porbs = alloc_b(k * sizeof(uorb_t));
        int32_t *pmap = alloc_b(N * sizeof(int32_t));
        for (uint32_t x = 0; x < N; x++) pmap[x] = -1;
        uint32_t n_porbs = 0;
        for (uint32_t x = 0; x < N; x++) {
            if (pcnt[x]) {
                pmap[x] = (int32_t)n_porbs;
                porbs[n_porbs++] = (uorb_t){alloc_b(pcnt[x] * sizeof(uint32_t)), 0U, x};
            }
        }
        for (uint32_t x = 0; x < N; x++) {
            if (in_P[x]) {
                int32_t oi = pmap[uf_find(uf_pt, x)];
                porbs[oi].pts[porbs[oi].len++] = x;
            }
        }
        free(pmap); free(pcnt); free(uf_pt);
        for (uint32_t a = 0; a < n_porbs; a++) {
            for (uint32_t b = a + 1U; b < n_porbs; b++) {
                if (porbs[b].len > porbs[a].len || (porbs[b].len == porbs[a].len && porbs[b].min_pt < porbs[a].min_pt)) {
                    uorb_t sw = porbs[a]; porbs[a] = porbs[b]; porbs[b] = sw;
                }
            }
        }
        /* Reversed order: largest orbits at the END (highest indices) with anchor at the last slot of each orbit! */
        memset(is_P_anc_rev, 0, k);
        n_P_anchors = n_porbs;
        uint32_t ppos = 0;
        for (uint32_t a = n_porbs; a > 0U; a--) {
            uorb_t *ob = &porbs[a - 1U];
            for (uint32_t j = ob->len; j > 0U; j--) {
                P_perm_rev[ppos++] = (uint32_t)pidx_of[ob->pts[j - 1U]];
            }
            is_P_anc_rev[ppos - 1U] = 1;
            free(ob->pts);
        }
        free(porbs);
        free(pidx_of);
    } else {
        uint32_t pos = 0;
        for (uint32_t x = 0; x < N; x++) if (in_R[x]) R_pts_fwd[pos++] = x;
        for (uint32_t i = 0; i < n_loc_base; i++) {
            uint32_t mi = n_loc_base - 1U - i;
            R_pts_m[mi] = R_pts_fwd[i];
            is_anc_m[mi] = 1;
            anchors_m[mi] = mi;
        }
        n_anchors = n_loc_base;
    }
    rbasis_free(&G0_rb);
    rbasis_free(&A0_rb);

    /* 5. Exhaustive d(RM(2, L)^perp) = 8 */
    bp_res_t bperp = check_bperp_d8(S.L, S.F, S.n_F, nt);

    /* 6. Explicit witness check (with strict duplicate-column rejection) */
    int wit_ok = 0;
    uint32_t wit_w = 0, wit_lbl_w = 0, wit_cols[16] = {0};
    if (S.n_F == 8U) {
        int ok = 1;
        for (uint32_t i = 0; i < 8U; i++) {
            if (S.F[i] >= N || !in_P[S.F[i]]) { ok = 0; break; }
            uint32_t kc_copy = 1U - (uint32_t)h_of_pt[S.F[i]];
            wit_cols[i] = kept_of_par[kc_copy * N + S.F[i]];
            for (uint32_t j = 0; j < i; j++) if (wit_cols[i] == wit_cols[j]) ok = 0;
        }
        if (ok) {
            int z0 = 1;
            for (uint32_t r = 0; r < r_chk; r++) {
                int p = 0;
                for (uint32_t i = 0; i < 8U; i++) p ^= tbit(G0_kept + (size_t)r * nw_kept, wit_cols[i]);
                if (p) { z0 = 0; break; }
            }
            uint32_t lw = 0;
            for (uint32_t r = 0; r < k; r++) {
                int p = 0;
                for (uint32_t i = 0; i < 8U; i++) p ^= tbit(G1_kept + (size_t)r * nw_kept, wit_cols[i]);
                if (p) lw++;
            }
            wit_ok = (z0 && lw > 0U) ? 1 : 0;
            wit_w = 8U;
            wit_lbl_w = lw;
        }
    }

    /* 7. Kept-column moments */
    mom2_res_t mom;
    memset(&mom, 0, sizeof(mom));
    if (do_moments) {
        int use_orb_red = (N_rows > 3000U && aut_verified) ? 1 : 0;
        if (use_orb_red) {
            uint64_t *Gperm = alloc_b((size_t)N_rows * nw_kept * sizeof(uint64_t));
            for (uint32_t i = 0; i < k; i++)
                memcpy(Gperm + (size_t)i * nw_kept, G1_kept + (size_t)P_perm_rev[i] * nw_kept, nw_kept * sizeof(uint64_t));
            memcpy(Gperm + (size_t)k * nw_kept, G0_kept, (size_t)r_chk * nw_kept * sizeof(uint64_t));
            mom = verify_moments_e2(Gperm, N_rows, k, n_kept, 1, is_P_anc_rev, n_P_anchors, nt);
            free(Gperm);
        } else {
            mom = verify_moments_e2(Gall_kept, N_rows, k, n_kept, 0, is_P_anc_rev, n_P_anchors, nt);
        }
    }
    free(P_perm_rev);
    free(is_P_anc_rev);

    /* 8. Extract D_R = (A_0|_R)^perp via rbasis_t + deterministic invertible GF(2) check scrambler */
    uint32_t nw_R = (n_loc_base + 63U) / 64U;
    rbasis_t A0R_rb = rbasis_init(n_loc_base, delta + 1U);
    uint64_t *rrow = alloc_b(nw_R * sizeof(uint64_t));
    for (uint32_t r = 0; r < delta; r++) {
        memset(rrow, 0, nw_R * sizeof(uint64_t));
        const uint64_t *hrow = A0_rows + (size_t)r * nw_N;
        for (uint32_t mi = 0; mi < n_loc_base; mi++) {
            if (tbit(hrow, R_pts_m[mi])) sbit(rrow, mi);
        }
        rbasis_insert(&A0R_rb, rrow);
    }
    free(rrow);
    free(A0_rows);
    uint32_t r_R = A0R_rb.rank;
    if (r_R == 0U || r_R > 256U) fatal("r_R=%u out of [1, 256]", r_R);
    if (r_R > delta) fatal("r_R=%u > delta=%u", r_R, delta);

    s256_t scramble[256];
    build_invertible_scramble256(r_R, scramble);

    s256_t *syn_m = zalloc(n_loc_base, sizeof(s256_t));
    for (uint32_t mi = 0; mi < n_loc_base; mi++) {
        s256_t raw = z256();
        for (uint32_t r = 0; r < r_R; r++) {
            if (tbit(A0R_rb.basis + (size_t)r * nw_R, mi)) raw.q[r >> 6] |= 1ULL << (r & 63U);
        }
        syn_m[mi] = apply_scramble256(scramble, r_R, raw);
    }
    rbasis_free(&A0R_rb);

    /* Build Stage 2 context */
    s2_ctx_t S2;
    memset(&S2, 0, sizeof(S2));
    S2.n_P = k;
    S2.n_base = n_base;
    S2.n_loc_base = n_loc_base;
    S2.r_chk = r_chk;
    S2.max_weight = (uint32_t)max_weight;
    S2.tamper = (tamper_w4 || tamper_w7) ? 1U : 0U;
    S2.p_syn = zalloc(k, sizeof(s512_t));
    S2.p_col = alloc_b(k * sizeof(uint32_t));
    S2.k_c0 = zalloc(n_loc_base, sizeof(s512_t));
    S2.k_c1 = zalloc(n_loc_base, sizeof(s512_t));
    S2.k_diff = zalloc(n_loc_base, sizeof(s512_t));
    S2.k_col0 = alloc_b(n_loc_base * sizeof(uint32_t));
    S2.k_col1 = alloc_b(n_loc_base * sizeof(uint32_t));
    S2.R_pts_m = R_pts_m;
    S2.allK_diff = zalloc(n_base, sizeof(s512_t));
    S2.allK_col0 = alloc_b(n_base * sizeof(uint32_t));
    S2.allK_col1 = alloc_b(n_base * sizeof(uint32_t));
    S2.allK_pts = alloc_b(n_base * sizeof(uint32_t));
    S2.G0_kept = G0_kept;
    S2.G1_kept = G1_kept;
    S2.n_kept = n_kept;
    S2.nw_kept = nw_kept;

    for (uint32_t i = 0; i < k; i++) {
        uint32_t kc_copy = 1U - (uint32_t)S.h[i];
        uint32_t col = kept_of_par[kc_copy * N + S.P[i]];
        S2.p_col[i] = col;
        s512_t s = z512();
        for (uint32_t r = 0; r < r_chk; r++) if (tbit(G0_kept + (size_t)r * nw_kept, col)) s.q[r >> 6] |= 1ULL << (r & 63U);
        S2.p_syn[i] = s;
    }
    for (uint32_t mi = 0; mi < n_loc_base; mi++) {
        uint32_t x = R_pts_m[mi];
        uint32_t c0 = kept_of_par[x], c1 = kept_of_par[N + x];
        S2.k_col0[mi] = c0; S2.k_col1[mi] = c1;
        s512_t s0 = z512(), s1 = z512();
        for (uint32_t r = 0; r < r_chk; r++) {
            const uint64_t *row = G0_kept + (size_t)r * nw_kept;
            if (tbit(row, c0)) s0.q[r >> 6] |= 1ULL << (r & 63U);
            if (tbit(row, c1)) s1.q[r >> 6] |= 1ULL << (r & 63U);
        }
        S2.k_c0[mi] = s0; S2.k_c1[mi] = s1; S2.k_diff[mi] = x512(s0, s1);
    }
    uint32_t ak = 0;
    for (uint32_t mi = 0; mi < n_loc_base; mi++) {
        S2.allK_pts[ak] = R_pts_m[mi];
        S2.allK_col0[ak] = S2.k_col0[mi];
        S2.allK_col1[ak] = S2.k_col1[mi];
        S2.allK_diff[ak] = S2.k_diff[mi];
        ak++;
    }
    for (uint32_t x = 0; x < N; x++) {
        if (!in_P[x] && !in_R[x]) {
            uint32_t c0 = kept_of_par[x], c1 = kept_of_par[N + x];
            S2.allK_pts[ak] = x;
            S2.allK_col0[ak] = c0; S2.allK_col1[ak] = c1;
            s512_t sd = z512();
            for (uint32_t r = 0; r < r_chk; r++) {
                const uint64_t *row = G0_kept + (size_t)r * nw_kept;
                if (tbit(row, c0) ^ tbit(row, c1)) sd.q[r >> 6] |= 1ULL << (r & 63U);
            }
            S2.allK_diff[ak] = sd;
            ak++;
        }
    }
    if (ak != n_base) fatal("allK count mismatch");

    /* Tamper injection on the EXACT SAME physical points R_pts_fwd[0..bw-1] (which are mirrored positions n_loc_base-1..n_loc_base-bw!) */
    uint32_t tamper_base_weight = 0;
    if (tamper_w4 || tamper_w7) {
        uint32_t bw = tamper_w7 ? 7U : (uint32_t)(4 - t_swt);
        tamper_base_weight = bw;
        if (bw + 1U >= n_loc_base || k < 3U) fatal("design too small for tamper");
        /* Mirror index of forward position f is n_loc_base - 1 - f */
        uint32_t m_bw = n_loc_base - 1U - bw;
        s512_t slk = z512();
        if (t_sid == 1) slk = S2.p_syn[0];
        else if (t_sid == 2) slk = x512(S2.p_syn[0], S2.p_syn[1]);
        else if (t_sid == 3) slk = S2.k_diff[m_bw];
        else if (t_sid == 4) slk = x512(x512(S2.p_syn[0], S2.p_syn[1]), S2.p_syn[2]);
        else if (t_sid == 5) slk = x512(S2.p_syn[0], S2.k_diff[m_bw]);

        s256_t sd = z256();
        s512_t sc0 = slk, sc1 = slk;
        for (uint32_t f = 0; f + 1U < bw; f++) {
            uint32_t mf = n_loc_base - 1U - f;
            sd = x256(sd, syn_m[mf]);
            sc0 = x512(sc0, S2.k_c0[mf]);
            sc1 = x512(sc1, S2.k_c1[mf]);
        }
        uint32_t m_last = n_loc_base - bw; /* forward pos bw - 1 */
        syn_m[m_last] = sd;
        S2.k_c0[m_last] = sc0;
        S2.k_c1[m_last] = sc1;
        S2.k_diff[m_last] = x512(sc0, sc1);
        S2.allK_diff[m_last] = S2.k_diff[m_last];
    }

    s2_init_sorted(&S2);

    /* 9. Stage 1 + Streaming Stage 2 */
    double t_s1 = wall_sec();
    s2_stat_t s2_total;
    memset(&s2_total, 0, sizeof(s2_total));
    uint64_t all_w1_4[4] = {0, 0, 0, 0};
    search_w1_to_w4_hash(syn_m, n_loc_base, is_anc_m, (uint32_t)max_weight, &S2, &s2_total, all_w1_4);

    int anchored_ran = 0;
    uint32_t t_sz = 0, pass_bits = 0;
    uint64_t table_items = 0, table_expected = 0;
    uint64_t queries[4] = {0, 0, 0, 0}, queries_expected[4] = {0, 0, 0, 0};

    if (max_weight >= 5) {
        if (n_loc_base >= 8192U) fatal("n_loc_base=%u exceeds uint8 min_t3_lo bound (8192)", n_loc_base);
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

        uint32_t *sbeta = alloc_b(n_loc_base * sizeof(uint32_t));
        uint32_t *sidx = alloc_b(n_loc_base * sizeof(uint32_t));
        for (uint32_t i = 0; i < n_loc_base; i++) {
            sbeta[i] = (uint32_t)((syn_m[i].q[0] >> rem_bits) & (uint64_t)(n_passes - 1U));
            sidx[i] = (uint32_t)(syn_m[i].q[0] & (uint64_t)idx_mask);
        }

        uint32_t *sstart = zalloc((size_t)n_passes + 1U, sizeof(uint32_t));
        for (uint32_t i = 0; i < n_loc_base; i++) sstart[sbeta[i] + 1U]++;
        for (uint32_t p = 0; p < n_passes; p++) sstart[p + 1U] += sstart[p];
        uint16_t *scol = alloc_b(n_loc_base * sizeof(uint16_t));
        {
            uint32_t *sc = alloc_b(n_passes * sizeof(uint32_t));
            memcpy(sc, sstart, n_passes * sizeof(uint32_t));
            for (uint32_t i = 0; i < n_loc_base; i++) scol[sc[sbeta[i]]++] = (uint16_t)i;
            free(sc);
        }

        /* Pre-bucket pairs (pj ASCENDING inside each bucket) */
        uint32_t *bstart = zalloc((size_t)n_passes + 1U, sizeof(uint32_t));
        for (uint32_t j = 0; j < n_loc_base; j++)
            for (uint32_t i = 0; i < j; i++)
                bstart[(sbeta[i] ^ sbeta[j]) + 1U]++;
        for (uint32_t p = 0; p < n_passes; p++) bstart[p + 1U] += bstart[p];
        uint32_t npairs = bstart[n_passes];
        uint16_t *pi_arr = alloc_b(npairs * sizeof(uint16_t));
        uint16_t *pj_arr = alloc_b(npairs * sizeof(uint16_t));
        uint32_t *pidx_arr = alloc_b(npairs * sizeof(uint32_t));
        uint32_t *cur = alloc_b(n_passes * sizeof(uint32_t));
        memcpy(cur, bstart, n_passes * sizeof(uint32_t));
        for (uint32_t j = 0; j < n_loc_base; j++) {
            uint32_t bj = sbeta[j], kj = sidx[j];
            for (uint32_t i = 0; i < j; i++) {
                uint32_t pos = cur[sbeta[i] ^ bj]++;
                pi_arr[pos] = (uint16_t)i;
                pj_arr[pos] = (uint16_t)j;
                pidx_arr[pos] = (sidx[i] ^ kj) & idx_mask;
            }
        }
        free(cur);

        atomic_uint next_pass, done_passes;
        atomic_init(&next_pass, 0U);
        atomic_init(&done_passes, 0U);
        uint8_t *pass_done = zalloc(n_passes, 1);

        mir_ctx_t M = {
            .nR = n_loc_base, .r_R = r_R, .W = (uint32_t)max_weight, .t_sz = t_sz,
            .pass_bits = pass_bits, .n_passes = n_passes, .idx_bits = idx_bits, .n_idx = n_idx, .idx_mask = idx_mask,
            .syn_m = syn_m, .sbeta = sbeta, .sidx = sidx, .anchors_m = anchors_m, .n_anchors = n_anchors,
            .is_anc_m = is_anc_m, .sstart = sstart, .scol = scol, .bstart = bstart, .pi_arr = pi_arr, .pj_arr = pj_arr, .pidx_arr = pidx_arr,
            .S2 = &S2, .next_pass = &next_pass, .done_passes = &done_passes, .pass_done = pass_done,
            .progress = progress, .t0 = wall_sec()
        };

        mir_worker_t workers[MAX_THR];
        for (int t = 0; t < nt; t++) {
            memset(&workers[t], 0, sizeof(workers[t]));
            workers[t].M = &M;
        }
        if (spawn_join(engine2_pass_worker, workers, sizeof(mir_worker_t), nt, "engine2_pass_worker") != 0)
            fatal("pass workers failed");

        for (uint32_t p = 0; p < n_passes; p++) if (pass_done[p] != 1U) fatal("pass %u missing", p);
        for (int t = 0; t < nt; t++) {
            if (!workers[t].completed) fatal("worker %d incomplete", t);
            table_items += workers[t].table_items;
            for (int q = 0; q < 4; q++) queries[q] += workers[t].queries[q];
            merge_stat_e2(&s2_total, &workers[t].s2);
        }

        table_expected = choose_u64(n_loc_base, t_sz);
        if (table_items != table_expected) fatal("table_items mismatch");
        for (uint32_t a = 0; a < n_anchors; a++) {
            uint64_t rem = (uint64_t)anchors_m[a];
            if (t_sz == 2U) {
                queries_expected[2] += choose_u64(rem, 2U);
            } else {
                queries_expected[1] += rem;
                queries_expected[2] += choose_u64(rem, 2U);
                if (max_weight >= 7) queries_expected[3] += choose_u64(rem, 3U);
            }
        }
        for (int q = 0; q < 4; q++) if (queries[q] != queries_expected[q]) fatal("queries[%d] mismatch", q);
        free(pass_done); free(pidx_arr); free(pj_arr); free(pi_arr); free(bstart); free(scol); free(sstart); free(sidx); free(sbeta);
    }
    double search_sec = wall_sec() - t_s1;

    uint64_t total_unsearched = 0;
    for (uint32_t w = 1U; w <= (uint32_t)max_weight; w++) {
        uint64_t cw = s2_total.canonical_words[w - 1U];
        uint32_t req_s = (uint32_t)max_weight - w;
        uint32_t srch_s = (req_s > MAX_S2_SLACK) ? MAX_S2_SLACK : req_s;
        uint64_t exp_l = cw ? cw * lifts_formula(k, n_base, w, srch_s) : 0ULL;
        if (s2_total.lifts[w - 1U] != exp_l) fatal("lift count mismatch at w=%u", w);
        uint64_t exp_u = (req_s > MAX_S2_SLACK) ? cw : 0ULL;
        if (s2_total.unsearched_slack_words[w - 1U] != exp_u) fatal("unsearched slack count mismatch at w=%u", w);
        total_unsearched += s2_total.unsearched_slack_words[w - 1U];
    }

    int d_ge[10];
    for (int j = 5; j <= 9; j++) d_ge[j] = -1;
    for (int j = 5; j <= 9; j++) {
        int bad_below = 0;
        int inc_below = 0;
        for (int w = 1; w < j && w <= max_weight; w++) {
            if (s2_total.harmful[w - 1] > 0ULL) bad_below = 1;
            if (s2_total.canonical_words[w - 1] > 0ULL && (uint32_t)(j - 1 - w) > MAX_S2_SLACK)
                inc_below = 1;
        }
        if (bad_below) d_ge[j] = 0;
        else if (j > 8 && wit_ok && wit_w == 8U) d_ge[j] = 0;
        else if (inc_below) d_ge[j] = -1;
        else if (j - 1 <= max_weight && j - 1 < bperp.distance) d_ge[j] = 1;
    }

    double elapsed_sec = wall_sec() - t0;

    FILE *out = json_out ? open_out_safe(json_out) : stdout;
    fprintf(out, "{\n");
    fprintf(out, "  \"schema\": \"msd_phase12_verify_v1\",\n");
    fprintf(out, "  \"engine\": \"%s\",\n", ENGINE_NAME);
    fprintf(out, "  \"algorithm\": \"%s\",\n", ENGINE_ALGO);
    fprintf(out, "  \"family\": \"uuv_rm2\",\n");
    fprintf(out, "  \"mode\": \"%s\",\n", S.loc_declared ? "localized-two-stage" : "two-stage");
    fprintf(out, "  \"L\": %d,\n  \"r\": %d,\n  \"s\": %d,\n", S.L, S.r, S.s);
    fprintf(out, "  \"n\": %u,\n  \"k\": %u,\n  \"r_chk\": %u,\n  \"n_parent\": %u,\n", n_kept, k, r_chk, n_parent);
    fprintf(out, "  \"dim_A\": %u,\n  \"dim_B\": %u,\n", dim_A, dim_B);
    fprintf(out, "  \"G1_identity_and_G0_zero_on_punctures\": %s,\n", g1_g0_ok ? "true" : "false");
    fprintf(out, "  \"aut_declared\": %s,\n  \"aut_group_verified\": %s,\n  \"aut_field_bits\": %d,\n  \"aut_group_order\": %u,\n",
            S.aut_declared ? "true" : "false", aut_verified ? "true" : "false", S.aut_field_bits, aut_order);
    fprintf(out, "  \"max_kept_orbit_size\": %u,\n  \"aut_kept_orbits\": %u,\n", max_kept_orb, n_kept_orbs);
    fprintf(out, "  \"base\": {\n");
    fprintf(out, "    \"n_base\": %u,\n    \"n_loc_base\": %u,\n    \"delta\": %u,\n    \"r_loc_checks\": %u,\n    \"n_P\": %u,\n",
            n_base, n_loc_base, delta, r_R, k);
    fprintf(out, "    \"localized\": %s,\n    \"loc_max_deg\": %d,\n    \"loc_monomials_count\": %u,\n    \"loc_fb_in_A0_checked\": %u,\n    \"loc_verified\": %s,\n",
            S.loc_declared ? "true" : "false", S.loc_declared ? S.loc_max_deg : -1, S.n_loc_mons, loc_fb_checked,
            (S.loc_declared ? (loc_verified ? "true" : "false") : "false"));
    fprintf(out, "    \"rank_A_on_P\": %u,\n    \"hyp_rank_A_on_P_full\": true,\n", rank_A_on_P);
    fprintf(out, "    \"double_punctures\": 0,\n    \"hyp_no_double_punctures\": true,\n");
    fprintf(out, "    \"fold_rows_checked\": %u,\n    \"fold_rows_in_G0_rowspace\": %s,\n", delta, fold_ok ? "true" : "false");
    fprintf(out, "    \"slack_beta_rank\": %u,\n    \"slack_syn_rank\": %u,\n    \"slack_joint_rank\": %u,\n    \"slack_injective\": %s,\n",
            rk_beta, rk_slk, rk_joint, slack_inj ? "true" : "false");
    fprintf(out, "    \"bperp_dim_B\": %u,\n    \"bperp_points\": %u,\n    \"bperp_generators_verified\": %u,\n",
            bperp.dim_B, bperp.points, bperp.gens_verified);
    fprintf(out, "    \"bperp_orbit_chain\": "); print_u32_arr(out, bperp.orbit_chain, 4U); fprintf(out, ",\n");
    fprintf(out, "    \"bperp_lookups\": %" PRIu64 ",\n    \"bperp_zero_sum_sets_weight_le_7\": %" PRIu64 ",\n",
            bperp.lookups, bperp.zero_sum_le7);
    fprintf(out, "    \"bperp_weight8_flat_verified\": %s,\n    \"bperp_distance\": %d,\n",
            bperp.flat_verified ? "true" : "false", bperp.distance);
    fprintf(out, "    \"aut_group_verified\": %s,\n    \"aut_group_order\": %u,\n    \"max_orbit_size\": %u,\n    \"orbits\": %u,\n",
            aut_verified ? "true" : "false", aut_order, max_R_orb, n_R_orbs);
    fprintf(out, "    \"hypotheses_verified\": %s\n",
            (fold_ok && slack_inj && bperp.distance == 8 && (!S.loc_declared || loc_verified)) ? "true" : "false");
    fprintf(out, "  },\n");
    fprintf(out, "  \"tamper_w4\": %s,\n  \"tamper_w7\": %s,\n  \"tamper_slack\": \"%s\",\n  \"tamper_base_weight\": %u,\n",
            tamper_w4 ? "true" : "false", tamper_w7 ? "true" : "false", tamper_slack_str, tamper_base_weight);
    fprintf(out, "  \"base_words_all_w1_to_w4\": "); print_u64_arr(out, all_w1_4, 4U); fprintf(out, ",\n");
    fprintf(out, "  \"base_words\": "); print_u64_arr(out, s2_total.canonical_words, W_LIM); fprintf(out, ",\n");
    for (int j = 5; j <= 9; j++) {
        fprintf(out, "  \"d_ge_%d\": %s,\n", j, d_ge[j] == 1 ? "true" : (d_ge[j] == 0 ? "false" : "null"));
    }
    fprintf(out, "  \"explicit_witness_verified\": %s,\n  \"explicit_witness_weight\": %u,\n  \"explicit_witness_label_weight\": %u,\n",
            wit_ok ? "true" : "false", wit_w, wit_lbl_w);
    fprintf(out, "  \"explicit_witness_cols\": "); print_u32_arr(out, wit_cols, wit_ok ? wit_w : 0U); fprintf(out, ",\n");
    fprintf(out, "  \"search\": {\n");
    fprintf(out, "    \"code\": \"%s\",\n    \"columns\": %u,\n    \"syndrome_bits\": %u,\n",
            S.loc_declared ? "localized_D_R" : "base_D", n_loc_base, r_R);
    fprintf(out, "    \"orbit_reduced\": %s,\n    \"anchors\": %u,\n    \"max_weight_requested\": %d,\n",
            aut_verified ? "true" : "false", n_anchors, max_weight);
    fprintf(out, "    \"anchored_ran\": %s,\n    \"table_set_size\": %u,\n    \"pass_bits\": %u,\n",
            anchored_ran ? "true" : "false", t_sz, pass_bits);
    fprintf(out, "    \"table_items\": %" PRIu64 ",\n    \"table_items_expected\": %" PRIu64 ",\n", table_items, table_expected);
    fprintf(out, "    \"queries\": "); print_u64_arr(out, queries, 4U); fprintf(out, ",\n");
    fprintf(out, "    \"queries_expected\": "); print_u64_arr(out, queries_expected, 4U); fprintf(out, "\n");
    fprintf(out, "  },\n");
    fprintf(out, "  \"stage2\": {\n");
    fprintf(out, "    \"max_total_weight\": %d,\n    \"max_slack_weight\": %u,\n    \"syndrome_bits\": %u,\n",
            max_weight, MAX_S2_SLACK, r_chk);
    fprintf(out, "    \"kept_copies_of_P\": %u,\n    \"base_points\": %u,\n    \"localized_base_points\": %u,\n", k, n_base, n_loc_base);
    fprintf(out, "    \"canonical_words\": "); print_u64_arr(out, s2_total.canonical_words, W_LIM); fprintf(out, ",\n");
    fprintf(out, "    \"unsearched_slack_words\": "); print_u64_arr(out, s2_total.unsearched_slack_words, W_LIM); fprintf(out, ",\n");
    fprintf(out, "    \"slack_coverage_complete\": %s,\n", total_unsearched == 0ULL ? "true" : "false");
    fprintf(out, "    \"lifts\": "); print_u64_arr(out, s2_total.lifts, W_LIM); fprintf(out, ",\n");
    fprintf(out, "    \"accepted\": "); print_u64_arr(out, s2_total.accepted, W_LIM); fprintf(out, ",\n");
    fprintf(out, "    \"harmful\": "); print_u64_arr(out, s2_total.harmful, W_LIM); fprintf(out, ",\n");
    fprintf(out, "    \"accepted_by_slack\": {\"none\": %" PRIu64 ", \"one_P\": %" PRIu64 ", \"two_P\": %" PRIu64 ", \"pair_K\": %" PRIu64 ", \"three_P\": %" PRIu64 ", \"one_P_and_pair_K\": %" PRIu64 "},\n",
            s2_total.acc_none, s2_total.acc_one_P, s2_total.acc_two_P, s2_total.acc_pair_K, s2_total.acc_three_P, s2_total.acc_one_P_and_pair_K);
    fprintf(out, "    \"least_accepted_weight\": %u,\n    \"least_accepted_cols\": ", s2_total.least_acc_w);
    print_u32_arr(out, s2_total.least_acc_cols, s2_total.least_acc_w); fprintf(out, ",\n");
    fprintf(out, "    \"least_base_word_weight\": %u,\n    \"least_base_word_points\": ", s2_total.least_base_w);
    print_u32_arr(out, s2_total.least_base_pts, s2_total.least_base_w); fprintf(out, "\n");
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
        if (fclose(out) != 0) fatal("fclose failed");
    }

    s2_free_sorted(&S2);
    free(S2.p_syn); free(S2.p_col); free(S2.k_c0); free(S2.k_c1); free(S2.k_diff);
    free(S2.k_col0); free(S2.k_col1); free(S2.allK_diff); free(S2.allK_col0); free(S2.allK_col1); free(S2.allK_pts);
    free(syn_m); free(anchors_m); free(is_anc_m); free(R_pts_m); free(R_pts_fwd);
    free(in_R); free(f_val); free(h_of_pt); free(in_P); free(Gall_kept); free(par_of_kept); free(kept_of_par);
    free(is_punc); free(punc_coords); free(mons_A); free(mons_B);
    free(S.loc_mons); free(S.P); free(S.Q); free(S.F); free(S.h);
    return 0;
}
