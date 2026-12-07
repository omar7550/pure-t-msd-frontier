/*
 * msd_phase11_engine2.c -- Independent Exact Verifier Engine 2 for Phase 11 pure-T factories.
 *
 * Written independently of Engine 1 (msd_phase11_engine1.c), using distinct algorithms and data
 * structures at every stage:
 *   1. Matrix builder: descending monomial evaluation order; reverse-order RREF eliminating
 *      punctured coordinates from last to first and taking pivots from the bottom.
 *   2. Base code D: NO row elimination on A.  Point evaluation vectors of P are inserted into a
 *      fully reduced echelon basis indexed by lowest monomial, and each base point's delta-bit
 *      syndrome is read from the free monomials, then multiplied by a verified-invertible
 *      deterministic GF(2) scrambling matrix so pass splitting uses different check combinations.
 *   3. Symmetry group G: highest-bit fully reduced basis reconstruction checks; union-find for
 *      orbit computation; plain list closure.
 *   4. d(RM(2, L)^perp) = 8: verified affine generators + orbit chain + open-addressing hash set
 *      (no sorting).
 *   5. Kept-column moments M_1, M_2, M_3 (exhaustive): column-major parity accumulation for
 *      triples (l, i, j) with l < i (opposite direction to Engine 1; worker: engine2_moment_worker).
 *   6. Stage 1 + Streaming Stage 2 (weights 1..W, W <= 7):
 *      - Weights 1..min(W, 4): open-addressing hash tables of singles and pairs (no sorting).
 *      - Weights 5..W: MIRRORED canonical column order (T < Q < anchor), flat contiguous
 *        counting-sorted arrays per pass (no linked lists) ordered by (key, t3 ascending) with
 *        L2-resident uint8_t min_t3_lo filter, self-join for weight 6, and streaming Stage 2
 *        (worker: engine2_pass_worker).
 *      - Stage 2 slack lookups: sorted arrays + binary search for P, K-both, and radix-sorted
 *        P-pairs (exact full 192-bit syndrome verification); counting-order 4-wide scan checking
 *        w1 first for zero-slack weight-W lifts; raw G_0/G_1 recheck of every accepted lift.
 *   7. Fail-closed pthread_create / pthread_join checks and worker completion verification.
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

#define ENGINE_NAME "msd_phase11_engine2"
#define ENGINE_ALGO "reverse_rref_point_eval_plus_scrambled_mirrored_flat_sorted_min_t3_plus_bsearch_stage2_count4"
#define MAX_THR 8
#define W_LIM 7
#define NO_IDX 0xFFFFFFFFU

typedef struct {
    uint64_t a, b, c;
} s192_t;

static inline s192_t s192_zero(void) { return (s192_t){0ULL, 0ULL, 0ULL}; }
static inline s192_t s192_xor(s192_t x, s192_t y) { return (s192_t){x.a ^ y.a, x.b ^ y.b, x.c ^ y.c}; }
static inline int s192_zero_p(s192_t x) { return (x.a | x.b | x.c) == 0ULL; }
static inline int s192_cmp(s192_t x, s192_t y) {
    if (x.a != y.a) return (x.a > y.a) - (x.a < y.a);
    if (x.b != y.b) return (x.b > y.b) - (x.b < y.b);
    return (x.c > y.c) - (x.c < y.c);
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

/* ------------------------------------------------------------------------------------ JSON reader */

typedef struct {
    int L, r, s;
    uint32_t n_P, n_Q, n_F;
    uint32_t *P, *Q, *F;
    uint8_t *h;
    int aut_declared, aut_field_bits, aut_frobenius;
    uint32_t gf_poly, aut_mul_g;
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
    }
    free(js);
    return S;
}

/* ------------------------------------------------------------------------------------ Highest-bit Reduced Basis */

typedef struct {
    uint32_t nbits, nw, rank;
    int32_t *piv_of_bit; /* nbits -> row idx or -1 */
    uint64_t *basis;     /* max_rows x nw */
} rbasis_t;

static rbasis_t rbasis_init(uint32_t nbits, uint32_t max_rows) {
    rbasis_t B;
    B.nbits = nbits;
    B.nw = (nbits + 63U) / 64U;
    B.rank = 0;
    B.piv_of_bit = alloc_b(nbits * sizeof(int32_t));
    for (uint32_t i = 0; i < nbits; i++) B.piv_of_bit[i] = -1;
    B.basis = zalloc((size_t)max_rows * B.nw, sizeof(uint64_t));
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
                /* Reduce existing rows at bit? Not required for membership, just store! */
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
    for (uint32_t i = 0; i < nrows; i++) rbasis_insert(&B, mat + (size_t)i * nw);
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

/* ------------------------------------------------------------------------------------ d(RM(2,L)^perp)=8 (Open-Addressing Hash Set) */

typedef struct {
    uint64_t lo, hi;
    uint32_t pt; /* NO_IDX if empty */
} bhash_slot_t;

typedef struct {
    uint32_t dim_B, points, gens_verified;
    uint32_t orbit_chain[4];
    uint64_t lookups, zero_sum_le7;
    int flat_verified;
    int distance;
} bperp_out_t;

static bperp_out_t check_bperp_hash(int L, const uint32_t *F, uint32_t n_F) {
    bperp_out_t R;
    memset(&R, 0, sizeof(R));
    uint32_t N = 1U << (uint32_t)L;
    uint32_t mons[160], dim_B = 0;
    for (uint32_t m = N; m > 0U; m--) {
        uint32_t mm = m - 1U;
        if (__builtin_popcount(mm) <= 2) mons[dim_B++] = mm;
    }
    if (dim_B > 128U) fatal("dim_B > 128");
    R.dim_B = dim_B;
    R.points = N;
    uint32_t nw = (N + 63U) / 64U;
    uint64_t *Bmat = zalloc((size_t)dim_B * nw, sizeof(uint64_t));
    rbasis_t RB = rbasis_init(N, dim_B);
    for (uint32_t i = 0; i < dim_B; i++) {
        for (uint32_t x = 0; x < N; x++) if ((x & mons[i]) == mons[i]) sbit(Bmat + (size_t)i * nw, x);
        rbasis_insert(&RB, Bmat + (size_t)i * nw);
    }
    if (RB.rank != dim_B) fatal("RM(2,L) rank mismatch");

    uint64_t *prow = alloc_b(nw * sizeof(uint64_t));
    uint32_t gcnt = 0;
    for (int i = 0; i < L; i++) {
        for (uint32_t r = 0; r < dim_B; r++) {
            memset(prow, 0, nw * sizeof(uint64_t));
            for (uint32_t x = 0; x < N; x++) if (tbit(Bmat + (size_t)r * nw, x)) sbit(prow, x ^ (1U << (uint32_t)i));
            if (!rbasis_member(&RB, prow)) fatal("translation %d failed", i);
        }
        gcnt++;
    }
    for (int i = 0; i < L; i++) {
        for (int j = 0; j < L; j++) {
            if (i == j) continue;
            for (uint32_t r = 0; r < dim_B; r++) {
                memset(prow, 0, nw * sizeof(uint64_t));
                for (uint32_t x = 0; x < N; x++)
                    if (tbit(Bmat + (size_t)r * nw, x)) sbit(prow, x ^ (((x >> (uint32_t)j) & 1U) << (uint32_t)i));
                if (!rbasis_member(&RB, prow)) fatal("transvection (%d,%d) failed", i, j);
            }
            gcnt++;
        }
    }
    R.gens_verified = gcnt;
    free(prow);
    rbasis_free(&RB);

    /* Stabilizer orbit chain via union-find */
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
        uint32_t root = uf_find(par, fixed[st]), sz = 0;
        for (uint32_t x = 0; x < N; x++) if (uf_find(par, x) == root) sz++;
        R.orbit_chain[st] = sz;
    }
    free(par);
    if (R.orbit_chain[0] != N || R.orbit_chain[1] != N - 1U || R.orbit_chain[2] != N - 2U || R.orbit_chain[3] != N - 4U)
        fatal("unexpected orbit chain");

    /* Open-addressing hash table of column syndromes */
    uint32_t hsz = 16;
    while (hsz < N * 4U) hsz <<= 1;
    uint32_t hmask = hsz - 1U;
    bhash_slot_t *ht = alloc_b(hsz * sizeof(bhash_slot_t));
    for (uint32_t i = 0; i < hsz; i++) ht[i].pt = NO_IDX;
    uint64_t (*bcol)[2] = zalloc(N, sizeof(*bcol));
    for (uint32_t x = 0; x < N; x++) {
        uint64_t lo = 0, hi = 0;
        for (uint32_t i = 0; i < dim_B; i++) {
            if (tbit(Bmat + (size_t)i * nw, x)) {
                if (i < 64U) lo |= 1ULL << i;
                else hi |= 1ULL << (i - 64U);
            }
        }
        bcol[x][0] = lo; bcol[x][1] = hi;
        uint32_t h = (uint32_t)hash64(lo ^ hash64(hi)) & hmask;
        while (ht[h].pt != NO_IDX) h = (h + 1U) & hmask;
        ht[h] = (bhash_slot_t){lo, hi, x};
    }
    free(Bmat);

    uint64_t zcnt = 0, lookups = 4;
    if ((bcol[0][0] | bcol[0][1]) == 0ULL) zcnt++;
    if (((bcol[0][0] ^ bcol[1][0]) | (bcol[0][1] ^ bcol[1][1])) == 0ULL) zcnt++;
    uint64_t s012_0 = bcol[0][0] ^ bcol[1][0] ^ bcol[2][0];
    uint64_t s012_1 = bcol[0][1] ^ bcol[1][1] ^ bcol[2][1];
    if ((s012_0 | s012_1) == 0ULL) zcnt++;
    if (((s012_0 ^ bcol[3][0]) | (s012_1 ^ bcol[3][1])) == 0ULL) zcnt++;

    uint64_t base0 = s012_0 ^ bcol[4][0], base1 = s012_1 ^ bcol[4][1];
    uint32_t *rem = alloc_b(N * sizeof(uint32_t));
    uint32_t nrem = 0;
    for (uint32_t x = 3; x < N; x++) if (x != 4U) rem[nrem++] = x;

    lookups++;
    if ((base0 | base1) == 0ULL) zcnt++;

    lookups++;
    {
        uint32_t h = (uint32_t)hash64(base0 ^ hash64(base1)) & hmask;
        while (ht[h].pt != NO_IDX) {
            if (ht[h].lo == base0 && ht[h].hi == base1 && ht[h].pt >= 3U && ht[h].pt != 4U) zcnt++;
            h = (h + 1U) & hmask;
        }
    }
    for (uint32_t i = 0; i < nrem; i++) {
        uint32_t xi = rem[i];
        uint64_t t0 = base0 ^ bcol[xi][0], t1 = base1 ^ bcol[xi][1];
        lookups++;
        uint32_t h = (uint32_t)hash64(t0 ^ hash64(t1)) & hmask;
        while (ht[h].pt != NO_IDX) {
            if (ht[h].lo == t0 && ht[h].hi == t1 && ht[h].pt > xi && ht[h].pt != 4U) zcnt++;
            h = (h + 1U) & hmask;
        }
    }
    for (uint32_t i = 0; i < nrem; i++) {
        uint32_t xi = rem[i];
        uint64_t b0i = base0 ^ bcol[xi][0], b1i = base1 ^ bcol[xi][1];
        for (uint32_t j = i + 1U; j < nrem; j++) {
            uint32_t xj = rem[j];
            uint64_t t0 = b0i ^ bcol[xj][0], t1 = b1i ^ bcol[xj][1];
            lookups++;
            uint32_t h = (uint32_t)hash64(t0 ^ hash64(t1)) & hmask;
            while (ht[h].pt != NO_IDX) {
                if (ht[h].lo == t0 && ht[h].hi == t1 && ht[h].pt > xj && ht[h].pt != 4U) zcnt++;
                h = (h + 1U) & hmask;
            }
        }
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

/* ------------------------------------------------------------------------------------ Moments M1,M2,M3 (l < i direction!) */

typedef struct {
    const uint64_t *rmaj;
    const uint64_t *cmaj;
    uint32_t nr, nc, nwc, nwr;
    atomic_uint *next_j;
    uint64_t p_chk, p_bad, t_chk, t_bad;
    int done;
} mom2_job_t;

void *engine2_moment_worker(void *arg) {
    mom2_job_t *J = (mom2_job_t *)arg;
    uint32_t nr = J->nr, nwc = J->nwc, nwr = J->nwr;
    uint64_t *acc = alloc_b(nwr * sizeof(uint64_t));
    for (;;) {
        uint32_t j = atomic_fetch_add(J->next_j, 1U);
        if (j >= nr) break;
        const uint64_t *rj = J->rmaj + (size_t)j * nwc;
        for (uint32_t i = 0; i < j; i++) {
            const uint64_t *ri = J->rmaj + (size_t)i * nwc;
            uint32_t wlim = (i + 63U) / 64U;
            if (wlim > 0U) memset(acc, 0, wlim * sizeof(uint64_t));
            uint32_t par = 0;
            for (uint32_t w = 0; w < nwc; w++) {
                uint64_t both = ri[w] & rj[w];
                if (!both) continue;
                par ^= (uint32_t)__builtin_parityll(both);
                if (wlim > 0U) {
                    uint32_t base = w << 6;
                    while (both) {
                        uint32_t tz = (uint32_t)__builtin_ctzll(both);
                        both &= both - 1ULL;
                        const uint64_t *cm = J->cmaj + (size_t)(base + tz) * nwr;
                        for (uint32_t u = 0; u < wlim; u++) acc[u] ^= cm[u];
                    }
                }
            }
            J->p_chk++;
            if (par) J->p_bad++;
            if (i > 0U) {
                J->t_chk += (uint64_t)i;
                uint32_t full_w = i >> 6, rem_b = i & 63U;
                uint32_t bad = 0;
                for (uint32_t u = 0; u < full_w; u++) bad += (uint32_t)__builtin_popcountll(acc[u]);
                if (rem_b > 0U) bad += (uint32_t)__builtin_popcountll(acc[full_w] & ((1ULL << rem_b) - 1ULL));
                J->t_bad += bad;
            }
        }
    }
    free(acc);
    J->done = 1;
    return NULL;
}

typedef struct {
    int ran, passed;
    uint32_t rows;
    uint64_t s_chk, s_bad, p_chk, p_bad, t_chk, t_bad;
    double sec;
} mom2_res_t;

static mom2_res_t run_moments2(const uint64_t *Gall, uint32_t nr, uint32_t r_chk_rows, uint32_t nc, int nt) {
    double t0 = wall_sec();
    mom2_res_t M;
    memset(&M, 0, sizeof(M));
    M.ran = 1; M.rows = nr;
    uint32_t nwc = (nc + 63U) / 64U, nwr = (nr + 63U) / 64U;
    for (uint32_t i = 0; i < nr; i++) {
        uint32_t par = 0;
        const uint64_t *ri = Gall + (size_t)i * nwc;
        for (uint32_t w = 0; w < nwc; w++) par ^= (uint32_t)__builtin_parityll(ri[w]);
        /* Gall = [G0 (0..r_chk-1, even weight); G1 (r_chk..nr-1, odd weight)] */
        M.s_chk++; if (par != (i >= r_chk_rows ? 1U : 0U)) M.s_bad++;
    }
    uint64_t *cmaj = zalloc((size_t)nc * nwr, sizeof(uint64_t));
    for (uint32_t i = 0; i < nr; i++) {
        const uint64_t *ri = Gall + (size_t)i * nwc;
        for (uint32_t w = 0; w < nwc; w++) {
            uint64_t x = ri[w]; uint32_t base = w << 6;
            while (x) { uint32_t tz = (uint32_t)__builtin_ctzll(x); x &= x - 1ULL; sbit(cmaj + (size_t)(base + tz) * nwr, i); }
        }
    }
    atomic_uint next_j;
    atomic_init(&next_j, 0U);
    mom2_job_t jobs[MAX_THR];
    memset(jobs, 0, sizeof(jobs));
    for (int t = 0; t < nt; t++) {
        jobs[t] = (mom2_job_t){Gall, cmaj, nr, nc, nwc, nwr, &next_j, 0, 0, 0, 0, 0};
    }
    if (spawn_join(engine2_moment_worker, jobs, sizeof(mom2_job_t), nt, "engine2_moment_worker") != 0)
        fatal("moment workers failed");
    for (int t = 0; t < nt; t++) {
        if (!jobs[t].done) fatal("moment worker %d incomplete", t);
        M.p_chk += jobs[t].p_chk; M.p_bad += jobs[t].p_bad;
        M.t_chk += jobs[t].t_chk; M.t_bad += jobs[t].t_bad;
    }
    free(cmaj);
    if (M.p_chk != choose_u64(nr, 2) || M.t_chk != choose_u64(nr, 3)) fatal("moment counts mismatch");
    M.passed = (M.s_bad == 0 && M.p_bad == 0 && M.t_bad == 0) ? 1 : 0;
    M.sec = wall_sec() - t0;
    return M;
}

/* ------------------------------------------------------------------------------------ Stage 2 (Sorted Arrays + Binary Search) */

typedef struct {
    s192_t syn;
    uint32_t idx;
} s2_ent1_t;

typedef struct {
    uint64_t w0;
    uint32_t ij;
} s2_ent2_t;

static int cmp_s2_ent1(const void *x, const void *y) {
    const s2_ent1_t *a = (const s2_ent1_t *)x, *b = (const s2_ent1_t *)y;
    int c = s192_cmp(a->syn, b->syn);
    if (c != 0) return c;
    return (a->idx > b->idx) - (a->idx < b->idx);
}

typedef struct {
    uint32_t n_P, n_base, r_chk, max_w, tamper;
    s192_t *p_syn;
    uint32_t *p_col;
    /* Indexed in MIRRORED order mpos = n_base - 1 - canon_pos! */
    s192_t *k_c0, *k_c1, *k_diff;
    uint32_t *k_col0, *k_col1, *K_pts_m;

    const uint64_t *G0_kept, *G1_kept;
    uint32_t n_kept, nw_kept;

    /* Sorted tables for binary search */
    s2_ent1_t *sort_P;
    s2_ent1_t *sort_K;
    s2_ent2_t *sort_PP;
    uint32_t n_PP;
    uint32_t pp_off[65537]; /* 16-bit prefix index for fast binary search on sort_PP! */
} s2_ctx_t;

typedef struct {
    uint64_t canon_words[W_LIM], lifts[W_LIM], accepted[W_LIM], harmful[W_LIM];
    uint64_t acc_none, acc_one_P, acc_two_P, acc_pair_K, acc_three_P, acc_one_P_and_pair_K;
    uint32_t least_acc_w, least_acc_cols[W_LIM];
    uint32_t least_base_w, least_base_pts[W_LIM];
} s2_stat_t;

static void sort32(uint32_t *a, uint32_t n) {
    for (uint32_t i = 1; i < n; i++) {
        uint32_t v = a[i], j = i;
        while (j > 0 && a[j - 1U] > v) { a[j] = a[j - 1U]; j--; }
        a[j] = v;
    }
}

static void s2_rec_base(s2_stat_t *st, const uint32_t *pts, uint32_t w) {
    uint32_t tmp[W_LIM];
    for (uint32_t i = 0; i < w; i++) tmp[i] = pts[i];
    sort32(tmp, w);
    if (st->least_base_w == 0 || w < st->least_base_w) {
        st->least_base_w = w; memcpy(st->least_base_pts, tmp, w * sizeof(uint32_t));
    } else if (w == st->least_base_w) {
        for (uint32_t i = 0; i < w; i++) {
            if (tmp[i] != st->least_base_pts[i]) {
                if (tmp[i] < st->least_base_pts[i]) memcpy(st->least_base_pts, tmp, w * sizeof(uint32_t));
                break;
            }
        }
    }
}

static void s2_rec_acc(const s2_ctx_t *C, s2_stat_t *st, const uint32_t *cols, uint32_t w, int kind) {
    uint32_t tmp[W_LIM];
    for (uint32_t i = 0; i < w; i++) tmp[i] = cols[i];
    sort32(tmp, w);
    int harm = 1;
    if (!C->tamper) {
        for (uint32_t r = 0; r < C->r_chk; r++) {
            const uint64_t *row = C->G0_kept + (size_t)r * C->nw_kept;
            int par = 0;
            for (uint32_t i = 0; i < w; i++) par ^= tbit(row, tmp[i]);
            if (par) fatal("Stage 2 lift failed raw G_0 check");
        }
        int g1nz = 0;
        for (uint32_t r = 0; r < C->n_P; r++) {
            const uint64_t *row = C->G1_kept + (size_t)r * C->nw_kept;
            int par = 0;
            for (uint32_t i = 0; i < w; i++) par ^= tbit(row, tmp[i]);
            if (par) { g1nz = 1; break; }
        }
        harm = g1nz;
    }
    st->accepted[w - 1U]++;
    if (harm) st->harmful[w - 1U]++;
    if (kind == 0) st->acc_none++;
    else if (kind == 1) st->acc_one_P++;
    else if (kind == 2) st->acc_two_P++;
    else if (kind == 3) st->acc_pair_K++;
    else if (kind == 4) st->acc_three_P++;
    else st->acc_one_P_and_pair_K++;

    if (st->least_acc_w == 0 || w < st->least_acc_w) {
        st->least_acc_w = w; memcpy(st->least_acc_cols, tmp, w * sizeof(uint32_t));
    } else if (w == st->least_acc_w) {
        for (uint32_t i = 0; i < w; i++) {
            if (tmp[i] != st->least_acc_cols[i]) {
                if (tmp[i] < st->least_acc_cols[i]) memcpy(st->least_acc_cols, tmp, w * sizeof(uint32_t));
                break;
            }
        }
    }
}

static void s2_merge(s2_stat_t *d, const s2_stat_t *s) {
    for (int i = 0; i < W_LIM; i++) {
        d->canon_words[i] += s->canon_words[i];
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
    if (s->least_base_w > 0) s2_rec_base(d, s->least_base_pts, s->least_base_w);
    if (s->least_acc_w > 0) {
        uint32_t w = s->least_acc_w;
        if (d->least_acc_w == 0 || w < d->least_acc_w) {
            d->least_acc_w = w; memcpy(d->least_acc_cols, s->least_acc_cols, w * sizeof(uint32_t));
        } else if (w == d->least_acc_w) {
            for (uint32_t i = 0; i < w; i++) {
                if (s->least_acc_cols[i] != d->least_acc_cols[i]) {
                    if (s->least_acc_cols[i] < d->least_acc_cols[i])
                        memcpy(d->least_acc_cols, s->least_acc_cols, w * sizeof(uint32_t));
                    break;
                }
            }
        }
    }
}

static void s2_build_sorted(s2_ctx_t *C, int need_pp) {
    C->sort_P = alloc_b(C->n_P * sizeof(s2_ent1_t));
    for (uint32_t i = 0; i < C->n_P; i++) C->sort_P[i] = (s2_ent1_t){C->p_syn[i], i};
    qsort(C->sort_P, C->n_P, sizeof(s2_ent1_t), cmp_s2_ent1);

    C->sort_K = alloc_b(C->n_base * sizeof(s2_ent1_t));
    for (uint32_t i = 0; i < C->n_base; i++) C->sort_K[i] = (s2_ent1_t){C->k_diff[i], i};
    qsort(C->sort_K, C->n_base, sizeof(s2_ent1_t), cmp_s2_ent1);

    C->sort_PP = NULL;
    C->n_PP = 0;
    if (need_pp && C->n_P >= 2U) {
        uint64_t npp = (uint64_t)C->n_P * (uint64_t)(C->n_P - 1U) / 2U;
        if (npp > 0x7FFFFFFFULL) fatal("too many P pairs");
        C->n_PP = (uint32_t)npp;
        s2_ent2_t *raw = alloc_b(C->n_PP * sizeof(s2_ent2_t));
        C->sort_PP = alloc_b(C->n_PP * sizeof(s2_ent2_t));
        memset(C->pp_off, 0, sizeof(C->pp_off));
        uint32_t pos = 0;
        for (uint32_t i = 0; i < C->n_P; i++) {
            uint64_t si = C->p_syn[i].a;
            for (uint32_t j = i + 1U; j < C->n_P; j++) {
                uint64_t w0 = si ^ C->p_syn[j].a;
                raw[pos++] = (s2_ent2_t){w0, (i << 16) | j};
                C->pp_off[(uint32_t)(w0 >> 48) + 1U]++;
            }
        }
        for (uint32_t b = 0; b < 65536U; b++) C->pp_off[b + 1U] += C->pp_off[b];
        uint32_t *cur = alloc_b(65536U * sizeof(uint32_t));
        memcpy(cur, C->pp_off, 65536U * sizeof(uint32_t));
        for (uint32_t i = 0; i < C->n_PP; i++) C->sort_PP[cur[(uint32_t)(raw[i].w0 >> 48)]++] = raw[i];
        free(cur);
        free(raw);
        /* Insertion sort inside each 16-bit prefix bucket (~42 items avg) */
        for (uint32_t b = 0; b < 65536U; b++) {
            uint32_t s = C->pp_off[b], e = C->pp_off[b + 1U];
            for (uint32_t i = s + 1U; i < e; i++) {
                s2_ent2_t v = C->sort_PP[i];
                uint32_t j = i;
                while (j > s && C->sort_PP[j - 1U].w0 > v.w0) { C->sort_PP[j] = C->sort_PP[j - 1U]; j--; }
                C->sort_PP[j] = v;
            }
        }
    }
}

static void s2_free_sorted(s2_ctx_t *C) {
    free(C->sort_P); free(C->sort_K); free(C->sort_PP);
}

static uint32_t bsearch_ent1(const s2_ent1_t *arr, uint32_t n, s192_t tgt) {
    uint32_t lo = 0, hi = n;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2U;
        if (s192_cmp(arr[mid].syn, tgt) < 0) lo = mid + 1U;
        else hi = mid;
    }
    return lo;
}

static uint32_t bsearch_pp(const s2_ctx_t *C, uint64_t w0, uint32_t *hi_out) {
    uint32_t b = (uint32_t)(w0 >> 48);
    uint32_t lo = C->pp_off[b], hi = C->pp_off[b + 1U];
    *hi_out = hi;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2U;
        if (C->sort_PP[mid].w0 < w0) lo = mid + 1U;
        else hi = mid;
    }
    return lo;
}

/* Independent counting-order 4-wide weight-7 lifter checking w1 (b) FIRST (different word & order from Engine 1!) */
static inline void s2_lift_w7_noslack(const s2_ctx_t *C, s2_stat_t *st, const uint32_t mp[7]) {
    st->canon_words[6]++;
    st->lifts[6] += 128ULL;
    if (st->least_base_w == 0 || st->least_base_w == 7U) {
        uint32_t pts[7];
        for (int i = 0; i < 7; i++) pts[i] = C->K_pts_m[mp[i]];
        s2_rec_base(st, pts, 7U);
    }
    /* Use w1 (field .b) when r_chk >= 128 (like our 130-check factory -> 64 full bits in .b!), else .a! */
    int use_b = (C->r_chk >= 128U) ? 1 : 0;
    uint64_t s, d0, d1, d2, d3, d4, d5, d6;
    if (use_b) {
        s = C->k_c0[mp[0]].b ^ C->k_c0[mp[1]].b ^ C->k_c0[mp[2]].b ^ C->k_c0[mp[3]].b
          ^ C->k_c0[mp[4]].b ^ C->k_c0[mp[5]].b ^ C->k_c0[mp[6]].b;
        d0 = C->k_diff[mp[0]].b; d1 = C->k_diff[mp[1]].b; d2 = C->k_diff[mp[2]].b; d3 = C->k_diff[mp[3]].b;
        d4 = C->k_diff[mp[4]].b; d5 = C->k_diff[mp[5]].b; d6 = C->k_diff[mp[6]].b;
    } else {
        s = C->k_c0[mp[0]].a ^ C->k_c0[mp[1]].a ^ C->k_c0[mp[2]].a ^ C->k_c0[mp[3]].a
          ^ C->k_c0[mp[4]].a ^ C->k_c0[mp[5]].a ^ C->k_c0[mp[6]].a;
        d0 = C->k_diff[mp[0]].a; d1 = C->k_diff[mp[1]].a; d2 = C->k_diff[mp[2]].a; d3 = C->k_diff[mp[3]].a;
        d4 = C->k_diff[mp[4]].a; d5 = C->k_diff[mp[5]].a; d6 = C->k_diff[mp[6]].a;
    }
    /* Precompute 16-entry table for bits 0..3 and 8-entry table for bits 4..6 (4+3 counting order!) */
    uint64_t lo16[16];
    lo16[0] = s; lo16[1] = s ^ d0; lo16[2] = s ^ d1; lo16[3] = lo16[1] ^ d1;
    for (int i = 0; i < 4; i++) lo16[i + 4] = lo16[i] ^ d2;
    for (int i = 0; i < 8; i++) lo16[i + 8] = lo16[i] ^ d3;
    uint64_t hi8[8];
    hi8[0] = 0ULL; hi8[1] = d4; hi8[2] = d5; hi8[3] = d4 ^ d5;
    for (int i = 0; i < 4; i++) hi8[i + 4] = hi8[i] ^ d6;

    for (uint32_t hi = 0; hi < 8U; hi++) {
        uint64_t hv = hi8[hi];
        for (uint32_t lo = 0; lo < 16U; lo += 4U) {
            uint64_t x0 = lo16[lo] ^ hv, x1 = lo16[lo + 1U] ^ hv;
            uint64_t x2 = lo16[lo + 2U] ^ hv, x3 = lo16[lo + 3U] ^ hv;
            if ((!x0) | (!x1) | (!x2) | (!x3)) {
                uint64_t xs[4] = {x0, x1, x2, x3};
                for (uint32_t q = 0; q < 4U; q++) {
                    if (xs[q] == 0ULL) {
                        uint32_t mask = (hi << 4) | (lo + q);
                        s192_t full = s192_zero();
                        uint32_t cols[7];
                        for (uint32_t i = 0; i < 7U; i++) {
                            if ((mask >> i) & 1U) { full = s192_xor(full, C->k_c1[mp[i]]); cols[i] = C->k_col1[mp[i]]; }
                            else { full = s192_xor(full, C->k_c0[mp[i]]); cols[i] = C->k_col0[mp[i]]; }
                        }
                        if (s192_zero_p(full)) s2_rec_acc(C, st, cols, 7U, 0);
                    }
                }
            }
        }
    }
}

static void s2_lift_general(const s2_ctx_t *C, s2_stat_t *st, const uint32_t *mp, uint32_t w) {
    if (w > C->max_w) return;
    uint32_t ms = C->max_w - w;
    if (ms > 3U) fatal("base word weight %u requires slack %u > 3", w, ms);
    if (w == 7U && ms == 0U) { s2_lift_w7_noslack(C, st, mp); return; }

    st->canon_words[w - 1U]++;
    st->lifts[w - 1U] += lifts_formula(C->n_P, C->n_base, w, ms);
    if (st->least_base_w == 0 || w <= st->least_base_w) {
        uint32_t pts[W_LIM];
        for (uint32_t i = 0; i < w; i++) pts[i] = C->K_pts_m[mp[i]];
        s2_rec_base(st, pts, w);
    }

    uint32_t n_masks = 1U << w;
    for (uint32_t mask = 0; mask < n_masks; mask++) {
        s192_t cur = s192_zero();
        uint32_t bcols[W_LIM];
        for (uint32_t i = 0; i < w; i++) {
            if ((mask >> i) & 1U) { cur = s192_xor(cur, C->k_c1[mp[i]]); bcols[i] = C->k_col1[mp[i]]; }
            else { cur = s192_xor(cur, C->k_c0[mp[i]]); bcols[i] = C->k_col0[mp[i]]; }
        }
        /* Slack 0 */
        if (s192_zero_p(cur)) s2_rec_acc(C, st, bcols, w, 0);

        /* Slack 1: binary search sort_P */
        if (ms >= 1U) {
            uint32_t lo = bsearch_ent1(C->sort_P, C->n_P, cur);
            while (lo < C->n_P && s192_cmp(C->sort_P[lo].syn, cur) == 0) {
                uint32_t cols[W_LIM + 3];
                memcpy(cols, bcols, w * sizeof(uint32_t));
                cols[w] = C->p_col[C->sort_P[lo].idx];
                s2_rec_acc(C, st, cols, w + 1U, 1);
                lo++;
            }
        }

        /* Slack 2: binary search sort_PP and sort_K */
        if (ms >= 2U) {
            if (C->sort_PP) {
                uint32_t hi = 0, lo = bsearch_pp(C, cur.a, &hi);
                while (lo < hi && C->sort_PP[lo].w0 == cur.a) {
                    uint32_t pi = C->sort_PP[lo].ij >> 16, pj = C->sort_PP[lo].ij & 0xFFFFU;
                    if (s192_cmp(s192_xor(C->p_syn[pi], C->p_syn[pj]), cur) == 0) {
                        uint32_t cols[W_LIM + 3];
                        memcpy(cols, bcols, w * sizeof(uint32_t));
                        cols[w] = C->p_col[pi]; cols[w + 1U] = C->p_col[pj];
                        s2_rec_acc(C, st, cols, w + 2U, 2);
                    }
                    lo++;
                }
            }
            {
                uint32_t lo = bsearch_ent1(C->sort_K, C->n_base, cur);
                while (lo < C->n_base && s192_cmp(C->sort_K[lo].syn, cur) == 0) {
                    uint32_t kp = C->sort_K[lo].idx;
                    int in_u = 0;
                    for (uint32_t i = 0; i < w; i++) if (mp[i] == kp) { in_u = 1; break; }
                    if (!in_u) {
                        uint32_t cols[W_LIM + 3];
                        memcpy(cols, bcols, w * sizeof(uint32_t));
                        cols[w] = C->k_col0[kp]; cols[w + 1U] = C->k_col1[kp];
                        s2_rec_acc(C, st, cols, w + 2U, 3);
                    }
                    lo++;
                }
            }
        }

        /* Slack 3 */
        if (ms >= 3U) {
            for (uint32_t p0 = 0; p0 < C->n_P; p0++) {
                s192_t rem = s192_xor(cur, C->p_syn[p0]);
                if (C->sort_PP) {
                    uint32_t hi = 0, lo = bsearch_pp(C, rem.a, &hi);
                    while (lo < hi && C->sort_PP[lo].w0 == rem.a) {
                        uint32_t p1 = C->sort_PP[lo].ij >> 16, p2 = C->sort_PP[lo].ij & 0xFFFFU;
                        if (p0 < p1 && s192_cmp(s192_xor(C->p_syn[p1], C->p_syn[p2]), rem) == 0) {
                            uint32_t cols[W_LIM + 3];
                            memcpy(cols, bcols, w * sizeof(uint32_t));
                            cols[w] = C->p_col[p0]; cols[w + 1U] = C->p_col[p1]; cols[w + 2U] = C->p_col[p2];
                            s2_rec_acc(C, st, cols, w + 3U, 4);
                        }
                        lo++;
                    }
                }
                {
                    uint32_t lo = bsearch_ent1(C->sort_K, C->n_base, rem);
                    while (lo < C->n_base && s192_cmp(C->sort_K[lo].syn, rem) == 0) {
                        uint32_t kp = C->sort_K[lo].idx;
                        int in_u = 0;
                        for (uint32_t i = 0; i < w; i++) if (mp[i] == kp) { in_u = 1; break; }
                        if (!in_u) {
                            uint32_t cols[W_LIM + 3];
                            memcpy(cols, bcols, w * sizeof(uint32_t));
                            cols[w] = C->p_col[p0]; cols[w + 1U] = C->k_col0[kp]; cols[w + 2U] = C->k_col1[kp];
                            s2_rec_acc(C, st, cols, w + 3U, 5);
                        }
                        lo++;
                    }
                }
            }
        }
    }
}

/* ------------------------------------------------------------------------------------ Stage 1 Weights 1..4 (Open-Addressing Hash Tables) */

typedef struct {
    uint64_t syn;
    uint32_t val; /* NO_IDX if empty */
} htab_slot_t;

static void search_w1_to_w4_hash(const uint64_t *syn_m, uint32_t nK, const uint8_t *is_anc_m,
                                 uint32_t W, const s2_ctx_t *S2, s2_stat_t *st, uint64_t all_cnt[4]) {
    /* In mirrored order, a set S is canonical iff max(S) is an anchor (is_anc_m[max(S)] == 1)! */
    memset(all_cnt, 0, 4 * sizeof(uint64_t));
    for (uint32_t i = 0; i < nK; i++) {
        if (syn_m[i] == 0ULL) {
            all_cnt[0]++;
            if (is_anc_m[i]) { uint32_t p[1] = {i}; s2_lift_general(S2, st, p, 1U); }
        }
    }
    if (W < 2U) return;

    /* Hash table of singles */
    uint32_t ssz = 16;
    while (ssz < nK * 4U) ssz <<= 1;
    uint32_t smask = ssz - 1U;
    htab_slot_t *sh = alloc_b(ssz * sizeof(htab_slot_t));
    for (uint32_t i = 0; i < ssz; i++) sh[i].val = NO_IDX;
    for (uint32_t i = 0; i < nK; i++) {
        uint64_t s = syn_m[i];
        uint32_t h = (uint32_t)hash64(s) & smask;
        while (sh[h].val != NO_IDX) {
            if (sh[h].syn == s) {
                all_cnt[1]++;
                if (is_anc_m[i]) { uint32_t p[2] = {sh[h].val, i}; s2_lift_general(S2, st, p, 2U); }
            }
            h = (h + 1U) & smask;
        }
        sh[h] = (htab_slot_t){s, i};
    }
    if (W < 3U) { free(sh); return; }

    /* Weight 3: for i < j, look up syn_m[i]^syn_m[j] in sh for k > j */
    for (uint32_t i = 0; i < nK; i++) {
        uint64_t si = syn_m[i];
        for (uint32_t j = i + 1U; j < nK; j++) {
            uint64_t tgt = si ^ syn_m[j];
            uint32_t h = (uint32_t)hash64(tgt) & smask;
            while (sh[h].val != NO_IDX) {
                if (sh[h].syn == tgt && sh[h].val > j) {
                    uint32_t k = sh[h].val;
                    all_cnt[2]++;
                    if (is_anc_m[k]) { uint32_t p[3] = {i, j, k}; s2_lift_general(S2, st, p, 3U); }
                }
                h = (h + 1U) & smask;
            }
        }
    }
    free(sh);
    if (W < 4U) return;

    /* Weight 4: open-addressing hash table of pairs (i < j), inserting in increasing j order so matches have j1 < i2! */
    uint64_t np = (uint64_t)nK * (uint64_t)(nK - 1U) / 2U;
    uint32_t psz = 16;
    while ((uint64_t)psz < np * 2U + 16U) psz <<= 1;
    uint32_t pmask = psz - 1U;
    htab_slot_t *ph = alloc_b(psz * sizeof(htab_slot_t));
    for (uint32_t i = 0; i < psz; i++) ph[i].val = NO_IDX;
    /* Insert pairs (i1 < j1) in increasing order of j1; before inserting j1=a, query all (a < j2) -> guarantees j1 < a = i2! */
    for (uint32_t a = 0; a < nK; a++) {
        /* First query all pairs (a, j2) with j2 > a against pairs already in ph (which all have j1 < a!) */
        uint64_t sa = syn_m[a];
        for (uint32_t j2 = a + 1U; j2 < nK; j2++) {
            uint64_t tgt = sa ^ syn_m[j2];
            uint32_t h = (uint32_t)hash64(tgt) & pmask;
            while (ph[h].val != NO_IDX) {
                if (ph[h].syn == tgt) {
                    uint32_t i1 = ph[h].val >> 16, j1 = ph[h].val & 0xFFFFU;
                    all_cnt[3]++;
                    if (is_anc_m[j2]) { uint32_t p[4] = {i1, j1, a, j2}; s2_lift_general(S2, st, p, 4U); }
                }
                h = (h + 1U) & pmask;
            }
        }
        /* Now insert all pairs (i1, a) with i1 < a */
        for (uint32_t i1 = 0; i1 < a; i1++) {
            uint64_t s = syn_m[i1] ^ sa;
            uint32_t h = (uint32_t)hash64(s) & pmask;
            while (ph[h].val != NO_IDX) h = (h + 1U) & pmask;
            ph[h] = (htab_slot_t){s, (i1 << 16) | a};
        }
    }
    free(ph);
}

/* ------------------------------------------------------------------------------------ Stage 1 Weights 5..7 (Mirrored Flat Sorted Arrays + min_t3_lo) */

typedef struct {
    uint32_t nK, r_D, W, t_sz;
    uint32_t pass_bits, n_passes, idx_bits, n_idx, idx_mask;
    const uint64_t *syn_m;
    uint32_t *sbeta, *sidx;
    uint32_t *anchors_m;
    uint32_t n_anchors;
    const uint8_t *is_anc_m;

    /* Pre-bucketed singles and pairs (pj ASCENDING inside each bucket, so we stop at pj >= thr!) */
    uint32_t *sstart;
    uint16_t *scol;
    uint32_t *bstart;
    uint16_t *pi_arr, *pj_arr;
    uint32_t *pidx_arr;

    const s2_ctx_t *S2;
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
    uint32_t nK = M->nK, n_idx = M->n_idx, idx_mask = M->idx_mask;
    const uint64_t *syn = M->syn_m;
    const uint32_t *sbeta = M->sbeta, *sidx = M->sidx;
    const uint32_t *bstart = M->bstart;
    const uint16_t *pi = M->pi_arr, *pj = M->pj_arr;
    const uint32_t *pidx = M->pidx_arr;

    /* Flat counting-sorted table arrays (ZERO linked lists!) */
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
            /* Pairs (t1 < t2) in pass, sorted by t2 ascending (already ascending in bucket!) */
            uint32_t bs = bstart[pass], be = bstart[pass + 1U];
            for (uint32_t idx = bs; idx < be; idx++) {
                uint32_t t1 = pi[idx], t2 = pj[idx];
                uint32_t key = pidx[idx];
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
            /* Build prefix offsets ONLY over touched keys! */
            uint32_t pos = 0;
            for (uint32_t i = 0; i < n_touched; i++) {
                uint32_t k = touched[i];
                off[k] = pos;
                pos += cnt[k];
                cnt[k] = 0U; /* reuse as cursor */
            }
            /* Scatter into flat sorted array (preserving ascending t2 order within each key!) */
            for (uint32_t i = 0; i < n_raw; i++) {
                uint32_t k = raw_key[i];
                sorted[off[k] + cnt[k]++] = raw_val[i];
            }
            W->table_items += n_raw;

            /* Weight 5 (W == 5): mirrored queries (q0 < q1 < anchor) with t2 < q0 */
            for (uint32_t a = 0; a < M->n_anchors; a++) {
                uint32_t anc = M->anchors_m[a];
                uint32_t blk = pass ^ sbeta[anc];
                uint32_t bs2 = bstart[blk], be2 = bstart[blk + 1U];
                uint32_t ka = sidx[anc];
                uint64_t sa = syn[anc];
                for (uint32_t idx = bs2; idx < be2 && pj[idx] < (uint16_t)anc; idx++) {
                    W->queries[2]++;
                    uint32_t q0 = pi[idx], q1 = pj[idx];
                    uint32_t key = (ka ^ pidx[idx]) & idx_mask;
                    if (min_t3_lo[key] <= (uint8_t)(q0 >> 5)) {
                        uint64_t qsyn = sa ^ syn[q0] ^ syn[q1];
                        uint32_t s = off[key], e = s + cnt[key];
                        for (uint32_t u = s; u < e; u++) {
                            uint64_t td = sorted[u];
                            uint32_t t2 = (uint32_t)((td >> 16) & 0xFFFFU);
                            if (t2 >= q0) break;
                            uint32_t t1 = (uint32_t)(td & 0xFFFFU);
                            if ((syn[t1] ^ syn[t2]) == qsyn) {
                                uint32_t mp[5] = {t1, t2, q0, q1, anc};
                                s2_lift_general(M->S2, &W->s2, mp, 5U);
                            }
                        }
                    }
                }
            }
        } else {
            /* t_sz == 3: Enumerate triples (t1 < t2 < t3) in ASCENDING t3 order! */
            for (uint32_t t3 = 0; t3 < nK; t3++) {
                uint32_t blk = pass ^ sbeta[t3];
                uint32_t bs = bstart[blk], be = bstart[blk + 1U];
                uint32_t k3 = sidx[t3];
                uint8_t lo_v = (uint8_t)(t3 >> 5);
                for (uint32_t idx = bs; idx < be && pj[idx] < (uint16_t)t3; idx++) {
                    uint32_t key = (k3 ^ pidx[idx]) & idx_mask;
                    if (cnt[key] == 0U) {
                        if (n_touched == touched_cap) { touched_cap *= 2U; touched = realloc(touched, touched_cap * sizeof(uint32_t)); if (!touched) fatal("oom"); }
                        touched[n_touched++] = key;
                        min_t3_lo[key] = lo_v; /* first t3 is minimum since t3 increases! */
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
            /* Counting sort into contiguous sorted[] preserving ascending t3 order per key! */
            uint32_t pos = 0;
            for (uint32_t i = 0; i < n_touched; i++) {
                uint32_t k = touched[i];
                off[k] = pos;
                pos += cnt[k];
                cnt[k] = 0U;
            }
            for (uint32_t i = 0; i < n_raw; i++) {
                uint32_t k = raw_key[i];
                sorted[off[k] + cnt[k]++] = raw_val[i];
            }
            W->table_items += n_raw;

            /* Weight 5 (|Q| = 1): mirrored (q0 < anc) via single-column pass buckets */
            for (uint32_t a = 0; a < M->n_anchors; a++) {
                uint32_t anc = M->anchors_m[a];
                uint32_t need_b = pass ^ sbeta[anc];
                uint32_t ss = M->sstart[need_b], se = M->sstart[need_b + 1U];
                if (ss == se) continue;
                uint32_t ka = sidx[anc];
                uint64_t sa = syn[anc];
                for (uint32_t u = ss; u < se; u++) {
                    uint32_t q0 = M->scol[u];
                    if (q0 >= anc) continue;
                    W->queries[1]++;
                    uint32_t key = (ka ^ sidx[q0]) & idx_mask;
                    if (min_t3_lo[key] <= (uint8_t)(q0 >> 5)) {
                        uint64_t qsyn = sa ^ syn[q0];
                        uint32_t s = off[key], e = s + cnt[key];
                        for (uint32_t v = s; v < e; v++) {
                            uint64_t td = sorted[v];
                            uint32_t t3 = (uint32_t)(td >> 32);
                            if (t3 >= q0) break;
                            uint32_t t1 = (uint32_t)(td & 0xFFFFU), t2 = (uint32_t)((td >> 16) & 0xFFFFU);
                            if ((syn[t1] ^ syn[t2] ^ syn[t3]) == qsyn) {
                                uint32_t mp[5] = {t1, t2, t3, q0, anc};
                                s2_lift_general(M->S2, &W->s2, mp, 5U);
                            }
                        }
                    }
                }
            }

            /* Weight 6 (|Q| = 2): mirrored anchor-ending triples (q0 < q1 < anc) via pair buckets */
            for (uint32_t a = 0; a < M->n_anchors; a++) {
                uint32_t anc = M->anchors_m[a];
                uint32_t blk = pass ^ sbeta[anc];
                uint32_t bs = bstart[blk], be = bstart[blk + 1U];
                uint32_t ka = sidx[anc];
                uint64_t sa = syn[anc];
                for (uint32_t idx = bs; idx < be && pj[idx] < (uint16_t)anc; idx++) {
                    W->queries[2]++;
                    uint32_t q0 = pi[idx];
                    uint32_t key = (ka ^ pidx[idx]) & idx_mask;
                    if (min_t3_lo[key] <= (uint8_t)(q0 >> 5)) {
                        uint32_t q1 = pj[idx];
                        uint64_t qsyn = sa ^ syn[q0] ^ syn[q1];
                        uint32_t s = off[key], e = s + cnt[key];
                        for (uint32_t v = s; v < e; v++) {
                            uint64_t td = sorted[v];
                            uint32_t t3 = (uint32_t)(td >> 32);
                            if (t3 >= q0) break;
                            uint32_t t1 = (uint32_t)(td & 0xFFFFU), t2 = (uint32_t)((td >> 16) & 0xFFFFU);
                            if ((syn[t1] ^ syn[t2] ^ syn[t3]) == qsyn) {
                                uint32_t mp[6] = {t1, t2, t3, q0, q1, anc};
                                s2_lift_general(M->S2, &W->s2, mp, 6U);
                            }
                        }
                    }
                }
            }

            /* Weight 7 (|Q| = 3): mirrored (q0 < q1 < q2 < anc) via pre-bucketed pairs (q0, q1) with q1 < q2 < anc! */
            if (M->W >= 7U) {
                for (uint32_t a = 0; a < M->n_anchors; a++) {
                    uint32_t anc = M->anchors_m[a];
                    uint32_t ba = pass ^ sbeta[anc], ka = sidx[anc];
                    uint64_t sa = syn[anc];
                    for (uint32_t q2 = 0; q2 < anc; q2++) {
                        uint32_t blk = ba ^ sbeta[q2];
                        uint32_t bs = bstart[blk], be = bstart[blk + 1U];
                        uint32_t k2a = ka ^ sidx[q2];
                        uint64_t s2a = sa ^ syn[q2];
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
                                uint64_t qsyn = s2a ^ syn[q0] ^ syn[q1];
                                uint32_t s = off[key], e = s + cnt[key];
                                for (uint32_t u = s; u < e; u++) {
                                    uint64_t td = sorted[u];
                                    uint32_t t3 = (uint32_t)(td >> 32);
                                    if (t3 >= q0) break;
                                    uint32_t t1 = (uint32_t)(td & 0xFFFFU), t2 = (uint32_t)((td >> 16) & 0xFFFFU);
                                    if ((syn[t1] ^ syn[t2] ^ syn[t3]) == qsyn) {
                                        uint32_t mp[7] = {t1, t2, t3, q0, q1, q2, anc};
                                        s2_lift_w7_noslack(M->S2, &W->s2, mp);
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

/* ------------------------------------------------------------------------------------ Deterministic Invertible GF(2) Scrambler */

static void build_invertible_scramble(uint32_t delta, uint64_t mat[64]) {
    uint64_t mask = (delta == 64U) ? ~0ULL : ((1ULL << delta) - 1ULL);
    uint64_t rng = 0x5A17C0DE2026ULL;
    for (;;) {
        uint64_t piv[64] = {0};
        uint32_t rk = 0;
        for (uint32_t r = 0; r < delta; r++) {
            rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
            uint64_t v = rng & mask;
            mat[r] = v;
            uint64_t u = v;
            for (int b = (int)delta - 1; b >= 0; b--) {
                if ((u >> (uint32_t)b) & 1ULL) {
                    if (piv[b]) u ^= piv[b];
                    else { piv[b] = u; rk++; break; }
                }
            }
        }
        if (rk == delta) return;
    }
}

static inline uint64_t apply_scramble(const uint64_t mat[64], uint32_t delta, uint64_t x) {
    uint64_t y = 0;
    for (uint32_t r = 0; r < delta; r++) {
        if (__builtin_parityll(mat[r] & x)) y |= 1ULL << r;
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
        else fatal("unknown option '%s'", argv[i]);
    }
    if (!design_path) fatal("missing --design");
    if (max_weight < 4 || max_weight > W_LIM) fatal("--max-weight must be 4..7");
    if (nt < 1 || nt > MAX_THR) fatal("--threads out of range");
    if (tamper_w4 && tamper_w7) fatal("cannot combine --tamper-w4 and --tamper-w7");

    int tslack_id = 0, tslack_wt = 0;
    if (strcmp(tamper_slack_str, "none") == 0) { tslack_id = 0; tslack_wt = 0; }
    else if (strcmp(tamper_slack_str, "P") == 0) { tslack_id = 1; tslack_wt = 1; }
    else if (strcmp(tamper_slack_str, "PP") == 0) { tslack_id = 2; tslack_wt = 2; }
    else if (strcmp(tamper_slack_str, "K") == 0) { tslack_id = 3; tslack_wt = 2; }
    else if (strcmp(tamper_slack_str, "PPP") == 0) { tslack_id = 4; tslack_wt = 3; }
    else if (strcmp(tamper_slack_str, "PK") == 0) { tslack_id = 5; tslack_wt = 3; }
    else fatal("bad --tamper-slack '%s'", tamper_slack_str);
    if (tamper_w7 && tslack_id != 0) fatal("--tamper-w7 requires --tamper-slack none");

    double t_start = wall_sec();
    spec_t S = load_spec(design_path);
    uint32_t N = 1U << (uint32_t)S.L;
    uint32_t n_parent = 2U * N;
    uint32_t k = S.n_P;
    if (S.n_Q != 0U || S.s != 0) fatal("two-stage mode requires s = 0");
    uint32_t n_kept = n_parent - k;

    /* 1. Build parent W in DESCENDING monomial order; reverse-order RREF from last puncture down to first */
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
    /* Put B rows first, then A rows (different row ordering from Engine 1!) */
    for (uint32_t i = 0; i < dim_B; i++) {
        uint64_t *row = Wmat + (size_t)i * nw_par;
        for (uint32_t x = 0; x < N; x++) if ((x & mons_B[i]) == mons_B[i]) sbit(row, N + x);
    }
    for (uint32_t i = 0; i < dim_A; i++) {
        uint64_t *row = Wmat + (size_t)(dim_B + i) * nw_par;
        for (uint32_t x = 0; x < N; x++) if ((x & mons_A[i]) == mons_A[i]) { sbit(row, x); sbit(row, N + x); }
    }

    uint32_t *punc = alloc_b(k * sizeof(uint32_t));
    uint8_t *is_punc = zalloc(n_parent, 1);
    for (uint32_t i = 0; i < k; i++) { punc[i] = (uint32_t)S.h[i] * N + S.P[i]; is_punc[punc[i]] = 1; }

    /* Reverse-order RREF: place G_1 in the TOP k rows [0..k-1] by pivoting from bottom up for i = k-1 down to 0! */
    uint32_t bot = N_rows;
    for (uint32_t ii = k; ii > 0U; ii--) {
        uint32_t i = ii - 1U, col = punc[i];
        uint32_t p = bot;
        while (p > 0U && !tbit(Wmat + (size_t)(p - 1U) * nw_par, col)) p--;
        if (p == 0U) fatal("puncture %u not independent in W", i);
        p--;
        bot--;
        if (p != bot) {
            for (uint32_t w = 0; w < nw_par; w++) {
                uint64_t tmp = Wmat[(size_t)bot * nw_par + w];
                Wmat[(size_t)bot * nw_par + w] = Wmat[(size_t)p * nw_par + w];
                Wmat[(size_t)p * nw_par + w] = tmp;
            }
        }
        for (uint32_t r = 0; r < N_rows; r++) {
            if (r != bot && tbit(Wmat + (size_t)r * nw_par, col))
                vxor(Wmat + (size_t)r * nw_par, Wmat + (size_t)bot * nw_par, nw_par);
        }
    }
    /* Now rows [0..r_chk-1] are G_0 (zero on all punc), rows [r_chk..N_rows-1] are G_1 (I_k on punc[0..k-1])! */
    uint32_t r_chk = N_rows - k;
    if (r_chk > 192U) fatal("r_chk > 192");
    int g1_g0_ok = 1;
    for (uint32_t r = 0; r < r_chk; r++)
        for (uint32_t i = 0; i < k; i++)
            if (tbit(Wmat + (size_t)r * nw_par, punc[i]) != 0) g1_g0_ok = 0;
    for (uint32_t i = 0; i < k; i++)
        for (uint32_t j = 0; j < k; j++)
            if (tbit(Wmat + (size_t)(r_chk + i) * nw_par, punc[j]) != (i == j ? 1 : 0)) g1_g0_ok = 0;
    if (!g1_g0_ok) fatal("G1=I / G0=0 check failed");

    uint32_t *kept_of_par = alloc_b(n_parent * sizeof(uint32_t));
    uint32_t *par_of_kept = alloc_b(n_kept * sizeof(uint32_t));
    uint32_t kc = 0;
    for (uint32_t c = 0; c < n_parent; c++) {
        if (!is_punc[c]) { kept_of_par[c] = kc; par_of_kept[kc] = c; kc++; }
        else kept_of_par[c] = NO_IDX;
    }
    uint32_t nw_kept = (n_kept + 63U) / 64U;
    uint64_t *Gall_kept = zalloc((size_t)N_rows * nw_kept, sizeof(uint64_t));
    for (uint32_t r = 0; r < N_rows; r++)
        for (uint32_t j = 0; j < n_kept; j++)
            if (tbit(Wmat + (size_t)r * nw_par, par_of_kept[j])) sbit(Gall_kept + (size_t)r * nw_kept, j);
    const uint64_t *G0_kept = Gall_kept;
    const uint64_t *G1_kept = Gall_kept + (size_t)r_chk * nw_kept;
    free(Wmat);

    /* 2. Base code D via POINT-EVALUATION basis reduction (ZERO row elimination on A!) */
    uint32_t nw_A = (dim_A + 63U) / 64U;
    uint64_t *pt_basis = zalloc((size_t)dim_A * nw_A, sizeof(uint64_t));
    int32_t *has_piv = alloc_b(dim_A * sizeof(int32_t));
    for (uint32_t b = 0; b < dim_A; b++) has_piv[b] = 0;
    uint64_t *ev = alloc_b(nw_A * sizeof(uint64_t));
    uint32_t rank_A_on_P = 0;
    for (uint32_t i = 0; i < k; i++) {
        uint32_t x = S.P[i];
        memset(ev, 0, nw_A * sizeof(uint64_t));
        for (uint32_t m = 0; m < dim_A; m++) if ((x & mons_A[m]) == mons_A[m]) sbit(ev, m);
        /* Reduce against existing lowest-bit pivots */
        int found = -1;
        for (uint32_t w = 0; w < nw_A; w++) {
            while (ev[w]) {
                uint32_t lb = (uint32_t)__builtin_ctzll(ev[w]);
                uint32_t bit = (w << 6) + lb;
                if (has_piv[bit]) vxor(ev, pt_basis + (size_t)bit * nw_A, nw_A);
                else { found = (int)bit; goto got_piv; }
            }
        }
    got_piv:
        if (found >= 0) {
            has_piv[found] = 1;
            memcpy(pt_basis + (size_t)found * nw_A, ev, nw_A * sizeof(uint64_t));
            rank_A_on_P++;
        }
    }
    if (rank_A_on_P != k) fatal("H1 violated: rank(A|_P) = %u != |P| = %u", rank_A_on_P, k);
    uint32_t delta = dim_A - k;
    if (delta == 0U || delta > 64U) fatal("delta=%u out of range [1, 64]", delta);

    /* Back-reduce pt_basis so every pivot row has 0 at every other pivot bit! */
    for (int b = (int)dim_A - 1; b >= 0; b--) {
        if (!has_piv[b]) continue;
        for (int p = 0; p < b; p++) {
            if (has_piv[p] && tbit(pt_basis + (size_t)p * nw_A, (size_t)b))
                vxor(pt_basis + (size_t)p * nw_A, pt_basis + (size_t)b * nw_A, nw_A);
        }
    }
    uint32_t free_bits[64], nf = 0;
    for (uint32_t b = 0; b < dim_A; b++) if (!has_piv[b]) free_bits[nf++] = b;
    if (nf != delta) fatal("free bit count mismatch");

    /* Extract delta rows of A_0 on all N points from the point-evaluation residue! */
    uint32_t nw_N = (N + 63U) / 64U;
    uint64_t *A0_rows = zalloc((size_t)delta * nw_N, sizeof(uint64_t));
    uint64_t *raw_syn_pt = zalloc(N, sizeof(uint64_t));
    for (uint32_t x = 0; x < N; x++) {
        memset(ev, 0, nw_A * sizeof(uint64_t));
        for (uint32_t m = 0; m < dim_A; m++) if ((x & mons_A[m]) == mons_A[m]) sbit(ev, m);
        for (uint32_t w = 0; w < nw_A; w++) {
            uint64_t tmp = ev[w];
            while (tmp) {
                uint32_t lb = (uint32_t)__builtin_ctzll(tmp);
                uint32_t bit = (w << 6) + lb;
                tmp &= tmp - 1ULL;
                if (has_piv[bit]) {
                    vxor(ev, pt_basis + (size_t)bit * nw_A, nw_A);
                    /* bits strictly above lb in word w may have changed */
                    tmp = ev[w] & ((lb == 63U) ? 0ULL : (~((1ULL << (lb + 1U)) - 1ULL)));
                }
            }
        }
        uint64_t sy = 0;
        for (uint32_t j = 0; j < delta; j++) {
            if (tbit(ev, free_bits[j])) {
                sy |= 1ULL << j;
                sbit(A0_rows + (size_t)j * nw_N, x);
            }
        }
        raw_syn_pt[x] = sy;
    }
    free(ev); free(has_piv); free(pt_basis);

    /* Verify A_0 vanishes on all of P, and every folded check (h | h) lies in rowspace(G_0) */
    uint8_t *in_P = zalloc(N, 1);
    int32_t *h_of_pt = alloc_b(N * sizeof(int32_t));
    for (uint32_t x = 0; x < N; x++) h_of_pt[x] = -1;
    for (uint32_t i = 0; i < k; i++) {
        in_P[S.P[i]] = 1; h_of_pt[S.P[i]] = (int32_t)S.h[i];
        if (raw_syn_pt[S.P[i]] != 0ULL) fatal("A_0 nonzero on P[%u]", i);
    }
    uint32_t n_base = N - k;

    rbasis_t G0_rb = rbasis_init(n_kept, r_chk);
    for (uint32_t r = 0; r < r_chk; r++) rbasis_insert(&G0_rb, G0_kept + (size_t)r * nw_kept);
    if (G0_rb.rank != r_chk) fatal("G0 rank mismatch");
    int fold_ok = 1;
    uint64_t *fvec = alloc_b(nw_kept * sizeof(uint64_t));
    for (uint32_t r = 0; r < delta; r++) {
        memset(fvec, 0, nw_kept * sizeof(uint64_t));
        const uint64_t *hrow = A0_rows + (size_t)r * nw_N;
        for (uint32_t x = 0; x < N; x++) {
            if (!tbit(hrow, x)) continue;
            if (kept_of_par[x] != NO_IDX) sbit(fvec, kept_of_par[x]);
            if (kept_of_par[N + x] != NO_IDX) sbit(fvec, kept_of_par[N + x]);
        }
        if (!rbasis_member(&G0_rb, fvec)) fold_ok = 0;
    }
    free(fvec);
    if (!fold_ok) fatal("folded checks not in rowspace(G_0)");

    /* 3. Slack-column injectivity via highest-bit rbasis */
    uint32_t nw_b = (dim_B + 63U) / 64U, nw_s = (r_chk + 63U) / 64U, nw_j = (dim_B + r_chk + 63U) / 64U;
    uint64_t *mb = zalloc((size_t)N * nw_b, sizeof(uint64_t));
    uint64_t *ms = zalloc((size_t)N * nw_s, sizeof(uint64_t));
    uint64_t *mj = zalloc((size_t)N * nw_j, sizeof(uint64_t));
    for (uint32_t x = 0; x < N; x++) {
        for (uint32_t i = 0; i < dim_B; i++)
            if ((x & mons_B[i]) == mons_B[i]) { sbit(mb + (size_t)x * nw_b, i); sbit(mj + (size_t)x * nw_j, i); }
        uint32_t c0 = kept_of_par[x], c1 = kept_of_par[N + x];
        for (uint32_t r = 0; r < r_chk; r++) {
            const uint64_t *row = G0_kept + (size_t)r * nw_kept;
            int bit = in_P[x] ? tbit(row, c0 != NO_IDX ? c0 : c1) : (tbit(row, c0) ^ tbit(row, c1));
            if (bit) { sbit(ms + (size_t)x * nw_s, r); sbit(mj + (size_t)x * nw_j, dim_B + r); }
        }
    }
    uint32_t rk_b = rank_via_rbasis(mb, N, dim_B);
    uint32_t rk_s = rank_via_rbasis(ms, N, r_chk);
    uint32_t rk_j = rank_via_rbasis(mj, N, dim_B + r_chk);
    free(mb); free(ms); free(mj);
    int slk_inj = (rk_b == dim_B && rk_s == dim_B && rk_j == dim_B) ? 1 : 0;
    if (!slk_inj) fatal("slack-column injectivity failed");

    /* 4. Symmetry group verification + union-find orbits + plain list closure */
    int aut_ver = 0;
    uint32_t aut_ord = 1, max_ko = 1, n_ko = n_kept, max_bo = 1, n_bo = n_base;
    uint32_t *K_pts_canon = alloc_b(n_base * sizeof(uint32_t));
    uint8_t *is_anc_canon = zalloc(n_base, 1);

    if (S.aut_declared) {
        rbasis_t Gall_rb = rbasis_init(n_kept, N_rows);
        for (uint32_t r = 0; r < N_rows; r++) rbasis_insert(&Gall_rb, Gall_kept + (size_t)r * nw_kept);
        rbasis_t A0_rb = rbasis_init(N, delta);
        for (uint32_t r = 0; r < delta; r++) rbasis_insert(&A0_rb, A0_rows + (size_t)r * nw_N);

        uint32_t mask_lo = (1U << (uint32_t)S.aut_field_bits) - 1U;
        uint32_t gens[2][1U << 15];
        int ng = 0;
        if (S.aut_mul_g != 1U) {
            for (uint32_t x = 0; x < N; x++) gens[ng][x] = (x & ~mask_lo) | fmul(x & mask_lo, S.aut_mul_g, S.aut_field_bits, S.gf_poly);
            ng++;
        }
        if (S.aut_frobenius) {
            for (uint32_t x = 0; x < N; x++) {
                uint32_t lo = x & mask_lo;
                gens[ng][x] = (x & ~mask_lo) | fmul(lo, lo, S.aut_field_bits, S.gf_poly);
            }
            ng++;
        }
        uint64_t *tk = alloc_b(nw_kept * sizeof(uint64_t));
        uint64_t *tn = alloc_b(nw_N * sizeof(uint64_t));
        for (int gi = 0; gi < ng; gi++) {
            for (uint32_t x = 0; x < N; x++) {
                uint32_t y = gens[gi][x];
                if (in_P[x] != in_P[y] || h_of_pt[x] != h_of_pt[y]) fatal("gen %d breaks (P,h)", gi);
            }
            for (uint32_t r = 0; r < r_chk; r++) {
                memset(tk, 0, nw_kept * sizeof(uint64_t));
                const uint64_t *row = G0_kept + (size_t)r * nw_kept;
                for (uint32_t j = 0; j < n_kept; j++) if (tbit(row, j)) {
                    uint32_t pc = par_of_kept[j]; sbit(tk, kept_of_par[(pc / N) * N + gens[gi][pc % N]]);
                }
                if (!rbasis_member(&G0_rb, tk)) fatal("gen %d breaks G0", gi);
            }
            for (uint32_t r = 0; r < N_rows; r++) {
                memset(tk, 0, nw_kept * sizeof(uint64_t));
                const uint64_t *row = Gall_kept + (size_t)r * nw_kept;
                for (uint32_t j = 0; j < n_kept; j++) if (tbit(row, j)) {
                    uint32_t pc = par_of_kept[j]; sbit(tk, kept_of_par[(pc / N) * N + gens[gi][pc % N]]);
                }
                if (!rbasis_member(&Gall_rb, tk)) fatal("gen %d breaks [G1;G0]", gi);
            }
            for (uint32_t r = 0; r < delta; r++) {
                memset(tn, 0, nw_N * sizeof(uint64_t));
                const uint64_t *row = A0_rows + (size_t)r * nw_N;
                for (uint32_t x = 0; x < N; x++) if (tbit(row, x)) sbit(tn, gens[gi][x]);
                if (!rbasis_member(&A0_rb, tn)) fatal("gen %d breaks A0", gi);
            }
        }
        free(tk); free(tn);
        rbasis_free(&Gall_rb); rbasis_free(&A0_rb);
        aut_ver = 1;

        /* Plain list group closure */
        uint32_t gcap = 256U;
        uint32_t *gl = alloc_b((size_t)gcap * N * sizeof(uint32_t));
        for (uint32_t x = 0; x < N; x++) gl[x] = x;
        aut_ord = 1U;
        for (uint32_t cur = 0; cur < aut_ord; cur++) {
            for (int gi = 0; gi < ng; gi++) {
                uint32_t sig[16];
                for (int b = 0; b < S.L; b++) sig[b] = gens[gi][gl[(size_t)cur * N + (1U << (uint32_t)b)]];
                int dup = 0;
                for (uint32_t u = 0; u < aut_ord; u++) {
                    int eq = 1;
                    for (int b = 0; b < S.L; b++) if (gl[(size_t)u * N + (1U << (uint32_t)b)] != sig[b]) { eq = 0; break; }
                    if (eq) { dup = 1; break; }
                }
                if (!dup) {
                    if (aut_ord == gcap) { gcap *= 2U; gl = realloc(gl, (size_t)gcap * N * sizeof(uint32_t)); if (!gl) fatal("oom"); }
                    for (uint32_t x = 0; x < N; x++) gl[(size_t)aut_ord * N + x] = gens[gi][gl[(size_t)cur * N + x]];
                    aut_ord++;
                }
            }
        }
        free(gl);

        /* Orbits via union-find using the verified generators! */
        uint32_t *par_k = alloc_b(n_kept * sizeof(uint32_t));
        for (uint32_t j = 0; j < n_kept; j++) par_k[j] = j;
        for (int gi = 0; gi < ng; gi++)
            for (uint32_t j = 0; j < n_kept; j++) {
                uint32_t pc = par_of_kept[j];
                uf_union(par_k, j, kept_of_par[(pc / N) * N + gens[gi][pc % N]]);
            }
        uint32_t *ksz = zalloc(n_kept, sizeof(uint32_t));
        for (uint32_t j = 0; j < n_kept; j++) ksz[uf_find(par_k, j)]++;
        n_ko = 0; max_ko = 0;
        for (uint32_t j = 0; j < n_kept; j++) if (ksz[j] > 0U) { n_ko++; if (ksz[j] > max_ko) max_ko = ksz[j]; }
        free(ksz); free(par_k);

        uint32_t *par_p = alloc_b(N * sizeof(uint32_t));
        for (uint32_t x = 0; x < N; x++) par_p[x] = x;
        for (int gi = 0; gi < ng; gi++)
            for (uint32_t x = 0; x < N; x++) uf_union(par_p, x, gens[gi][x]);
        typedef struct { uint32_t *pts; uint32_t len, min_pt; } orb2_t;
        orb2_t *orbs = alloc_b(n_base * sizeof(orb2_t));
        uint32_t *osz = zalloc(N, sizeof(uint32_t));
        for (uint32_t x = 0; x < N; x++) if (!in_P[x]) osz[uf_find(par_p, x)]++;
        int32_t *oid = alloc_b(N * sizeof(int32_t));
        for (uint32_t x = 0; x < N; x++) oid[x] = -1;
        n_bo = 0; max_bo = 0;
        for (uint32_t x = 0; x < N; x++) {
            if (!in_P[x] && osz[x] > 0U) {
                oid[x] = (int32_t)n_bo;
                orbs[n_bo] = (orb2_t){alloc_b(osz[x] * sizeof(uint32_t)), 0U, x};
                if (osz[x] > max_bo) max_bo = osz[x];
                n_bo++;
            }
        }
        for (uint32_t x = 0; x < N; x++) if (!in_P[x]) {
            int32_t id = oid[uf_find(par_p, x)];
            orbs[id].pts[orbs[id].len++] = x;
        }
        free(oid); free(osz); free(par_p);
        for (uint32_t a = 0; a < n_bo; a++)
            for (uint32_t b = a + 1U; b < n_bo; b++)
                if (orbs[b].len > orbs[a].len || (orbs[b].len == orbs[a].len && orbs[b].min_pt < orbs[a].min_pt)) {
                    orb2_t sw = orbs[a]; orbs[a] = orbs[b]; orbs[b] = sw;
                }
        uint32_t pos = 0;
        for (uint32_t a = 0; a < n_bo; a++) {
            is_anc_canon[pos] = 1;
            for (uint32_t j = 0; j < orbs[a].len; j++) K_pts_canon[pos++] = orbs[a].pts[j];
            free(orbs[a].pts);
        }
        free(orbs);
    } else {
        uint32_t pos = 0;
        for (uint32_t x = 0; x < N; x++) if (!in_P[x]) { is_anc_canon[pos] = 1; K_pts_canon[pos++] = x; }
    }
    rbasis_free(&G0_rb);
    free(A0_rows);

    /* Mirror canonical order: mpos = n_base - 1 - cpos */
    uint32_t *K_pts_m = alloc_b(n_base * sizeof(uint32_t));
    uint8_t *is_anc_m = zalloc(n_base, 1);
    uint32_t *anchors_m = alloc_b(n_base * sizeof(uint32_t));
    uint32_t n_anchors = 0;
    for (uint32_t mpos = 0; mpos < n_base; mpos++) {
        uint32_t cpos = n_base - 1U - mpos;
        K_pts_m[mpos] = K_pts_canon[cpos];
        is_anc_m[mpos] = is_anc_canon[cpos];
        if (is_anc_m[mpos]) anchors_m[n_anchors++] = mpos;
    }
    free(K_pts_canon); free(is_anc_canon);

    /* 5. d(RM(2, L)^perp) = 8 via open-addressing hash set */
    bperp_out_t bperp = check_bperp_hash(S.L, S.F, S.n_F);

    /* 6. Explicit witness check */
    int wit_ok = 0;
    uint32_t wit_w = 0, wit_lw = 0, wit_cols[16] = {0};
    if (S.n_F == 8U) {
        int ok = 1;
        for (uint32_t i = 0; i < 8U; i++) {
            if (!in_P[S.F[i]]) { ok = 0; break; }
            wit_cols[i] = kept_of_par[(1U - (uint32_t)h_of_pt[S.F[i]]) * N + S.F[i]];
        }
        if (ok) {
            int g0z = 1;
            for (uint32_t r = 0; r < r_chk; r++) {
                const uint64_t *row = G0_kept + (size_t)r * nw_kept;
                int par = 0; for (uint32_t i = 0; i < 8U; i++) par ^= tbit(row, wit_cols[i]);
                if (par) { g0z = 0; break; }
            }
            uint32_t lw = 0;
            for (uint32_t r = 0; r < k; r++) {
                const uint64_t *row = G1_kept + (size_t)r * nw_kept;
                int par = 0; for (uint32_t i = 0; i < 8U; i++) par ^= tbit(row, wit_cols[i]);
                if (par) lw++;
            }
            wit_ok = (g0z && lw > 0U) ? 1 : 0;
            wit_w = 8U; wit_lw = lw;
        }
    }

    /* 7. Moments (l < i) */
    mom2_res_t mom;
    memset(&mom, 0, sizeof(mom));
    if (do_moments) mom = run_moments2(Gall_kept, N_rows, r_chk, n_kept, nt);

    /* 8. Scrambled D-syndromes (mirrored order) and Stage 2 G0-syndromes */
    uint64_t scram[64];
    build_invertible_scramble(delta, scram);
    uint64_t *syn_m = zalloc(n_base, sizeof(uint64_t));
    for (uint32_t mpos = 0; mpos < n_base; mpos++) {
        syn_m[mpos] = apply_scramble(scram, delta, raw_syn_pt[K_pts_m[mpos]]);
    }
    free(raw_syn_pt);

    s2_ctx_t S2;
    memset(&S2, 0, sizeof(S2));
    S2.n_P = k; S2.n_base = n_base; S2.r_chk = r_chk; S2.max_w = (uint32_t)max_weight;
    S2.tamper = (tamper_w4 || tamper_w7) ? 1U : 0U;
    S2.p_syn = zalloc(k, sizeof(s192_t));
    S2.p_col = alloc_b(k * sizeof(uint32_t));
    S2.k_c0 = zalloc(n_base, sizeof(s192_t));
    S2.k_c1 = zalloc(n_base, sizeof(s192_t));
    S2.k_diff = zalloc(n_base, sizeof(s192_t));
    S2.k_col0 = alloc_b(n_base * sizeof(uint32_t));
    S2.k_col1 = alloc_b(n_base * sizeof(uint32_t));
    S2.K_pts_m = K_pts_m;
    S2.G0_kept = G0_kept; S2.G1_kept = G1_kept; S2.n_kept = n_kept; S2.nw_kept = nw_kept;

    for (uint32_t i = 0; i < k; i++) {
        uint32_t col = kept_of_par[(1U - (uint32_t)S.h[i]) * N + S.P[i]];
        S2.p_col[i] = col;
        s192_t sy = s192_zero();
        for (uint32_t r = 0; r < r_chk; r++) if (tbit(G0_kept + (size_t)r * nw_kept, col)) {
            if (r < 64U) sy.a |= 1ULL << r;
            else if (r < 128U) sy.b |= 1ULL << (r - 64U);
            else sy.c |= 1ULL << (r - 128U);
        }
        S2.p_syn[i] = sy;
    }
    for (uint32_t mpos = 0; mpos < n_base; mpos++) {
        uint32_t x = K_pts_m[mpos], c0 = kept_of_par[x], c1 = kept_of_par[N + x];
        S2.k_col0[mpos] = c0; S2.k_col1[mpos] = c1;
        s192_t s0 = s192_zero(), s1 = s192_zero();
        for (uint32_t r = 0; r < r_chk; r++) {
            const uint64_t *row = G0_kept + (size_t)r * nw_kept;
            if (tbit(row, c0)) {
                if (r < 64U) s0.a |= 1ULL << r; else if (r < 128U) s0.b |= 1ULL << (r - 64U); else s0.c |= 1ULL << (r - 128U);
            }
            if (tbit(row, c1)) {
                if (r < 64U) s1.a |= 1ULL << r; else if (r < 128U) s1.b |= 1ULL << (r - 64U); else s1.c |= 1ULL << (r - 128U);
            }
        }
        S2.k_c0[mpos] = s0; S2.k_c1[mpos] = s1; S2.k_diff[mpos] = s192_xor(s0, s1);
    }

    /* Apply tamper to the EXACT same forward canonical positions 0..bw-1 (= mpos n_base-1 down to n_base-bw) */
    uint32_t tamper_bw = 0;
    if (tamper_w4 || tamper_w7) {
        uint32_t bw = tamper_w7 ? 7U : (uint32_t)(4 - tslack_wt);
        tamper_bw = bw;
        if (bw + 1U >= n_base || k < 3U) fatal("design too small for tamper");
        uint32_t m_bw = n_base - 1U - bw; /* forward position bw in mirrored order */
        s192_t slk = s192_zero();
        if (tslack_id == 1) slk = S2.p_syn[0];
        else if (tslack_id == 2) slk = s192_xor(S2.p_syn[0], S2.p_syn[1]);
        else if (tslack_id == 3) slk = S2.k_diff[m_bw];
        else if (tslack_id == 4) slk = s192_xor(s192_xor(S2.p_syn[0], S2.p_syn[1]), S2.p_syn[2]);
        else if (tslack_id == 5) slk = s192_xor(S2.p_syn[0], S2.k_diff[m_bw]);

        uint64_t sd = 0;
        s192_t sc0 = slk, sc1 = slk;
        for (uint32_t i = 0; i + 1U < bw; i++) {
            uint32_t mi = n_base - 1U - i;
            sd ^= syn_m[mi];
            sc0 = s192_xor(sc0, S2.k_c0[mi]);
            sc1 = s192_xor(sc1, S2.k_c1[mi]);
        }
        uint32_t mlast = n_base - bw;
        syn_m[mlast] = sd;
        S2.k_c0[mlast] = sc0;
        S2.k_c1[mlast] = sc1;
        S2.k_diff[mlast] = s192_xor(sc0, sc1);
    }

    s2_build_sorted(&S2, (max_weight >= 4) ? 1 : 0);

    /* 9. Stage 1 + Streaming Stage 2 */
    double t_s1 = wall_sec();
    s2_stat_t s2_tot;
    memset(&s2_tot, 0, sizeof(s2_tot));
    uint64_t all_w1_4[4] = {0, 0, 0, 0};
    search_w1_to_w4_hash(syn_m, n_base, is_anc_m, (uint32_t)max_weight, &S2, &s2_tot, all_w1_4);

    int anch_ran = 0;
    uint32_t t_sz = 0, pass_bits = 0;
    uint64_t table_items = 0, table_expected = 0;
    uint64_t queries[4] = {0, 0, 0, 0}, queries_expected[4] = {0, 0, 0, 0};

    if (max_weight >= 5) {
        anch_ran = 1;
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

        /* Take pass bits from the LOW end of scrambled syn_m (different slice from Engine 1's top bits!) */
        uint32_t pass_mask = n_passes - 1U;
        uint32_t *sbeta = alloc_b(n_base * sizeof(uint32_t));
        uint32_t *sidx = alloc_b(n_base * sizeof(uint32_t));
        for (uint32_t i = 0; i < n_base; i++) {
            sbeta[i] = (uint32_t)(syn_m[i] & (uint64_t)pass_mask);
            sidx[i] = (uint32_t)((syn_m[i] >> pass_bits) & (uint64_t)idx_mask);
        }

        /* Pre-bucket singles by sbeta */
        uint32_t *sstart = zalloc((size_t)n_passes + 1U, sizeof(uint32_t));
        for (uint32_t i = 0; i < n_base; i++) sstart[sbeta[i] + 1U]++;
        for (uint32_t p = 0; p < n_passes; p++) sstart[p + 1U] += sstart[p];
        uint16_t *scol = alloc_b(n_base * sizeof(uint16_t));
        {
            uint32_t *sc = alloc_b(n_passes * sizeof(uint32_t));
            memcpy(sc, sstart, n_passes * sizeof(uint32_t));
            for (uint32_t i = 0; i < n_base; i++) scol[sc[sbeta[i]]++] = (uint16_t)i;
            free(sc);
        }

        /* Pre-bucket pairs with pj ASCENDING inside each bucket! */
        uint32_t *bstart = zalloc((size_t)n_passes + 1U, sizeof(uint32_t));
        for (uint32_t j = 0; j < n_base; j++)
            for (uint32_t i = 0; i < j; i++)
                bstart[(sbeta[i] ^ sbeta[j]) + 1U]++;
        for (uint32_t p = 0; p < n_passes; p++) bstart[p + 1U] += bstart[p];
        uint32_t npairs = bstart[n_passes];
        uint16_t *pi_arr = alloc_b(npairs * sizeof(uint16_t));
        uint16_t *pj_arr = alloc_b(npairs * sizeof(uint16_t));
        uint32_t *pidx_arr = alloc_b(npairs * sizeof(uint32_t));
        uint32_t *cur = alloc_b(n_passes * sizeof(uint32_t));
        memcpy(cur, bstart, n_passes * sizeof(uint32_t));
        for (uint32_t j = 0; j < n_base; j++) {
            uint32_t bj = sbeta[j], kj = sidx[j];
            for (uint32_t i = 0; i < j; i++) {
                uint32_t pos = cur[sbeta[i] ^ bj]++;
                pi_arr[pos] = (uint16_t)i;
                pj_arr[pos] = (uint16_t)j;
                pidx_arr[pos] = (sidx[i] ^ kj) & idx_mask;
            }
        }
        free(cur);

        atomic_uint next_p, done_p;
        atomic_init(&next_p, 0U);
        atomic_init(&done_p, 0U);
        uint8_t *pass_done = zalloc(n_passes, 1);

        mir_ctx_t M = {
            .nK = n_base, .r_D = delta, .W = (uint32_t)max_weight, .t_sz = t_sz,
            .pass_bits = pass_bits, .n_passes = n_passes, .idx_bits = idx_bits, .n_idx = n_idx, .idx_mask = idx_mask,
            .syn_m = syn_m, .sbeta = sbeta, .sidx = sidx, .anchors_m = anchors_m, .n_anchors = n_anchors,
            .is_anc_m = is_anc_m, .sstart = sstart, .scol = scol, .bstart = bstart, .pi_arr = pi_arr, .pj_arr = pj_arr, .pidx_arr = pidx_arr,
            .S2 = &S2, .next_pass = &next_p, .done_passes = &done_p, .pass_done = pass_done,
            .progress = progress, .t0 = wall_sec()
        };

        mir_worker_t workers[MAX_THR];
        for (int t = 0; t < nt; t++) { memset(&workers[t], 0, sizeof(workers[t])); workers[t].M = &M; }
        if (spawn_join(engine2_pass_worker, workers, sizeof(mir_worker_t), nt, "engine2_pass_worker") != 0)
            fatal("anchored search workers failed");
        for (uint32_t p = 0; p < n_passes; p++) if (pass_done[p] != 1U) fatal("pass %u missed", p);
        for (int t = 0; t < nt; t++) {
            if (!workers[t].completed) fatal("worker %d incomplete", t);
            table_items += workers[t].table_items;
            for (int q = 0; q < 4; q++) queries[q] += workers[t].queries[q];
            s2_merge(&s2_tot, &workers[t].s2);
        }

        table_expected = choose_u64(n_base, t_sz);
        if (table_items != table_expected) fatal("table_items mismatch");
        for (uint32_t a = 0; a < n_anchors; a++) {
            uint64_t rem = (uint64_t)anchors_m[a]; /* positions strictly < anchors_m[a] == forward positions > anchor_pos! */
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

    for (uint32_t w = 1U; w <= (uint32_t)max_weight; w++) {
        uint64_t exp_l = s2_tot.canon_words[w - 1U] * lifts_formula(k, n_base, w, (uint32_t)max_weight - w);
        if (s2_tot.lifts[w - 1U] != exp_l) fatal("lift mismatch at w=%u", w);
    }

    int d_ge[10];
    for (int j = 5; j <= 9; j++) d_ge[j] = -1;
    for (int j = 5; j <= 9; j++) {
        int bad_below = 0;
        for (int w = 1; w < j && w <= max_weight; w++) if (s2_tot.harmful[w - 1] > 0ULL) bad_below = 1;
        if (bad_below) d_ge[j] = 0;
        else if (j - 1 <= max_weight && j - 1 < bperp.distance) d_ge[j] = 1;
        else if (j > 8 && wit_ok && wit_w == 8U) d_ge[j] = 0;
    }

    double elapsed_sec = wall_sec() - t_start;
    FILE *out = stdout;
    if (json_out) {
        out = fopen(json_out, "wb");
        if (!out) fatal("cannot open %s", json_out);
    }
    fprintf(out, "{\n");
    fprintf(out, "  \"schema\": \"msd_phase11_verify_v1\",\n");
    fprintf(out, "  \"engine\": \"%s\",\n", ENGINE_NAME);
    fprintf(out, "  \"algorithm\": \"%s\",\n", ENGINE_ALGO);
    fprintf(out, "  \"family\": \"uuv_rm2\",\n");
    fprintf(out, "  \"mode\": \"two-stage\",\n");
    fprintf(out, "  \"L\": %d,\n  \"r\": %d,\n  \"s\": %d,\n", S.L, S.r, S.s);
    fprintf(out, "  \"n\": %u,\n  \"k\": %u,\n  \"r_chk\": %u,\n  \"n_parent\": %u,\n", n_kept, k, r_chk, n_parent);
    fprintf(out, "  \"dim_A\": %u,\n  \"dim_B\": %u,\n", dim_A, dim_B);
    fprintf(out, "  \"G1_identity_and_G0_zero_on_punctures\": %s,\n", g1_g0_ok ? "true" : "false");
    fprintf(out, "  \"aut_declared\": %s,\n  \"aut_group_verified\": %s,\n  \"aut_field_bits\": %d,\n  \"aut_group_order\": %u,\n",
            S.aut_declared ? "true" : "false", aut_ver ? "true" : "false", S.aut_field_bits, aut_ord);
    fprintf(out, "  \"max_kept_orbit_size\": %u,\n  \"aut_kept_orbits\": %u,\n", max_ko, n_ko);
    fprintf(out, "  \"base\": {\n");
    fprintf(out, "    \"n_base\": %u,\n    \"delta\": %u,\n    \"n_P\": %u,\n", n_base, delta, k);
    fprintf(out, "    \"rank_A_on_P\": %u,\n    \"hyp_rank_A_on_P_full\": true,\n", rank_A_on_P);
    fprintf(out, "    \"double_punctures\": 0,\n    \"hyp_no_double_punctures\": true,\n");
    fprintf(out, "    \"fold_rows_checked\": %u,\n    \"fold_rows_in_G0_rowspace\": %s,\n", delta, fold_ok ? "true" : "false");
    fprintf(out, "    \"slack_beta_rank\": %u,\n    \"slack_syn_rank\": %u,\n    \"slack_joint_rank\": %u,\n    \"slack_injective\": %s,\n",
            rk_b, rk_s, rk_j, slk_inj ? "true" : "false");
    fprintf(out, "    \"bperp_dim_B\": %u,\n    \"bperp_points\": %u,\n    \"bperp_generators_verified\": %u,\n",
            bperp.dim_B, bperp.points, bperp.gens_verified);
    fprintf(out, "    \"bperp_orbit_chain\": "); print_u32_arr(out, bperp.orbit_chain, 4U); fprintf(out, ",\n");
    fprintf(out, "    \"bperp_lookups\": %" PRIu64 ",\n    \"bperp_zero_sum_sets_weight_le_7\": %" PRIu64 ",\n",
            bperp.lookups, bperp.zero_sum_le7);
    fprintf(out, "    \"bperp_weight8_flat_verified\": %s,\n    \"bperp_distance\": %d,\n",
            bperp.flat_verified ? "true" : "false", bperp.distance);
    fprintf(out, "    \"aut_group_verified\": %s,\n    \"aut_group_order\": %u,\n    \"max_orbit_size\": %u,\n    \"orbits\": %u,\n",
            aut_ver ? "true" : "false", aut_ord, max_bo, n_bo);
    fprintf(out, "    \"hypotheses_verified\": %s\n", (fold_ok && slk_inj && bperp.distance == 8) ? "true" : "false");
    fprintf(out, "  },\n");
    fprintf(out, "  \"tamper_w4\": %s,\n  \"tamper_w7\": %s,\n  \"tamper_slack\": \"%s\",\n  \"tamper_base_weight\": %u,\n",
            tamper_w4 ? "true" : "false", tamper_w7 ? "true" : "false", tamper_slack_str, tamper_bw);
    fprintf(out, "  \"base_words_all_w1_to_w4\": "); print_u64_arr(out, all_w1_4, 4U); fprintf(out, ",\n");
    fprintf(out, "  \"base_words\": "); print_u64_arr(out, s2_tot.canon_words, W_LIM); fprintf(out, ",\n");
    for (int j = 5; j <= 9; j++) {
        fprintf(out, "  \"d_ge_%d\": %s,\n", j, d_ge[j] == 1 ? "true" : (d_ge[j] == 0 ? "false" : "null"));
    }
    fprintf(out, "  \"explicit_witness_verified\": %s,\n  \"explicit_witness_weight\": %u,\n  \"explicit_witness_label_weight\": %u,\n",
            wit_ok ? "true" : "false", wit_w, wit_lw);
    fprintf(out, "  \"explicit_witness_cols\": "); print_u32_arr(out, wit_cols, wit_ok ? wit_w : 0U); fprintf(out, ",\n");
    fprintf(out, "  \"search\": {\n");
    fprintf(out, "    \"code\": \"base_D\",\n    \"columns\": %u,\n    \"syndrome_bits\": %u,\n", n_base, delta);
    fprintf(out, "    \"orbit_reduced\": %s,\n    \"anchors\": %u,\n    \"max_weight_requested\": %d,\n",
            aut_ver ? "true" : "false", n_anchors, max_weight);
    fprintf(out, "    \"anchored_ran\": %s,\n    \"table_set_size\": %u,\n    \"pass_bits\": %u,\n",
            anch_ran ? "true" : "false", t_sz, pass_bits);
    fprintf(out, "    \"table_items\": %" PRIu64 ",\n    \"table_items_expected\": %" PRIu64 ",\n", table_items, table_expected);
    fprintf(out, "    \"queries\": "); print_u64_arr(out, queries, 4U); fprintf(out, ",\n");
    fprintf(out, "    \"queries_expected\": "); print_u64_arr(out, queries_expected, 4U); fprintf(out, "\n");
    fprintf(out, "  },\n");
    fprintf(out, "  \"stage2\": {\n");
    fprintf(out, "    \"max_total_weight\": %d,\n    \"max_slack_weight\": 3,\n    \"syndrome_bits\": %u,\n", max_weight, r_chk);
    fprintf(out, "    \"kept_copies_of_P\": %u,\n    \"base_points\": %u,\n", k, n_base);
    fprintf(out, "    \"canonical_words\": "); print_u64_arr(out, s2_tot.canon_words, W_LIM); fprintf(out, ",\n");
    fprintf(out, "    \"lifts\": "); print_u64_arr(out, s2_tot.lifts, W_LIM); fprintf(out, ",\n");
    fprintf(out, "    \"accepted\": "); print_u64_arr(out, s2_tot.accepted, W_LIM); fprintf(out, ",\n");
    fprintf(out, "    \"harmful\": "); print_u64_arr(out, s2_tot.harmful, W_LIM); fprintf(out, ",\n");
    fprintf(out, "    \"accepted_by_slack\": {\"none\": %" PRIu64 ", \"one_P\": %" PRIu64 ", \"two_P\": %" PRIu64 ", \"pair_K\": %" PRIu64 ", \"three_P\": %" PRIu64 ", \"one_P_and_pair_K\": %" PRIu64 "},\n",
            s2_tot.acc_none, s2_tot.acc_one_P, s2_tot.acc_two_P, s2_tot.acc_pair_K, s2_tot.acc_three_P, s2_tot.acc_one_P_and_pair_K);
    fprintf(out, "    \"least_accepted_weight\": %u,\n    \"least_accepted_cols\": ", s2_tot.least_acc_w);
    print_u32_arr(out, s2_tot.least_acc_cols, s2_tot.least_acc_w); fprintf(out, ",\n");
    fprintf(out, "    \"least_base_word_weight\": %u,\n    \"least_base_word_points\": ", s2_tot.least_base_w);
    print_u32_arr(out, s2_tot.least_base_pts, s2_tot.least_base_w); fprintf(out, "\n");
    fprintf(out, "  },\n");
    if (mom.ran) {
        fprintf(out, "  \"moments\": {\n");
        fprintf(out, "    \"passed\": %s,\n    \"rows\": %u,\n", mom.passed ? "true" : "false", mom.rows);
        fprintf(out, "    \"singles_checked\": %" PRIu64 ",\n    \"singles_bad\": %" PRIu64 ",\n", mom.s_chk, mom.s_bad);
        fprintf(out, "    \"pairs_checked\": %" PRIu64 ",\n    \"pairs_bad\": %" PRIu64 ",\n", mom.p_chk, mom.p_bad);
        fprintf(out, "    \"triples_checked\": %" PRIu64 ",\n    \"triples_bad\": %" PRIu64 ",\n", mom.t_chk, mom.t_bad);
        fprintf(out, "    \"triples_exhaustive\": true\n  },\n");
    } else {
        fprintf(out, "  \"moments\": null,\n");
    }
    fprintf(out, "  \"timings_sec\": {\"search_sec\": %.3f, \"moments_sec\": %.3f, \"elapsed_sec\": %.3f}\n",
            search_sec, mom.sec, elapsed_sec);
    fprintf(out, "}\n");
    if (json_out) { if (fclose(out) != 0) fatal("fclose failed"); }

    s2_free_sorted(&S2);
    free(S2.p_syn); free(S2.p_col); free(S2.k_c0); free(S2.k_c1); free(S2.k_diff);
    free(S2.k_col0); free(S2.k_col1);
    free(syn_m); free(anchors_m); free(is_anc_m); free(K_pts_m);
    free(h_of_pt); free(in_P); free(Gall_kept); free(par_of_kept); free(kept_of_par);
    free(is_punc); free(punc); free(mons_A); free(mons_B);
    free(S.P); free(S.Q); free(S.F); free(S.h);
    return 0;
}
