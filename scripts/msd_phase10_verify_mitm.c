/*
 * msd_phase10_verify_mitm.c -- Engine 1 (row Gauss-Jordan builder + sorted prefix-bucket arrays,
 * binary search, and separated P_anch / P_rest Anchor-Annihilator Self-Join up to weight 9).
 *
 * Exact C11 verifier for Phase 10 punctured Reed-Muller pure-T magic-state factories:
 *   parent RM(r, L) with 3r < L, punctured on points P (|P| = k, n = 2^L - k, r_chk = dim(RM(r,L)) - k <= 192).
 *
 * Canonical anchor-first column order:
 *   The verified automorphism group G partitions the n kept columns into O orbits (ordered by
 *   decreasing size, then least column).  The O orbit representatives (least column of each orbit)
 *   are placed first at positions P_anch = {0 .. O - 1}, followed by the R = n - O non-anchor
 *   columns at positions P_rest = {O .. n - 1}.  Every nonempty subset S of columns has a G-image
 *   intersecting P_anch, hence with min(g(S)) in P_anch; thus a set S is canonical iff |S cap P_anch| >= 1.
 *
 * Algorithm of Engine 1:
 *   1. Parent rows are monomial evaluation vectors in increasing mask order; row Gauss-Jordan on the
 *      punctured coordinates in listed order produces [G_1; G_0], checked entry by entry to be (I | 0) on P.
 *   2. Declared F_2-linear automorphism generators (aut_generators) are checked to be bijections fixing P
 *      and preserving the row spaces of G_0 and [G_1; G_0] via an echelon basis; the generated permutation
 *      group on kept columns is closed by breadth-first search.
 *   3. Kept-column moments: exhaustive check of all singles, pairs, and C(N, 3) triples of rows of [G_1; G_0].
 *   4. Weights 1..4: exact totals over all columns via sorted singles and sorted pair blocks (192-bit syndromes).
 *   5. Weights 5..W (W <= 9): canonical zero-syndrome sets (|S cap P_anch| >= 1).
 *      - For W <= 8: anchored meet-in-the-middle (t = 2 for W = 5; t = 3 for W = 6, 7; t = 4 + self-join for W = 8).
 *      - For W == 9: t = 3 anchored search for weights 5..7, followed by the separated P_anch / P_rest
 *        Anchor-Annihilator Self-Join for weights 8..9.  An invertible basis change M puts B + key_bits
 *        rows of the left nullspace of H[:, P_anch] in the low bits (verified rank == sbits and zero on
 *        every column of P_anch).  Every canonical set S = A U R_part (A in P_anch, |A| >= 1, R_part in P_rest)
 *        satisfies pass(R_part) = key(R_part) = 0 when |R_part| <= 4, or splits uniquely as R_lo < R_hi
 *        (|R_hi| = 4, |R_lo| in {1..4}) with pass(R_lo) = pass(R_hi) and key(R_lo) = key(R_hi) inside a
 *        single P_rest-only 4-set pass (zero anchor-anchor collisions).  Full 192-bit syndrome differences
 *        are matched by binary search in precomputed sorted anchor-subset tables AnchTable[1..4], and every
 *        reported set (outside tamper controls) is rechecked on the raw G_0 check rows.
 *   6. Explicit witness_flat_F is checked directly on the raw G_0 and G_1 matrices.
 *
 * Fail-closed threading: every pthread_create and pthread_join is checked; no output is written on error.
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

#define ENGINE_NAME "msd_phase10_verify_mitm"
#define ENGINE_ALGO "row_gauss_jordan_plus_sorted_prefix_buckets_and_separated_annihilator_self_join"
#define MAX_THREADS 8
#define NONE32 0xFFFFFFFFU
#define MAXW 9
#define MAX_SBITS 192
#define MAX_GENS 8

typedef struct {
    uint64_t w[3];
} syn_t;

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
static inline int par64(uint64_t x) { return __builtin_parityll(x); }
static inline uint32_t pop64(uint64_t x) { return (uint32_t)__builtin_popcountll(x); }

static inline int syn_is_zero(syn_t a) { return (a.w[0] | a.w[1] | a.w[2]) == 0ULL; }
static inline int syn_eq(syn_t a, syn_t b) { return a.w[0] == b.w[0] && a.w[1] == b.w[1] && a.w[2] == b.w[2]; }
static inline syn_t syn_xor(syn_t a, syn_t b) { return (syn_t){{a.w[0] ^ b.w[0], a.w[1] ^ b.w[1], a.w[2] ^ b.w[2]}}; }
static inline int syn_get(syn_t a, uint32_t bit) { return (int)((a.w[bit >> 6] >> (bit & 63U)) & 1ULL); }
static inline void syn_set(syn_t *a, uint32_t bit) { a->w[bit >> 6] |= 1ULL << (bit & 63U); }
static inline int syn_dot(syn_t a, syn_t b) { return par64(a.w[0] & b.w[0]) ^ par64(a.w[1] & b.w[1]) ^ par64(a.w[2] & b.w[2]); }
static inline int syn_cmp(syn_t a, syn_t b) {
    for (int q = 2; q >= 0; q--)
        if (a.w[q] != b.w[q]) return a.w[q] < b.w[q] ? -1 : 1;
    return 0;
}

static inline uint64_t syn_slice(syn_t a, uint32_t off, uint32_t nbits) {
    if (nbits == 0U) return 0ULL;
    if (nbits > 64U || off >= MAX_SBITS || off + nbits > MAX_SBITS)
        die("syn_slice out of bounds (off=%u, nbits=%u)", off, nbits);
    uint32_t wi = off >> 6, sh = off & 63U;
    uint64_t v = a.w[wi] >> sh;
    if (sh > 0U && wi + 1U < 3U) v |= a.w[wi + 1U] << (64U - sh);
    if (nbits < 64U) v &= (1ULL << nbits) - 1ULL;
    return v;
}

static uint64_t binom_u64(uint64_t n, uint32_t k) {
    if ((uint64_t)k > n) return 0;
    unsigned __int128 r = 1;
    for (uint32_t i = 1; i <= k; i++) r = r * (unsigned __int128)(n - k + i) / (unsigned __int128)i;
    if (r > (unsigned __int128)UINT64_MAX) die("binomial coefficient overflow");
    return (uint64_t)r;
}

static uint32_t ceil_log2_u64(uint64_t x) {
    uint32_t b = 0;
    while (b < 63U && (1ULL << b) < x) b++;
    return b;
}

static uint64_t splitmix64(uint64_t *st) {
    *st += 0x9e3779b97f4a7c15ULL;
    uint64_t x = *st;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static int run_workers(void *(*fn)(void *), void *arr, size_t stride, int nt, const char *name) {
    pthread_t th[MAX_THREADS];
    int started = 0, failed = 0;
    for (int i = 0; i < nt; i++) {
        int rc = pthread_create(&th[i], NULL, fn, (char *)arr + (size_t)i * stride);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_create failed for %s[%d]: %s\n", name, i, strerror(rc));
            failed = 1;
            break;
        }
        started++;
    }
    for (int i = 0; i < started; i++) {
        int rc = pthread_join(th[i], NULL);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_join failed for %s[%d]: %s\n", name, i, strerror(rc));
            failed = 1;
        }
    }
    return failed ? -1 : 0;
}

/* ------------------------------------------------------------------------------------ JSON reader */

static char *read_file_all(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) die("cannot open %s", path);
    if (fseek(fp, 0, SEEK_END) != 0) die("fseek failed on %s", path);
    long sz = ftell(fp);
    if (sz < 0) die("ftell failed on %s", path);
    if (fseek(fp, 0, SEEK_SET) != 0) die("fseek failed on %s", path);
    char *buf = xmalloc((size_t)sz + 1U);
    if (sz > 0 && fread(buf, 1, (size_t)sz, fp) != (size_t)sz) die("fread failed on %s", path);
    buf[sz] = '\0';
    fclose(fp);
    return buf;
}

static const char *skip_ws(const char *p) {
    while (*p && (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n')) p++;
    return p;
}

static const char *find_key(const char *js, const char *key) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *p = js;
    while ((p = strstr(p, pat)) != NULL) {
        const char *q = skip_ws(p + strlen(pat));
        if (*q == ':') return skip_ws(q + 1);
        p += strlen(pat);
    }
    return NULL;
}

static int parse_int_req(const char *js, const char *key) {
    const char *p = find_key(js, key);
    if (!p) die("missing integer field %s", key);
    char *end = NULL;
    long v = strtol(p, &end, 10);
    if (end == p) die("bad integer field %s", key);
    return (int)v;
}

static void parse_str_req(const char *js, const char *key, char *out, size_t cap) {
    const char *p = find_key(js, key);
    if (!p || *p != '"') die("missing string field %s", key);
    p++;
    size_t i = 0;
    while (*p && *p != '"') {
        if (i + 1U >= cap) die("string field %s too long", key);
        out[i++] = *p++;
    }
    if (*p != '"') die("unterminated string field %s", key);
    out[i] = '\0';
}

static uint32_t *parse_u32_array(const char *p, uint32_t *out_n, const char **end_out) {
    p = skip_ws(p);
    if (*p != '[') die("expected '[' for array");
    p = skip_ws(p + 1);
    size_t cap = 64, n = 0;
    uint32_t *a = xmalloc(cap * sizeof(uint32_t));
    if (*p == ']') {
        *out_n = 0;
        if (end_out) *end_out = p + 1;
        return a;
    }
    for (;;) {
        p = skip_ws(p);
        char *end = NULL;
        unsigned long v = strtoul(p, &end, 10);
        if (end == p) die("bad integer in array");
        if (n == cap) {
            cap *= 2U;
            a = realloc(a, cap * sizeof(uint32_t));
            if (!a) die("out of memory");
        }
        a[n++] = (uint32_t)v;
        p = skip_ws(end);
        if (*p == ',') {
            p++;
            continue;
        }
        if (*p == ']') {
            p++;
            break;
        }
        die("expected ',' or ']' in array");
    }
    *out_n = (uint32_t)n;
    if (end_out) *end_out = p;
    return a;
}

typedef struct {
    int L, r, s;
    uint32_t n_P, *P;
    uint32_t n_F, *F;
    int aut_declared;
    uint32_t n_gens;
    uint32_t gens[MAX_GENS][16];
} design_t;

static void load_design(const char *path, design_t *D) {
    memset(D, 0, sizeof(*D));
    char *js = read_file_all(path);
    char fam[64];
    parse_str_req(js, "family", fam, sizeof(fam));
    if (strcmp(fam, "punctured_rm") != 0) die("Phase 10 engine supports family punctured_rm only (got %s)", fam);
    D->L = parse_int_req(js, "L");
    D->r = parse_int_req(js, "r");
    D->s = find_key(js, "s") ? parse_int_req(js, "s") : 0;
    if (D->L < 4 || D->L > 12) die("L = %d out of range [4, 12]", D->L);
    if (D->r < 1 || 3 * D->r >= D->L) die("triorthogonality requires 1 <= r and 3r < L (got r=%d, L=%d)", D->r, D->L);
    if (D->s != 0) die("s must be 0 (got %d)", D->s);

    const char *pp = find_key(js, "points_P");
    if (!pp) die("missing points_P");
    D->P = parse_u32_array(pp, &D->n_P, NULL);
    uint32_t N = 1U << (uint32_t)D->L;
    uint8_t *seen = xcalloc(N, 1);
    for (uint32_t i = 0; i < D->n_P; i++) {
        if (D->P[i] >= N) die("puncture point %u >= 2^L", D->P[i]);
        if (seen[D->P[i]]) die("duplicate puncture point %u", D->P[i]);
        seen[D->P[i]] = 1;
    }
    free(seen);

    const char *pf = find_key(js, "witness_flat_F");
    if (pf) {
        D->F = parse_u32_array(pf, &D->n_F, NULL);
        uint8_t *wseen = xcalloc(N, 1);
        for (uint32_t i = 0; i < D->n_F; i++) {
            if (D->F[i] >= N) die("witness point %u >= 2^L", D->F[i]);
            if (wseen[D->F[i]]) die("duplicate witness point %u", D->F[i]);
            wseen[D->F[i]] = 1;
        }
        free(wseen);
    }

    const char *pg = find_key(js, "aut_generators");
    if (pg) {
        pg = skip_ws(pg);
        if (*pg != '[') die("aut_generators must be an array");
        pg = skip_ws(pg + 1);
        if (*pg != ']') {
            D->aut_declared = 1;
            for (;;) {
                if (D->n_gens >= MAX_GENS) die("too many aut_generators (max %d)", MAX_GENS);
                uint32_t gn = 0;
                const char *nxt = NULL;
                uint32_t *arr = parse_u32_array(pg, &gn, &nxt);
                if (gn != (uint32_t)D->L) die("aut_generators[%u] has length %u, expected L=%d", D->n_gens, gn, D->L);
                for (uint32_t b = 0; b < (uint32_t)D->L; b++) {
                    if (arr[b] >= N) die("aut_generators[%u][%u] = %u >= 2^L", D->n_gens, b, arr[b]);
                    D->gens[D->n_gens][b] = arr[b];
                }
                free(arr);
                D->n_gens++;
                pg = skip_ws(nxt);
                if (*pg == ',') {
                    pg++;
                    continue;
                }
                if (*pg == ']') break;
                die("malformed aut_generators array");
            }
        }
    }
    free(js);
}

static void free_design(design_t *D) {
    free(D->P);
    free(D->F);
}

/* ------------------------------------------------------------------------------------ factory builder */

typedef struct {
    uint32_t N, dim_A, k, n, r_chk;
    size_t nw;
    uint32_t *kept;
    int32_t *coord2col;
    uint64_t *G1, *G0;
} factory_t;

static void build_factory(const design_t *D, factory_t *F) {
    memset(F, 0, sizeof(*F));
    uint32_t N = 1U << (uint32_t)D->L;
    F->N = N;
    uint32_t *mons = xmalloc(N * sizeof(uint32_t));
    uint32_t dim_A = 0;
    for (uint32_t m = 0; m < N; m++)
        if (__builtin_popcount(m) <= D->r) mons[dim_A++] = m;
    F->dim_A = dim_A;
    if (D->n_P == 0U || D->n_P >= dim_A) die("k = %u out of range (0, %u)", D->n_P, dim_A);

    size_t nw_full = ((size_t)N + 63U) / 64U;
    uint64_t *mat = xcalloc((size_t)dim_A * nw_full, sizeof(uint64_t));
    for (uint32_t row = 0; row < dim_A; row++) {
        uint32_t m = mons[row];
        uint64_t *dst = mat + (size_t)row * nw_full;
        for (uint32_t x = 0; x < N; x++)
            if ((x & m) == m) bset(dst, x);
    }
    free(mons);

    uint32_t k = D->n_P;
    for (uint32_t i = 0; i < k; i++) {
        uint32_t p = D->P[i];
        uint32_t piv = i;
        while (piv < dim_A && !bget(mat + (size_t)piv * nw_full, p)) piv++;
        if (piv == dim_A) die("RM(%d,%d) restricted to P is rank deficient at puncture %u (point %u)", D->r, D->L, i, p);
        if (piv != i) {
            for (size_t w = 0; w < nw_full; w++) {
                uint64_t t = mat[(size_t)i * nw_full + w];
                mat[(size_t)i * nw_full + w] = mat[(size_t)piv * nw_full + w];
                mat[(size_t)piv * nw_full + w] = t;
            }
        }
        for (uint32_t row = 0; row < dim_A; row++) {
            if (row != i && bget(mat + (size_t)row * nw_full, p))
                bxor(mat + (size_t)row * nw_full, mat + (size_t)i * nw_full, nw_full);
        }
    }

    for (uint32_t row = 0; row < dim_A; row++) {
        for (uint32_t i = 0; i < k; i++) {
            int expect = (row == i) ? 1 : 0;
            if (bget(mat + (size_t)row * nw_full, D->P[i]) != expect)
                die("Gauss-Jordan postcondition failed at row %u, puncture %u", row, i);
        }
    }

    uint8_t *isP = xcalloc(N, 1);
    for (uint32_t i = 0; i < k; i++) isP[D->P[i]] = 1;
    F->k = k;
    F->n = N - k;
    F->r_chk = dim_A - k;
    F->nw = ((size_t)F->n + 63U) / 64U;
    F->kept = xmalloc((size_t)F->n * sizeof(uint32_t));
    F->coord2col = xmalloc((size_t)N * sizeof(int32_t));
    uint32_t pos = 0;
    for (uint32_t x = 0; x < N; x++) {
        if (isP[x]) {
            F->coord2col[x] = -1;
        } else {
            F->coord2col[x] = (int32_t)pos;
            F->kept[pos++] = x;
        }
    }
    free(isP);
    if (pos != F->n) die("kept column count mismatch");

    F->G1 = xcalloc((size_t)F->k * F->nw, sizeof(uint64_t));
    F->G0 = xcalloc((size_t)F->r_chk * F->nw, sizeof(uint64_t));
    for (uint32_t row = 0; row < F->k; row++)
        for (uint32_t j = 0; j < F->n; j++)
            if (bget(mat + (size_t)row * nw_full, F->kept[j])) bset(F->G1 + (size_t)row * F->nw, j);
    for (uint32_t row = 0; row < F->r_chk; row++)
        for (uint32_t j = 0; j < F->n; j++)
            if (bget(mat + (size_t)(F->k + row) * nw_full, F->kept[j])) bset(F->G0 + (size_t)row * F->nw, j);
    free(mat);
}

static void free_factory(factory_t *F) {
    free(F->kept);
    free(F->coord2col);
    free(F->G1);
    free(F->G0);
}

/* ------------------------------------------------------------------------------------ row space & automorphisms */

typedef struct {
    uint32_t rank;
    size_t nw;
    uint32_t *piv;
    uint64_t *basis;
} rsp_t;

static void rsp_build(rsp_t *R, const uint64_t *rows, uint32_t nrows, size_t nw) {
    R->nw = nw;
    R->piv = xmalloc((size_t)nrows * sizeof(uint32_t));
    R->basis = xcalloc((size_t)nrows * nw, sizeof(uint64_t));
    R->rank = 0;
    uint64_t *tmp = xmalloc(nw * sizeof(uint64_t));
    for (uint32_t r = 0; r < nrows; r++) {
        memcpy(tmp, rows + (size_t)r * nw, nw * sizeof(uint64_t));
        for (uint32_t i = 0; i < R->rank; i++)
            if (bget(tmp, R->piv[i])) bxor(tmp, R->basis + (size_t)i * nw, nw);
        uint32_t p = NONE32;
        for (size_t w = 0; w < nw; w++) {
            if (tmp[w]) {
                p = (uint32_t)(w * 64U + (size_t)__builtin_ctzll(tmp[w]));
                break;
            }
        }
        if (p != NONE32) {
            R->piv[R->rank] = p;
            memcpy(R->basis + (size_t)R->rank * nw, tmp, nw * sizeof(uint64_t));
            R->rank++;
        }
    }
    free(tmp);
}

static int rsp_member(const rsp_t *R, const uint64_t *v) {
    uint64_t *tmp = xmalloc(R->nw * sizeof(uint64_t));
    memcpy(tmp, v, R->nw * sizeof(uint64_t));
    for (uint32_t i = 0; i < R->rank; i++)
        if (bget(tmp, R->piv[i])) bxor(tmp, R->basis + (size_t)i * R->nw, R->nw);
    int zero = 1;
    for (size_t w = 0; w < R->nw; w++)
        if (tmp[w]) {
            zero = 0;
            break;
        }
    free(tmp);
    return zero;
}

static void rsp_free(rsp_t *R) {
    free(R->piv);
    free(R->basis);
}

static inline uint32_t apply_lin(const uint32_t *imgs, int L, uint32_t x) {
    uint32_t v = 0;
    for (int b = 0; b < L; b++)
        if ((x >> (uint32_t)b) & 1U) v ^= imgs[b];
    return v;
}

/* Anchor-first canonical order: positions 0..n_orbits-1 are the orbit representatives,
 * positions n_orbits..n-1 are all remaining kept columns. */
typedef struct {
    int verified;
    uint32_t order, n_orbits, max_orbit;
    uint32_t *pos2col, *anchor_pos;
} aut_t;

typedef struct {
    uint32_t size, rep, id;
} orb_info_t;

static int orb_cmp(const void *a, const void *b) {
    const orb_info_t *x = (const orb_info_t *)a, *y = (const orb_info_t *)b;
    if (x->size != y->size) return x->size > y->size ? -1 : 1;
    return x->rep < y->rep ? -1 : (x->rep > y->rep ? 1 : 0);
}

static void aut_verify(const design_t *D, const factory_t *F, aut_t *A) {
    memset(A, 0, sizeof(*A));
    uint32_t n = F->n, N = F->N;
    A->pos2col = xmalloc((size_t)n * sizeof(uint32_t));
    if (!D->aut_declared || D->n_gens == 0U) {
        A->order = 1U;
        A->n_orbits = n;
        A->max_orbit = 1U;
        A->anchor_pos = xmalloc((size_t)n * sizeof(uint32_t));
        for (uint32_t i = 0; i < n; i++) {
            A->pos2col[i] = i;
            A->anchor_pos[i] = i;
        }
        return;
    }

    uint32_t Ntot = F->k + F->r_chk;
    uint64_t *Gall = xmalloc((size_t)Ntot * F->nw * sizeof(uint64_t));
    memcpy(Gall, F->G1, (size_t)F->k * F->nw * sizeof(uint64_t));
    memcpy(Gall + (size_t)F->k * F->nw, F->G0, (size_t)F->r_chk * F->nw * sizeof(uint64_t));
    rsp_t R0, Rall;
    rsp_build(&R0, F->G0, F->r_chk, F->nw);
    rsp_build(&Rall, Gall, Ntot, F->nw);
    if (R0.rank != F->r_chk || Rall.rank != Ntot) die("rank deficiency in G0 or [G1; G0]");

    uint32_t *gperm[MAX_GENS];
    uint64_t *prow = xmalloc(F->nw * sizeof(uint64_t));
    for (uint32_t g = 0; g < D->n_gens; g++) {
        uint8_t *hit = xcalloc(N, 1);
        gperm[g] = xmalloc((size_t)n * sizeof(uint32_t));
        for (uint32_t x = 0; x < N; x++) {
            uint32_t y = apply_lin(D->gens[g], D->L, x);
            if (hit[y]) die("aut_generators[%u] is not bijective on F_2^L", g);
            hit[y] = 1;
            int32_t cx = F->coord2col[x], cy = F->coord2col[y];
            if ((cx < 0) != (cy < 0)) die("aut_generators[%u] does not fix puncture set P (x=%u -> y=%u)", g, x, y);
            if (cx >= 0) gperm[g][(uint32_t)cx] = (uint32_t)cy;
        }
        free(hit);
        for (uint32_t r = 0; r < F->r_chk; r++) {
            memset(prow, 0, F->nw * sizeof(uint64_t));
            const uint64_t *src = F->G0 + (size_t)r * F->nw;
            for (uint32_t j = 0; j < n; j++)
                if (bget(src, j)) bset(prow, gperm[g][j]);
            if (!rsp_member(&R0, prow)) die("aut_generators[%u] does not preserve G0 row space at row %u", g, r);
        }
        for (uint32_t r = 0; r < Ntot; r++) {
            memset(prow, 0, F->nw * sizeof(uint64_t));
            const uint64_t *src = Gall + (size_t)r * F->nw;
            for (uint32_t j = 0; j < n; j++)
                if (bget(src, j)) bset(prow, gperm[g][j]);
            if (!rsp_member(&Rall, prow)) die("aut_generators[%u] does not preserve [G1; G0] row space at row %u", g, r);
        }
    }
    free(prow);
    rsp_free(&R0);
    rsp_free(&Rall);
    free(Gall);

    uint32_t max_grp = 10000U;
    uint32_t *grp = xmalloc((size_t)max_grp * (size_t)n * sizeof(uint32_t));
    uint32_t gcnt = 1U;
    for (uint32_t j = 0; j < n; j++) grp[j] = j;
    uint32_t *cand = xmalloc((size_t)n * sizeof(uint32_t));
    for (uint32_t head = 0; head < gcnt; head++) {
        const uint32_t *cur = grp + (size_t)head * (size_t)n;
        for (uint32_t g = 0; g < D->n_gens; g++) {
            for (uint32_t j = 0; j < n; j++) cand[j] = gperm[g][cur[j]];
            int exists = 0;
            for (uint32_t u = 0; u < gcnt; u++) {
                if (memcmp(grp + (size_t)u * (size_t)n, cand, (size_t)n * sizeof(uint32_t)) == 0) {
                    exists = 1;
                    break;
                }
            }
            if (!exists) {
                if (gcnt >= max_grp) die("automorphism group exceeds safety limit %u", max_grp);
                memcpy(grp + (size_t)gcnt * (size_t)n, cand, (size_t)n * sizeof(uint32_t));
                gcnt++;
            }
        }
    }
    free(cand);
    free(grp);
    A->order = gcnt;

    int32_t *oid = xmalloc((size_t)n * sizeof(int32_t));
    for (uint32_t j = 0; j < n; j++) oid[j] = -1;
    orb_info_t *oinfo = xmalloc((size_t)n * sizeof(orb_info_t));
    uint32_t *q = xmalloc((size_t)n * sizeof(uint32_t));
    uint32_t norb = 0;
    for (uint32_t j = 0; j < n; j++) {
        if (oid[j] >= 0) continue;
        uint32_t qh = 0, qt = 0;
        oid[j] = (int32_t)norb;
        q[qt++] = j;
        while (qh < qt) {
            uint32_t u = q[qh++];
            for (uint32_t g = 0; g < D->n_gens; g++) {
                uint32_t v = gperm[g][u];
                if (oid[v] < 0) {
                    oid[v] = (int32_t)norb;
                    q[qt++] = v;
                }
            }
        }
        oinfo[norb] = (orb_info_t){qt, j, norb};
        if (qt > A->max_orbit) A->max_orbit = qt;
        norb++;
    }
    for (uint32_t g = 0; g < D->n_gens; g++) free(gperm[g]);
    free(q);

    qsort(oinfo, norb, sizeof(orb_info_t), orb_cmp);
    A->n_orbits = norb;
    A->anchor_pos = xmalloc((size_t)norb * sizeof(uint32_t));
    uint8_t *is_rep = xcalloc(n, 1);
    for (uint32_t r = 0; r < norb; r++) {
        A->pos2col[r] = oinfo[r].rep;
        A->anchor_pos[r] = r;
        is_rep[oinfo[r].rep] = 1;
    }
    uint32_t rest_pos = norb;
    for (uint32_t j = 0; j < n; j++) {
        if (!is_rep[j]) A->pos2col[rest_pos++] = j;
    }
    if (rest_pos != n) die("anchor-first ordering mismatch");
    free(is_rep);
    free(oinfo);
    free(oid);
    A->verified = 1;
}

static void aut_free(aut_t *A) {
    free(A->pos2col);
    free(A->anchor_pos);
}

/* ------------------------------------------------------------------------------------ exhaustive moments */

typedef struct {
    int passed;
    uint32_t rows;
    uint64_t singles_checked, singles_bad, pairs_checked, pairs_bad, triples_checked, triples_bad;
    double sec;
} moments_t;

typedef struct {
    const uint64_t *Gall, *cols;
    uint32_t Ntot, n, k;
    size_t nw, nwr;
    atomic_uint *next_i;
    uint64_t pairs_checked, pairs_bad, triples_checked, triples_bad;
    int completed;
} mom_thr_t;

static void *mitm_moment_worker(void *arg) {
    mom_thr_t *T = (mom_thr_t *)arg;
    uint64_t *acc = xmalloc(T->nwr * sizeof(uint64_t));
    for (;;) {
        uint32_t i = atomic_fetch_add(T->next_i, 1U);
        if (i >= T->Ntot) break;
        const uint64_t *ri = T->Gall + (size_t)i * T->nw;
        for (uint32_t j = i + 1U; j < T->Ntot; j++) {
            const uint64_t *rj = T->Gall + (size_t)j * T->nw;
            uint32_t wt = 0;
            memset(acc, 0, T->nwr * sizeof(uint64_t));
            for (size_t w = 0; w < T->nw; w++) {
                uint64_t m = ri[w] & rj[w];
                wt += pop64(m);
                while (m) {
                    uint32_t b = (uint32_t)__builtin_ctzll(m);
                    size_t col = w * 64U + (size_t)b;
                    bxor(acc, T->cols + col * T->nwr, T->nwr);
                    m &= m - 1ULL;
                }
            }
            T->pairs_checked++;
            if (wt & 1U) T->pairs_bad++;
            for (uint32_t l = j + 1U; l < T->Ntot; l++) {
                T->triples_checked++;
                if (bget(acc, l)) T->triples_bad++;
            }
        }
    }
    free(acc);
    T->completed = 1;
    return NULL;
}

static void verify_moments(const factory_t *F, int nt, moments_t *Mo) {
    double t0 = now_sec();
    memset(Mo, 0, sizeof(*Mo));
    uint32_t Ntot = F->k + F->r_chk;
    Mo->rows = Ntot;
    uint64_t *Gall = xmalloc((size_t)Ntot * F->nw * sizeof(uint64_t));
    memcpy(Gall, F->G1, (size_t)F->k * F->nw * sizeof(uint64_t));
    memcpy(Gall + (size_t)F->k * F->nw, F->G0, (size_t)F->r_chk * F->nw * sizeof(uint64_t));
    for (uint32_t i = 0; i < Ntot; i++) {
        uint32_t wt = 0;
        for (size_t w = 0; w < F->nw; w++) wt += pop64(Gall[(size_t)i * F->nw + w]);
        Mo->singles_checked++;
        uint32_t expect = (i < F->k) ? 1U : 0U;
        if ((wt & 1U) != expect) Mo->singles_bad++;
    }
    size_t nwr = ((size_t)Ntot + 63U) / 64U;
    uint64_t *cols = xcalloc((size_t)F->n * nwr, sizeof(uint64_t));
    for (uint32_t i = 0; i < Ntot; i++)
        for (uint32_t j = 0; j < F->n; j++)
            if (bget(Gall + (size_t)i * F->nw, j)) bset(cols + (size_t)j * nwr, i);

    atomic_uint next_i;
    atomic_init(&next_i, 0U);
    mom_thr_t thr[MAX_THREADS];
    memset(thr, 0, sizeof(thr));
    for (int t = 0; t < nt; t++) {
        thr[t].Gall = Gall;
        thr[t].cols = cols;
        thr[t].Ntot = Ntot;
        thr[t].n = F->n;
        thr[t].k = F->k;
        thr[t].nw = F->nw;
        thr[t].nwr = nwr;
        thr[t].next_i = &next_i;
    }
    if (run_workers(mitm_moment_worker, thr, sizeof(mom_thr_t), nt, "mitm_moment_worker") != 0)
        die("moment workers failed");
    for (int t = 0; t < nt; t++) {
        if (!thr[t].completed) die("mitm_moment_worker[%d] did not complete", t);
        Mo->pairs_checked += thr[t].pairs_checked;
        Mo->pairs_bad += thr[t].pairs_bad;
        Mo->triples_checked += thr[t].triples_checked;
        Mo->triples_bad += thr[t].triples_bad;
    }
    free(cols);
    free(Gall);
    Mo->passed = (Mo->singles_bad == 0 && Mo->pairs_bad == 0 && Mo->triples_bad == 0);
    Mo->sec = now_sec() - t0;
}

/* ------------------------------------------------------------------------------------ syndrome basis & annihilator */

static int check_matrix_invertible(const syn_t *M, uint32_t sbits) {
    syn_t work[MAX_SBITS];
    memcpy(work, M, (size_t)sbits * sizeof(syn_t));
    uint32_t rank = 0;
    for (uint32_t bit = 0; bit < sbits && rank < sbits; bit++) {
        uint32_t p = rank;
        while (p < sbits && !syn_get(work[p], bit)) p++;
        if (p == sbits) return 0;
        syn_t t = work[p];
        work[p] = work[rank];
        work[rank] = t;
        for (uint32_t q = 0; q < sbits; q++)
            if (q != rank && syn_get(work[q], bit)) work[q] = syn_xor(work[q], work[rank]);
        rank++;
    }
    return rank == sbits;
}

static void apply_basis_change(const syn_t *M, uint32_t sbits, const syn_t *in, uint32_t m, syn_t *out) {
    for (uint32_t c = 0; c < m; c++) {
        syn_t o = {{0, 0, 0}};
        for (uint32_t i = 0; i < sbits; i++)
            if (syn_dot(M[i], in[c])) syn_set(&o, i);
        out[c] = o;
    }
}

static void random_invertible_mix(const syn_t *in, uint32_t m, uint32_t sbits, uint64_t seed, syn_t *out) {
    syn_t M[MAX_SBITS];
    uint64_t mask_w[3];
    for (int q = 0; q < 3; q++) {
        uint32_t lo = (uint32_t)(q * 64);
        mask_w[q] = sbits <= lo ? 0ULL : (sbits >= lo + 64U ? ~0ULL : ((1ULL << (sbits - lo)) - 1ULL));
    }
    for (uint32_t attempt = 0;; attempt++) {
        if (attempt > 2000U) die("could not draw invertible mixing matrix");
        uint64_t st = seed + 0x9e3779b97f4a7c15ULL * (uint64_t)(attempt + 1U);
        for (uint32_t i = 0; i < sbits; i++) {
            M[i].w[0] = splitmix64(&st) & mask_w[0];
            M[i].w[1] = splitmix64(&st) & mask_w[1];
            M[i].w[2] = splitmix64(&st) & mask_w[2];
        }
        if (check_matrix_invertible(M, sbits)) break;
    }
    apply_basis_change(M, sbits, in, m, out);
}

static void build_annihilator_basis(const syn_t *in, uint32_t m, uint32_t sbits, uint32_t n_anch, uint32_t need_zero,
                                    uint64_t seed, syn_t *out, uint32_t *null_dim_out) {
    syn_t rref[MAX_SBITS];
    uint32_t piv_col[MAX_SBITS];
    uint8_t is_piv[MAX_SBITS];
    memset(is_piv, 0, sizeof(is_piv));
    uint32_t rk = 0;
    for (uint32_t i = 0; i < n_anch; i++) {
        syn_t v = in[i]; /* P_anch is positions 0..n_anch-1 */
        for (uint32_t r = 0; r < rk; r++)
            if (syn_get(v, piv_col[r])) v = syn_xor(v, rref[r]);
        uint32_t pc = NONE32;
        for (uint32_t b = 0; b < sbits; b++)
            if (syn_get(v, b)) {
                pc = b;
                break;
            }
        if (pc != NONE32) {
            for (uint32_t r = 0; r < rk; r++)
                if (syn_get(rref[r], pc)) rref[r] = syn_xor(rref[r], v);
            rref[rk] = v;
            piv_col[rk] = pc;
            is_piv[pc] = 1;
            rk++;
        }
    }
    uint32_t nd = sbits - rk;
    if (nd < need_zero) die("P_anch left nullspace dim %u < required %u bits", nd, need_zero);

    syn_t nbasis[MAX_SBITS];
    uint32_t ni = 0;
    for (uint32_t f = 0; f < sbits; f++) {
        if (is_piv[f]) continue;
        syn_t v = {{0, 0, 0}};
        syn_set(&v, f);
        for (uint32_t r = 0; r < rk; r++)
            if (syn_get(rref[r], f)) syn_set(&v, piv_col[r]);
        for (uint32_t i = 0; i < n_anch; i++)
            if (syn_dot(v, in[i])) die("internal error: nullspace basis vector fails orthogonality");
        nbasis[ni++] = v;
    }

    syn_t R[MAX_SBITS];
    uint64_t mask_w[3];
    for (int q = 0; q < 3; q++) {
        uint32_t lo = (uint32_t)(q * 64);
        mask_w[q] = nd <= lo ? 0ULL : (nd >= lo + 64U ? ~0ULL : ((1ULL << (nd - lo)) - 1ULL));
    }
    for (uint32_t attempt = 0;; attempt++) {
        if (attempt > 2000U) die("could not draw invertible nullspace mixing matrix");
        uint64_t st = seed + 0x9e3779b97f4a7c15ULL * (uint64_t)(attempt + 1U);
        for (uint32_t i = 0; i < nd; i++) {
            R[i].w[0] = splitmix64(&st) & mask_w[0];
            R[i].w[1] = splitmix64(&st) & mask_w[1];
            R[i].w[2] = splitmix64(&st) & mask_w[2];
        }
        if (check_matrix_invertible(R, nd)) break;
    }

    syn_t M[MAX_SBITS];
    for (uint32_t i = 0; i < nd; i++) {
        syn_t row = {{0, 0, 0}};
        for (uint32_t j = 0; j < nd; j++)
            if (syn_get(R[i], j)) row = syn_xor(row, nbasis[j]);
        M[i] = row;
    }
    for (uint32_t r = 0; r < rk; r++) {
        syn_t row = {{0, 0, 0}};
        syn_set(&row, piv_col[r]);
        M[nd + r] = row;
    }
    if (!check_matrix_invertible(M, sbits)) die("annihilator matrix M is singular");
    apply_basis_change(M, sbits, in, m, out);

    for (uint32_t i = 0; i < n_anch; i++) {
        syn_t a = out[i];
        for (uint32_t b = 0; b < need_zero; b++)
            if (syn_get(a, b)) die("anchor %u has nonzero annihilated bit %u", i, b);
    }
    if (null_dim_out) *null_dim_out = nd;
}

/* ------------------------------------------------------------------------------------ sorted anchor subset tables */

typedef struct {
    syn_t syn;
    uint64_t ids; /* packed 16-bit positions in P_anch */
} aset_t;

static int aset_cmp(const void *a, const void *b) {
    const aset_t *x = (const aset_t *)a, *y = (const aset_t *)b;
    int c = syn_cmp(x->syn, y->syn);
    if (c != 0) return c;
    return x->ids < y->ids ? -1 : (x->ids > y->ids ? 1 : 0);
}

typedef struct {
    aset_t *arr[5]; /* 1..4 */
    uint32_t cnt[5];
} anch_tables_t;

static void build_anch_tables(const syn_t *syn, uint32_t O, anch_tables_t *AT) {
    memset(AT, 0, sizeof(*AT));
    uint64_t c[5] = {0ULL, (uint64_t)O, binom_u64(O, 2U), binom_u64(O, 3U), binom_u64(O, 4U)};
    for (int r = 1; r <= 4; r++) {
        if (c[r] > (uint64_t)(NONE32 - 1U) || c[r] > (uint64_t)(SIZE_MAX / sizeof(aset_t)))
            die("anchor table C(%u, %d) = %" PRIu64 " exceeds supported 32-bit index limit", O, r, c[r]);
    }
    /* r = 1 */
    AT->cnt[1] = (uint32_t)c[1];
    AT->arr[1] = xmalloc((size_t)(c[1] ? c[1] : 1U) * sizeof(aset_t));
    for (uint32_t i = 0; i < O; i++) AT->arr[1][i] = (aset_t){syn[i], (uint64_t)i};
    qsort(AT->arr[1], AT->cnt[1], sizeof(aset_t), aset_cmp);
    /* r = 2 */
    uint64_t c2 = c[2];
    AT->cnt[2] = (uint32_t)c2;
    AT->arr[2] = xmalloc((size_t)(c2 ? c2 : 1U) * sizeof(aset_t));
    uint32_t p = 0;
    for (uint32_t i = 0; i < O; i++)
        for (uint32_t j = i + 1U; j < O; j++)
            AT->arr[2][p++] = (aset_t){syn_xor(syn[i], syn[j]), (uint64_t)i | ((uint64_t)j << 16)};
    qsort(AT->arr[2], AT->cnt[2], sizeof(aset_t), aset_cmp);
    /* r = 3 */
    uint64_t c3 = c[3];
    AT->cnt[3] = (uint32_t)c3;
    AT->arr[3] = xmalloc((size_t)(c3 ? c3 : 1U) * sizeof(aset_t));
    p = 0;
    for (uint32_t i = 0; i < O; i++)
        for (uint32_t j = i + 1U; j < O; j++) {
            syn_t s2 = syn_xor(syn[i], syn[j]);
            uint64_t id2 = (uint64_t)i | ((uint64_t)j << 16);
            for (uint32_t k = j + 1U; k < O; k++)
                AT->arr[3][p++] = (aset_t){syn_xor(s2, syn[k]), id2 | ((uint64_t)k << 32)};
        }
    qsort(AT->arr[3], AT->cnt[3], sizeof(aset_t), aset_cmp);
    /* r = 4 */
    uint64_t c4 = c[4];
    AT->cnt[4] = (uint32_t)c4;
    AT->arr[4] = xmalloc((size_t)(c4 ? c4 : 1U) * sizeof(aset_t));
    p = 0;
    for (uint32_t i = 0; i < O; i++)
        for (uint32_t j = i + 1U; j < O; j++) {
            syn_t s2 = syn_xor(syn[i], syn[j]);
            uint64_t id2 = (uint64_t)i | ((uint64_t)j << 16);
            for (uint32_t k = j + 1U; k < O; k++) {
                syn_t s3 = syn_xor(s2, syn[k]);
                uint64_t id3 = id2 | ((uint64_t)k << 32);
                for (uint32_t l = k + 1U; l < O; l++)
                    AT->arr[4][p++] = (aset_t){syn_xor(s3, syn[l]), id3 | ((uint64_t)l << 48)};
            }
        }
    qsort(AT->arr[4], AT->cnt[4], sizeof(aset_t), aset_cmp);
}

static void free_anch_tables(anch_tables_t *AT) {
    for (int r = 1; r <= 4; r++) free(AT->arr[r]);
}

/* ------------------------------------------------------------------------------------ search context */

typedef struct {
    uint32_t m, sbits;
    const uint64_t *labels;
    size_t nw_lbl;
    const uint32_t *pos2col;
    uint32_t n_anchor;
    const uint32_t *anchor_pos;
    const uint8_t *is_anchor;
    syn_t *syn;
    /* active column slice [col_lo .. m-1] for pair blocks (0 in standard mode, n_anchor in ann_mode) */
    uint32_t col_lo;
    uint32_t B, NB, key_bits;
    uint64_t *skey;
    uint32_t *sbeta, *sstart, *sidx;
    size_t n_pairs;
    uint32_t *bstart;
    uint64_t *pk;
    uint32_t *pf;
    uint16_t *pi, *pj;
    /* anchored search mode */
    int t, qlo, qhi, self_q, tampered;
    int ann_mode;
    const anch_tables_t *AT;
    uint32_t fwmask, pb_bits;
    /* raw recheck */
    const uint64_t *raw_rows;
    uint32_t raw_n_rows;
    size_t raw_nw;
} sctx_t;

typedef struct {
    uint64_t acc[MAXW + 1], harm[MAXW + 1];
    int has_wit[MAXW + 1];
    uint32_t wit[MAXW + 1][MAXW];
} counts_t;

static void pairs_free(sctx_t *S) {
    free(S->skey);
    free(S->sbeta);
    free(S->sstart);
    free(S->sidx);
    free(S->bstart);
    free(S->pk);
    free(S->pf);
    free(S->pi);
    free(S->pj);
    S->skey = NULL;
    S->sbeta = NULL;
    S->sstart = NULL;
    S->sidx = NULL;
    S->bstart = NULL;
    S->pk = NULL;
    S->pf = NULL;
    S->pi = NULL;
    S->pj = NULL;
}

/* Build single and pair blocks on positions [col_lo .. m - 1]. */
static void pairs_build(sctx_t *S, uint32_t col_lo, uint32_t B, uint32_t key_bits) {
    if (B == 0U || B > 24U || B > S->sbits) die("invalid pass bits %u for sbits %u", B, S->sbits);
    if (key_bits > 64U || B + key_bits > S->sbits)
        die("invalid key bits %u for pass bits %u and sbits %u", key_bits, B, S->sbits);
    uint32_t m = S->m, NB = 1U << B;
    S->col_lo = col_lo;
    S->B = B;
    S->NB = NB;
    S->key_bits = key_bits;
    S->skey = xmalloc((size_t)m * sizeof(uint64_t));
    S->sbeta = xmalloc((size_t)m * sizeof(uint32_t));
    for (uint32_t p = 0; p < m; p++) {
        S->sbeta[p] = (uint32_t)syn_slice(S->syn[p], 0U, B);
        S->skey[p] = key_bits ? syn_slice(S->syn[p], B, key_bits) : 0ULL;
    }
    S->sstart = xcalloc((size_t)NB + 1U, sizeof(uint32_t));
    S->sidx = xmalloc((size_t)(m - col_lo + 1U) * sizeof(uint32_t));
    for (uint32_t p = col_lo; p < m; p++) S->sstart[S->sbeta[p] + 1U]++;
    for (uint32_t b = 0; b < NB; b++) S->sstart[b + 1U] += S->sstart[b];
    uint32_t *cur = xmalloc((size_t)NB * sizeof(uint32_t));
    memcpy(cur, S->sstart, (size_t)NB * sizeof(uint32_t));
    for (uint32_t p = col_lo; p < m; p++) S->sidx[cur[S->sbeta[p]]++] = p;

    uint32_t nm = m - col_lo;
    size_t np = (size_t)nm * (size_t)(nm > 0U ? nm - 1U : 0U) / 2U;
    if (np >= 0xFFFFFFFFULL) die("too many column pairs");
    S->n_pairs = np;
    S->bstart = xcalloc((size_t)NB + 1U, sizeof(uint32_t));
    for (uint32_t i = col_lo; i < m; i++)
        for (uint32_t j = i + 1U; j < m; j++) S->bstart[(S->sbeta[i] ^ S->sbeta[j]) + 1U]++;
    for (uint32_t b = 0; b < NB; b++) S->bstart[b + 1U] += S->bstart[b];
    memcpy(cur, S->bstart, (size_t)NB * sizeof(uint32_t));
    S->pk = xmalloc((np ? np : 1U) * sizeof(uint64_t));
    S->pf = xmalloc((np ? np : 1U) * sizeof(uint32_t));
    S->pi = xmalloc((np ? np : 1U) * sizeof(uint16_t));
    S->pj = xmalloc((np ? np : 1U) * sizeof(uint16_t));
    for (uint32_t ii = m; ii-- > col_lo;) {
        for (uint32_t j = ii + 1U; j < m; j++) {
            uint32_t idx = cur[S->sbeta[ii] ^ S->sbeta[j]]++;
            uint64_t key = S->skey[ii] ^ S->skey[j];
            S->pk[idx] = key;
            S->pf[idx] = (uint32_t)key;
            S->pi[idx] = (uint16_t)ii;
            S->pj[idx] = (uint16_t)j;
        }
    }
    free(cur);
}

static int set_is_harmful(const sctx_t *S, const uint32_t *pos, int cnt) {
    if (!S->labels) return 1;
    for (size_t w = 0; w < S->nw_lbl; w++) {
        uint64_t x = 0;
        for (int a = 0; a < cnt; a++) x ^= S->labels[(size_t)S->pos2col[pos[a]] * S->nw_lbl + w];
        if (x) return 1;
    }
    return 0;
}

static void raw_recheck(const sctx_t *S, const uint32_t *pos, int cnt) {
    if (S->tampered || !S->raw_rows) return;
    for (uint32_t r = 0; r < S->raw_n_rows; r++) {
        const uint64_t *row = S->raw_rows + (size_t)r * S->raw_nw;
        int par = 0;
        for (int a = 0; a < cnt; a++) par ^= bget(row, S->pos2col[pos[a]]);
        if (par) die("internal error: zero-syndrome set fails raw G0 check at row %u", r);
    }
}

static void record_set(const sctx_t *S, counts_t *C, int weight, const uint32_t *pos) {
    raw_recheck(S, pos, weight);
    C->acc[weight]++;
    if (set_is_harmful(S, pos, weight)) {
        C->harm[weight]++;
        if (!C->has_wit[weight]) {
            C->has_wit[weight] = 1;
            for (int a = 0; a < weight; a++) C->wit[weight][a] = S->pos2col[pos[a]];
        }
    }
}

/* Match all r-subsets (1 <= r <= 8) of P_anch with syndrome == target, combined with r_pos[0..u-1] (in P_rest). */
static void match_anch_r(const sctx_t *S, counts_t *C, int r, syn_t target, const uint32_t *r_pos, int u) {
    const anch_tables_t *AT = S->AT;
    uint32_t pos[MAXW];
    if (r <= 4) {
        const aset_t *arr = AT->arr[r];
        uint32_t lo = 0, hi = AT->cnt[r];
        while (lo < hi) {
            uint32_t mid = lo + ((hi - lo) >> 1);
            if (syn_cmp(arr[mid].syn, target) < 0) lo = mid + 1U;
            else hi = mid;
        }
        for (; lo < AT->cnt[r] && syn_eq(arr[lo].syn, target); lo++) {
            uint64_t ids = arr[lo].ids;
            for (int a = 0; a < r; a++) pos[a] = (uint32_t)((ids >> (16 * a)) & 0xFFFFU);
            for (int a = 0; a < u; a++) pos[r + a] = r_pos[a];
            record_set(S, C, r + u, pos);
        }
        return;
    }
    /* r in {5, 6, 7, 8}: split A = A_lo < A_hi with |A_lo| = r - 4, |A_hi| = 4. */
    int rlo = r - 4;
    const aset_t *alo = AT->arr[rlo], *ahi = AT->arr[4];
    uint32_t nlo = AT->cnt[rlo], nhi = AT->cnt[4];
    for (uint32_t i = 0; i < nlo; i++) {
        uint64_t lid = alo[i].ids;
        uint32_t lmax = (uint32_t)((lid >> (16 * (rlo - 1))) & 0xFFFFU);
        syn_t need = syn_xor(target, alo[i].syn);
        uint32_t lo = 0, hi = nhi;
        while (lo < hi) {
            uint32_t mid = lo + ((hi - lo) >> 1);
            if (syn_cmp(ahi[mid].syn, need) < 0) lo = mid + 1U;
            else hi = mid;
        }
        for (; lo < nhi && syn_eq(ahi[lo].syn, need); lo++) {
            uint64_t hid = ahi[lo].ids;
            uint32_t hmin = (uint32_t)(hid & 0xFFFFU);
            if (hmin <= lmax) continue;
            for (int a = 0; a < rlo; a++) pos[a] = (uint32_t)((lid >> (16 * a)) & 0xFFFFU);
            for (int a = 0; a < 4; a++) pos[rlo + a] = (uint32_t)((hid >> (16 * a)) & 0xFFFFU);
            for (int a = 0; a < u; a++) pos[r + a] = r_pos[a];
            record_set(S, C, r + u, pos);
        }
    }
}

/* ------------------------------------------------------------------------------------ weights 1..4 */

typedef struct {
    uint64_t key;
    uint32_t idx;
} kidx_t;

static int kidx_cmp(const void *a, const void *b) {
    const kidx_t *x = (const kidx_t *)a, *y = (const kidx_t *)b;
    if (x->key != y->key) return x->key < y->key ? -1 : 1;
    return x->idx < y->idx ? -1 : (x->idx > y->idx ? 1 : 0);
}

typedef struct {
    syn_t s;
    uint32_t pos;
} sps_t;

static int sps_cmp(const void *a, const void *b) {
    const sps_t *x = (const sps_t *)a, *y = (const sps_t *)b;
    int c = syn_cmp(x->s, y->s);
    if (c != 0) return c;
    return x->pos < y->pos ? -1 : (x->pos > y->pos ? 1 : 0);
}

static void low_weights(const sctx_t *S, int maxw, counts_t *C) {
    uint32_t m = S->m, pos[4];
    for (uint32_t p = 0; p < m; p++)
        if (syn_is_zero(S->syn[p])) {
            pos[0] = p;
            record_set(S, C, 1, pos);
        }
    if (maxw < 2) return;
    sps_t *srt = xmalloc((size_t)m * sizeof(sps_t));
    for (uint32_t p = 0; p < m; p++) srt[p] = (sps_t){S->syn[p], p};
    qsort(srt, m, sizeof(sps_t), sps_cmp);
    for (uint32_t a = 0; a < m;) {
        uint32_t b = a + 1U;
        while (b < m && syn_eq(srt[b].s, srt[a].s)) b++;
        for (uint32_t u = a; u < b; u++)
            for (uint32_t v = u + 1U; v < b; v++) {
                pos[0] = srt[u].pos;
                pos[1] = srt[v].pos;
                record_set(S, C, 2, pos);
            }
        a = b;
    }
    free(srt);
    if (maxw < 3) return;
    counts_t raw;
    memset(&raw, 0, sizeof(raw));
    for (uint32_t s = 0; s < m; s++) {
        uint32_t b = S->sbeta[s];
        for (uint32_t idx = S->bstart[b]; idx < S->bstart[b + 1U]; idx++) {
            if (S->pk[idx] != S->skey[s]) continue;
            uint32_t i = S->pi[idx], j = S->pj[idx];
            if (i == s || j == s) continue;
            if (!syn_is_zero(syn_xor(S->syn[s], syn_xor(S->syn[i], S->syn[j])))) continue;
            pos[0] = s;
            pos[1] = i;
            pos[2] = j;
            record_set(S, &raw, 3, pos);
        }
    }
    if (raw.acc[3] % 3U || raw.harm[3] % 3U) die("weight-3 split counts not divisible by 3");
    C->acc[3] = raw.acc[3] / 3U;
    C->harm[3] = raw.harm[3] / 3U;
    C->has_wit[3] = raw.has_wit[3];
    memcpy(C->wit[3], raw.wit[3], sizeof(raw.wit[3]));
    if (maxw < 4) return;
    uint32_t maxblk = 0;
    for (uint32_t b = 0; b < S->NB; b++)
        if (S->bstart[b + 1U] - S->bstart[b] > maxblk) maxblk = S->bstart[b + 1U] - S->bstart[b];
    kidx_t *ks = xmalloc((size_t)(maxblk ? maxblk : 1U) * sizeof(kidx_t));
    for (uint32_t b = 0; b < S->NB; b++) {
        uint32_t bs = S->bstart[b], len = S->bstart[b + 1U] - bs;
        for (uint32_t u = 0; u < len; u++) ks[u] = (kidx_t){S->pk[bs + u], bs + u};
        qsort(ks, len, sizeof(kidx_t), kidx_cmp);
        for (uint32_t a = 0; a < len;) {
            uint32_t e = a + 1U;
            while (e < len && ks[e].key == ks[a].key) e++;
            for (uint32_t u = a; u < e; u++)
                for (uint32_t v = u + 1U; v < e; v++) {
                    uint32_t i1 = S->pi[ks[u].idx], j1 = S->pj[ks[u].idx], i2 = S->pi[ks[v].idx], j2 = S->pj[ks[v].idx];
                    if (i1 == i2 || i1 == j2 || j1 == i2 || j1 == j2) continue;
                    syn_t s4 = syn_xor(syn_xor(S->syn[i1], S->syn[j1]), syn_xor(S->syn[i2], S->syn[j2]));
                    if (!syn_is_zero(s4)) continue;
                    pos[0] = i1;
                    pos[1] = j1;
                    pos[2] = i2;
                    pos[3] = j2;
                    record_set(S, &raw, 4, pos);
                }
            a = e;
        }
    }
    free(ks);
    if (raw.acc[4] % 3U || raw.harm[4] % 3U) die("weight-4 split counts not divisible by 3");
    C->acc[4] = raw.acc[4] / 3U;
    C->harm[4] = raw.harm[4] / 3U;
    C->has_wit[4] = raw.has_wit[4];
    memcpy(C->wit[4], raw.wit[4], sizeof(raw.wit[4]));
}

/* ------------------------------------------------------------------------------------ anchored & annihilator workers */

typedef struct {
    uint64_t key, ids;
} rec_t;

typedef struct {
    const sctx_t *S;
    atomic_uint *next;
    uint8_t *pass_done;
    rec_t *rec, *srt;
    size_t cap;
    uint32_t *pref, *cur;
    uint64_t *bm;
    counts_t C;
    uint64_t table_items, queries[4];
    uint32_t passes;
    int err, completed;
    atomic_uint *done;
    int progress;
    double t0;
} thr_t;

static inline void filter_set(uint64_t *bm, uint32_t f, uint32_t wmask) {
    bm[f & wmask] |= (1ULL << ((f >> 20) & 63U)) | (1ULL << ((f >> 26) & 63U));
}

static inline int filter_test(const uint64_t *bm, uint32_t f, uint32_t wmask) {
    uint64_t mk = (1ULL << ((f >> 20) & 63U)) | (1ULL << ((f >> 26) & 63U));
    return (bm[f & wmask] & mk) == mk;
}

static int rec_reserve(thr_t *T, size_t need) {
    if (need <= T->cap) return 0;
    size_t ncap = T->cap * 3U / 2U + 65536U;
    if (ncap < need) ncap = need + 65536U;
    rec_t *nr = realloc(T->rec, ncap * sizeof(rec_t));
    if (!nr) return -1;
    T->rec = nr;
    rec_t *ns = realloc(T->srt, ncap * sizeof(rec_t));
    if (!ns) return -1;
    T->srt = ns;
    T->cap = ncap;
    return 0;
}

static inline int rec_before(uint64_t ka, uint64_t kb, uint32_t b1) {
    uint32_t da = (uint32_t)(ka >> b1) & 0xFFFFU, db = (uint32_t)(kb >> b1) & 0xFFFFU;
    return da != db ? da < db : ka < kb;
}

static void confirm_hit_std(const sctx_t *S, thr_t *T, int weight, uint32_t pa, uint32_t ks, uint32_t pidx, uint64_t ids) {
    uint32_t pos[MAXW], qmax = pa;
    int n = 0;
    pos[n++] = pa;
    if (ks != NONE32) {
        pos[n++] = ks;
        qmax = ks;
    }
    if (pidx != NONE32) {
        pos[n++] = S->pi[pidx];
        pos[n++] = S->pj[pidx];
        qmax = S->pj[pidx];
    }
    if ((uint32_t)(ids & 0xFFFFU) <= qmax) return;
    for (int u = 0; u < S->t; u++) pos[n++] = (uint32_t)((ids >> (16 * u)) & 0xFFFFU);
    if (n != weight) die("internal error: weight bookkeeping");
    syn_t sum = {{0, 0, 0}};
    for (int a = 0; a < n; a++) sum = syn_xor(sum, S->syn[pos[a]]);
    if (!syn_is_zero(sum)) return;
    record_set(S, &T->C, weight, pos);
}

static void lookup_key_std(const sctx_t *S, thr_t *T, uint64_t key, int weight, uint32_t pa, uint32_t ks, uint32_t pidx) {
    uint32_t b1 = S->pb_bits, b = (uint32_t)(key & (uint64_t)((1U << b1) - 1U));
    uint32_t lo = T->pref[b], end = T->pref[b + 1U], hi = end;
    while (lo < hi) {
        uint32_t mid = lo + ((hi - lo) >> 1);
        if (rec_before(T->srt[mid].key, key, b1)) lo = mid + 1U;
        else hi = mid;
    }
    for (; lo < end && T->srt[lo].key == key; lo++) confirm_hit_std(S, T, weight, pa, ks, pidx, T->srt[lo].ids);
}

static void confirm_pair_std(const sctx_t *S, thr_t *T, uint64_t a, uint64_t b) {
    int t = S->t;
    uint32_t amin = (uint32_t)(a & 0xFFFFU), amax = (uint32_t)((a >> (16 * (t - 1))) & 0xFFFFU), bmin = (uint32_t)(b & 0xFFFFU);
    if (!S->is_anchor[amin] || bmin <= amax) return;
    uint32_t pos[MAXW];
    syn_t sum = {{0, 0, 0}};
    for (int u = 0; u < t; u++) {
        pos[u] = (uint32_t)((a >> (16 * u)) & 0xFFFFU);
        pos[t + u] = (uint32_t)((b >> (16 * u)) & 0xFFFFU);
    }
    for (int u = 0; u < 2 * t; u++) sum = syn_xor(sum, S->syn[pos[u]]);
    if (!syn_is_zero(sum)) return;
    record_set(S, &T->C, 2 * t, pos);
}

/* Annihilator mode: lookup a 1-, 2-, or 3-subset R_lo of P_rest against sorted P_rest 4-sets R_hi (max(R_lo) < min(R_hi)). */
static void lookup_ann_rest(const sctx_t *S, thr_t *T, uint64_t key, const uint32_t *rlo, int nlo) {
    uint32_t b1 = S->pb_bits, b = (uint32_t)(key & (uint64_t)((1U << b1) - 1U));
    uint32_t lo = T->pref[b], end = T->pref[b + 1U], hi = end;
    while (lo < hi) {
        uint32_t mid = lo + ((hi - lo) >> 1);
        if (rec_before(T->srt[mid].key, key, b1)) lo = mid + 1U;
        else hi = mid;
    }
    uint32_t qmax = rlo[nlo - 1];
    for (; lo < end && T->srt[lo].key == key; lo++) {
        uint64_t ids = T->srt[lo].ids;
        if ((uint32_t)(ids & 0xFFFFU) <= qmax) continue;
        uint32_t rpos[8];
        syn_t diff = {{0, 0, 0}};
        for (int a = 0; a < nlo; a++) {
            rpos[a] = rlo[a];
            diff = syn_xor(diff, S->syn[rlo[a]]);
        }
        for (int a = 0; a < 4; a++) {
            uint32_t c = (uint32_t)((ids >> (16 * a)) & 0xFFFFU);
            rpos[nlo + a] = c;
            diff = syn_xor(diff, S->syn[c]);
        }
        int u = nlo + 4; /* u in {5, 6, 7} -> w=8 needs r=8-u, w=9 needs r=9-u */
        match_anch_r(S, &T->C, 8 - u, diff, rpos, u);
        match_anch_r(S, &T->C, 9 - u, diff, rpos, u);
    }
}

static void confirm_pair_ann(const sctx_t *S, thr_t *T, uint64_t a, uint64_t b) {
    uint32_t amax = (uint32_t)((a >> 48) & 0xFFFFU), bmin = (uint32_t)(b & 0xFFFFU);
    if (bmin <= amax) return;
    uint32_t rpos[8];
    syn_t diff = {{0, 0, 0}};
    for (int u = 0; u < 4; u++) {
        rpos[u] = (uint32_t)((a >> (16 * u)) & 0xFFFFU);
        rpos[4 + u] = (uint32_t)((b >> (16 * u)) & 0xFFFFU);
        diff = syn_xor(diff, syn_xor(S->syn[rpos[u]], S->syn[rpos[4 + u]]));
    }
    /* u = 8 in P_rest -> w = 9 needs r = 1 anchor! */
    match_anch_r(S, &T->C, 1, diff, rpos, 8);
}

static void self_join(const sctx_t *S, thr_t *T, size_t cnt, uint32_t pass) {
    uint32_t npb = 1U << S->pb_bits;
    if (!S->ann_mode) {
        uint64_t starts = 0;
        for (size_t i = 0; i < cnt; i++) starts += S->is_anchor[T->srt[i].ids & 0xFFFFU];
        T->queries[S->self_q] += starts;
    }
    for (uint32_t b = 0; b < npb; b++) {
        uint32_t e = T->pref[b + 1U];
        for (uint32_t u = T->pref[b]; u < e;) {
            uint32_t v = u + 1U;
            while (v < e && T->srt[v].key == T->srt[u].key) v++;
            if (S->ann_mode && pass == 0U && T->srt[u].key == 0ULL) {
                /* u_rest = 4 with pass == 0 and key == 0 -> w = 8 (r = 4) and w = 9 (r = 5)! */
                for (uint32_t x = u; x < v; x++) {
                    uint64_t ids = T->srt[x].ids;
                    uint32_t rpos[4];
                    syn_t rsyn = {{0, 0, 0}};
                    for (int a = 0; a < 4; a++) {
                        rpos[a] = (uint32_t)((ids >> (16 * a)) & 0xFFFFU);
                        rsyn = syn_xor(rsyn, S->syn[rpos[a]]);
                    }
                    match_anch_r(S, &T->C, 4, rsyn, rpos, 4);
                    match_anch_r(S, &T->C, 5, rsyn, rpos, 4);
                }
            }
            for (uint32_t x = u; x + 1U < v; x++) {
                for (uint32_t y = x + 1U; y < v; y++) {
                    if (S->ann_mode) {
                        confirm_pair_ann(S, T, T->srt[x].ids, T->srt[y].ids);
                        confirm_pair_ann(S, T, T->srt[y].ids, T->srt[x].ids);
                    } else {
                        confirm_pair_std(S, T, T->srt[x].ids, T->srt[y].ids);
                        confirm_pair_std(S, T, T->srt[y].ids, T->srt[x].ids);
                    }
                }
            }
            u = v;
        }
    }
}

static inline uint64_t scan_pairs_std(const sctx_t *S, thr_t *T, uint32_t blk, uint32_t thr, uint64_t kk, int weight, uint32_t pa, uint32_t ks) {
    const uint16_t *pi = S->pi;
    const uint32_t *pf = S->pf;
    const uint64_t *bm = T->bm;
    uint32_t bs = S->bstart[blk], be = S->bstart[blk + 1U], idx = bs, fb = (uint32_t)kk, wmask = S->fwmask;
    for (; idx < be && pi[idx] > thr; idx++) {
        if (filter_test(bm, fb ^ pf[idx], wmask)) lookup_key_std(S, T, kk ^ S->pk[idx], weight, pa, ks, idx);
    }
    return (uint64_t)(idx - bs);
}

static void do_pass(const sctx_t *S, thr_t *T, uint32_t pass) {
    uint32_t m = S->m, wmask = S->fwmask;
    const uint16_t *pi = S->pi, *pj = S->pj;
    const uint64_t *pk = S->pk;
    size_t cnt = 0;
    memset(T->bm, 0, ((size_t)wmask + 1U) * sizeof(uint64_t));

    if (S->t == 2) {
        uint32_t bs = S->bstart[pass], be = S->bstart[pass + 1U];
        if (rec_reserve(T, (size_t)(be - bs)) != 0) {
            T->err = 1;
            return;
        }
        for (uint32_t idx = bs; idx < be; idx++) {
            T->rec[cnt].key = pk[idx];
            T->rec[cnt].ids = (uint64_t)pi[idx] | ((uint64_t)pj[idx] << 16);
            cnt++;
            filter_set(T->bm, (uint32_t)pk[idx], wmask);
        }
    } else if (S->t == 3) {
        for (uint32_t k = S->col_lo; k < m; k++) {
            uint32_t blk = pass ^ S->sbeta[k], bs = S->bstart[blk], be = S->bstart[blk + 1U];
            if (k + 2U < m) {
                uint32_t nb = S->bstart[pass ^ S->sbeta[k + 2U]];
                __builtin_prefetch(pi + nb);
                __builtin_prefetch(pk + nb);
            }
            if (rec_reserve(T, cnt + (size_t)(be - bs)) != 0) {
                T->err = 1;
                return;
            }
            uint64_t kk = S->skey[k];
            for (uint32_t idx = bs; idx < be && pi[idx] > k; idx++) {
                uint64_t key = kk ^ pk[idx];
                T->rec[cnt].key = key;
                T->rec[cnt].ids = (uint64_t)k | ((uint64_t)pi[idx] << 16) | ((uint64_t)pj[idx] << 32);
                cnt++;
                filter_set(T->bm, (uint32_t)key, wmask);
            }
        }
    } else {
        for (uint32_t qa = 0; qa < S->NB; qa++) {
            uint32_t blk = pass ^ qa, bs = S->bstart[blk], be = S->bstart[blk + 1U];
            if (bs == be) continue;
            for (uint32_t a = S->bstart[qa]; a < S->bstart[qa + 1U]; a++) {
                if (rec_reserve(T, cnt + (size_t)(be - bs)) != 0) {
                    T->err = 1;
                    return;
                }
                uint64_t ka = pk[a];
                uint32_t ja = pj[a];
                uint64_t ida = (uint64_t)pi[a] | ((uint64_t)ja << 16);
                for (uint32_t idx = bs; idx < be && pi[idx] > ja; idx++) {
                    uint64_t key = ka ^ pk[idx];
                    T->rec[cnt].key = key;
                    T->rec[cnt].ids = ida | ((uint64_t)pi[idx] << 32) | ((uint64_t)pj[idx] << 48);
                    cnt++;
                    filter_set(T->bm, (uint32_t)key, wmask);
                }
            }
        }
    }
    T->table_items += (uint64_t)cnt;
    if (cnt >= 0xFFFFFFFFULL) {
        T->err = 1;
        return;
    }

    uint32_t b1 = S->pb_bits, npb = 1U << b1, pbmask = npb - 1U;
    memset(T->pref, 0, ((size_t)npb + 1U) * sizeof(uint32_t));
    for (size_t i = 0; i < cnt; i++) T->pref[(uint32_t)(T->rec[i].key & pbmask) + 1U]++;
    for (uint32_t b = 0; b < npb; b++) {
        T->pref[b + 1U] += T->pref[b];
        T->cur[b] = T->pref[b];
    }
    for (size_t i = 0; i < cnt; i++) T->srt[T->cur[(uint32_t)(T->rec[i].key & pbmask)]++] = T->rec[i];
    for (uint32_t b = 0; b < npb; b++) {
        uint32_t s = T->pref[b], e = T->pref[b + 1U], len = e - s;
        if (len < 2U) continue;
        rec_t *bk = T->srt + s, *sc = T->rec;
        if (len > 48U) {
            uint32_t c8[257];
            memset(c8, 0, sizeof(c8));
            for (uint32_t i = 0; i < len; i++) c8[((bk[i].key >> b1) & 0xFFU) + 1U]++;
            for (uint32_t v = 0; v < 256U; v++) c8[v + 1U] += c8[v];
            for (uint32_t i = 0; i < len; i++) sc[c8[(bk[i].key >> b1) & 0xFFU]++] = bk[i];
            memset(c8, 0, sizeof(c8));
            for (uint32_t i = 0; i < len; i++) c8[((sc[i].key >> (b1 + 8U)) & 0xFFU) + 1U]++;
            for (uint32_t v = 0; v < 256U; v++) c8[v + 1U] += c8[v];
            for (uint32_t i = 0; i < len; i++) bk[c8[(sc[i].key >> (b1 + 8U)) & 0xFFU]++] = sc[i];
        }
        for (uint32_t i = 1; i < len; i++) {
            rec_t v = bk[i];
            uint32_t j = i;
            while (j > 0U && rec_before(v.key, bk[j - 1U].key, b1)) {
                bk[j] = bk[j - 1U];
                j--;
            }
            bk[j] = v;
        }
    }

    if (S->self_q >= 0) self_join(S, T, cnt, pass);

    if (S->ann_mode) {
        /* Scan all 1-, 2-, and 3-subsets of P_rest with pass_bits == pass! */
        uint32_t rlo[3];
        /* 1-subsets of P_rest */
        for (uint32_t u = S->sstart[pass]; u < S->sstart[pass + 1U]; u++) {
            uint32_t c = S->sidx[u];
            uint64_t key = S->skey[c];
            rlo[0] = c;
            T->queries[0]++;
            if (pass == 0U && key == 0ULL) {
                match_anch_r(S, &T->C, 7, S->syn[c], rlo, 1);
                match_anch_r(S, &T->C, 8, S->syn[c], rlo, 1);
            }
            if (filter_test(T->bm, (uint32_t)key, wmask)) lookup_ann_rest(S, T, key, rlo, 1);
        }
        /* 2-subsets of P_rest */
        for (uint32_t idx = S->bstart[pass]; idx < S->bstart[pass + 1U]; idx++) {
            uint64_t key = pk[idx];
            rlo[0] = pi[idx];
            rlo[1] = pj[idx];
            T->queries[1]++;
            if (pass == 0U && key == 0ULL) {
                syn_t s2 = syn_xor(S->syn[rlo[0]], S->syn[rlo[1]]);
                match_anch_r(S, &T->C, 6, s2, rlo, 2);
                match_anch_r(S, &T->C, 7, s2, rlo, 2);
            }
            if (filter_test(T->bm, (uint32_t)key, wmask)) lookup_ann_rest(S, T, key, rlo, 2);
        }
        /* 3-subsets of P_rest */
        for (uint32_t k = S->col_lo; k < m; k++) {
            uint32_t blk = pass ^ S->sbeta[k], bs = S->bstart[blk], be = S->bstart[blk + 1U];
            uint64_t kk = S->skey[k];
            uint32_t fb = (uint32_t)kk;
            rlo[0] = k;
            uint32_t idx = bs;
            for (; idx < be && pi[idx] > k; idx++) {
                uint64_t key = kk ^ pk[idx];
                if (pass == 0U && key == 0ULL) {
                    rlo[1] = pi[idx];
                    rlo[2] = pj[idx];
                    syn_t s3 = syn_xor(S->syn[k], syn_xor(S->syn[rlo[1]], S->syn[rlo[2]]));
                    match_anch_r(S, &T->C, 5, s3, rlo, 3);
                    match_anch_r(S, &T->C, 6, s3, rlo, 3);
                }
                if (filter_test(T->bm, fb ^ S->pf[idx], wmask)) {
                    rlo[1] = pi[idx];
                    rlo[2] = pj[idx];
                    lookup_ann_rest(S, T, key, rlo, 3);
                }
            }
            T->queries[2] += (uint64_t)(idx - bs);
        }
        return;
    }

    int t = S->t;
    for (uint32_t ai = 0; ai < S->n_anchor; ai++) {
        uint32_t pa = S->anchor_pos[ai], tgt = pass ^ S->sbeta[pa];
        uint64_t ka = S->skey[pa];
        if (S->qlo <= 0 && S->qhi >= 0 && tgt == 0U) {
            T->queries[0]++;
            if (filter_test(T->bm, (uint32_t)ka, wmask)) lookup_key_std(S, T, ka, 1 + t, pa, NONE32, NONE32);
        }
        if (S->qlo <= 1 && S->qhi >= 1 && S->self_q != 1) {
            for (uint32_t u = S->sstart[tgt]; u < S->sstart[tgt + 1U]; u++) {
                uint32_t k = S->sidx[u];
                if (k <= pa) continue;
                T->queries[1]++;
                uint64_t key = ka ^ S->skey[k];
                if (filter_test(T->bm, (uint32_t)key, wmask)) lookup_key_std(S, T, key, 2 + t, pa, k, NONE32);
            }
        }
        if (S->qlo <= 2 && S->qhi >= 2 && S->self_q != 2) T->queries[2] += scan_pairs_std(S, T, tgt, pa, ka, 3 + t, pa, NONE32);
        if (S->qlo <= 3 && S->qhi >= 3 && S->self_q != 3) {
            for (uint32_t k = pa + 1U; k < m; k++) {
                if (k + 3U < m) {
                    uint32_t nb = S->bstart[tgt ^ S->sbeta[k + 3U]];
                    __builtin_prefetch(pi + nb);
                    __builtin_prefetch(S->pf + nb);
                }
                T->queries[3] += scan_pairs_std(S, T, tgt ^ S->sbeta[k], k, ka ^ S->skey[k], 4 + t, pa, k);
            }
        }
    }
}

static void *mitm_pass_worker(void *arg) {
    thr_t *T = (thr_t *)arg;
    const sctx_t *S = T->S;
    uint32_t npb = 1U << S->pb_bits;
    T->cap = 0;
    T->rec = NULL;
    T->srt = NULL;
    T->pref = malloc(((size_t)npb + 1U) * sizeof(uint32_t));
    T->cur = malloc((size_t)npb * sizeof(uint32_t));
    T->bm = malloc(((size_t)S->fwmask + 1U) * sizeof(uint64_t));
    if (!T->pref || !T->cur || !T->bm) T->err = 1;
    while (!T->err) {
        uint32_t p = atomic_fetch_add(T->next, 1U);
        if (p >= S->NB) break;
        do_pass(S, T, p);
        if (T->err) break;
        T->pass_done[p]++;
        T->passes++;
        uint32_t d = atomic_fetch_add(T->done, 1U) + 1U, step = S->NB >= 20U ? S->NB / 20U : 1U;
        if (T->progress && (d % step == 0U || d == S->NB))
            fprintf(stderr, "progress: %u of %u passes after %.0f s\n", d, S->NB, now_sec() - T->t0);
    }
    free(T->rec);
    free(T->srt);
    free(T->pref);
    free(T->cur);
    free(T->bm);
    if (!T->err) T->completed = 1;
    return NULL;
}

typedef struct {
    int ran, t;
    uint32_t pass_bits, filter_bits;
    uint64_t table_items, table_expected, queries[4], queries_expected[4];
    int ann_ran;
    uint32_t ann_rest_cols, ann_key_bits, ann_null_dim;
    uint64_t ann_table_items, ann_table_expected;
    uint64_t ann_rest_queries[3], ann_rest_queries_expected[3];
    double sec;
} anch_stats_t;

static uint32_t pick_pass_bits(uint32_t ncols, int t, uint32_t sbits, uint32_t opt) {
    uint64_t total = binom_u64(ncols, (uint32_t)t);
    uint64_t npairs = (uint64_t)ncols * (uint64_t)(ncols > 0U ? ncols - 1U : 0U) / 2U;
    uint32_t tb = ceil_log2_u64(total), B = tb > 19U ? tb - 19U : 1U;
    uint32_t pl = ceil_log2_u64(npairs + 1U), bmax = pl > 6U ? pl - 6U : 1U;
    if (B > bmax) B = bmax;
    if (B > 20U) B = 20U;
    if (opt) B = opt;
    if (B >= sbits) B = sbits > 2U ? sbits - 2U : 1U;
    if (B < 1U || B > 24U) die("pass bits out of range");
    return B;
}

static void run_anchored_stage(sctx_t *S, int W, int nt, uint32_t pass_bits_opt, uint32_t filter_bits_opt, int progress, counts_t *C,
                               anch_stats_t *St) {
    uint32_t m = S->m;
    int t = W >= 8 ? 4 : (W >= 6 ? 3 : 2);
    if (m < (uint32_t)(t + 2)) die("too few columns for anchored search");
    S->t = t;
    S->qlo = 5 - 1 - t;
    S->qhi = W - 1 - t;
    S->self_q = (S->qlo <= t - 1 && t - 1 <= S->qhi) ? t - 1 : -1;
    S->ann_mode = 0;

    uint32_t B = pick_pass_bits(m, t, S->sbits, pass_bits_opt);
    uint32_t key_bits = S->sbits > B ? S->sbits - B : 0U;
    if (key_bits > 64U) key_bits = 64U;
    uint64_t total = binom_u64(m, (uint32_t)t);
    uint64_t mean = total >> B;
    uint32_t fb = ceil_log2_u64(mean + 1U) + 5U;
    if (fb < 12U) fb = 12U;
    if (fb > 26U) fb = 26U;
    if (filter_bits_opt) fb = filter_bits_opt;
    if (fb < 7U || fb > 26U) die("filter bits out of range");
    S->fwmask = (1U << (fb - 6U)) - 1U;
    uint32_t pl2 = ceil_log2_u64(mean + 1U), pb = pl2 > 11U ? pl2 - 11U : 1U;
    if (pb > 11U) pb = 11U;
    if (pb > key_bits) pb = key_bits;
    S->pb_bits = pb;

    pairs_free(S);
    pairs_build(S, 0U, B, key_bits);

    uint8_t *pass_done = xcalloc(S->NB, 1);
    atomic_uint next, done;
    atomic_init(&next, 0U);
    atomic_init(&done, 0U);
    thr_t *thr = xcalloc((size_t)nt, sizeof(thr_t));
    double t0 = now_sec();
    for (int i = 0; i < nt; i++) {
        thr[i].S = S;
        thr[i].next = &next;
        thr[i].pass_done = pass_done;
        thr[i].done = &done;
        thr[i].progress = progress;
        thr[i].t0 = t0;
    }
    if (run_workers(mitm_pass_worker, thr, sizeof(thr_t), nt, "mitm_pass_worker") != 0) die("search workers failed");
    uint32_t passes = 0;
    for (int i = 0; i < nt; i++) {
        if (thr[i].err || !thr[i].completed) die("mitm_pass_worker[%d] did not complete", i);
        passes += thr[i].passes;
        St->table_items += thr[i].table_items;
        for (int q = 0; q < 4; q++) St->queries[q] += thr[i].queries[q];
        for (int w = 5; w <= W; w++) {
            C->acc[w] += thr[i].C.acc[w];
            C->harm[w] += thr[i].C.harm[w];
            if (!C->has_wit[w] && thr[i].C.has_wit[w]) {
                C->has_wit[w] = 1;
                memcpy(C->wit[w], thr[i].C.wit[w], sizeof(C->wit[w]));
            }
        }
    }
    for (uint32_t p = 0; p < S->NB; p++)
        if (pass_done[p] != 1U) die("pass %u processed %u times", p, (unsigned)pass_done[p]);
    if (passes != S->NB) die("pass accounting failed");

    St->table_expected = total;
    for (uint32_t ai = 0; ai < S->n_anchor; ai++) {
        uint64_t rest = (uint64_t)(m - 1U - S->anchor_pos[ai]);
        for (int q = 0; q < 4; q++)
            if (q >= S->qlo && q <= S->qhi) St->queries_expected[q] += binom_u64(rest, (uint32_t)q);
    }
    if (St->table_items != St->table_expected) die("table enumeration incomplete");
    for (int q = 0; q < 4; q++)
        if (St->queries[q] != St->queries_expected[q]) die("query enumeration incomplete for |Q|=%d", q);
    St->ran = 1;
    St->t = t;
    St->pass_bits = B;
    St->filter_bits = fb;
    free(thr);
    free(pass_done);
}

static void run_separated_annihilator_w9(sctx_t *S, const syn_t *base_syn, int nt, uint32_t pass_bits_opt,
                                         uint32_t filter_bits_opt, int progress, counts_t *C, anch_stats_t *St) {
    uint32_t m = S->m, sbits = S->sbits, O = S->n_anchor;
    if (m < 9U) die("too few columns for w9");
    if (O >= m) die("weight-9 separated annihilator requires verified orbit reduction (O=%u < m=%u)", O, m);
    uint32_t R = m - O;
    uint32_t B = pick_pass_bits(R, 4, sbits, pass_bits_opt);
    /* Compute exact rank of P_anch syndromes first via annihilator builder with need_zero = B + 1. */
    uint32_t nd = 0;
    /* Determine available key bits: we need B + key_bits <= null_dim(P_anch). */
    uint32_t probe_rk = 0;
    {
        syn_t rref[MAX_SBITS];
        uint32_t piv[MAX_SBITS];
        for (uint32_t i = 0; i < O; i++) {
            syn_t v = base_syn[i];
            for (uint32_t r = 0; r < probe_rk; r++)
                if (syn_get(v, piv[r])) v = syn_xor(v, rref[r]);
            uint32_t pc = NONE32;
            for (uint32_t b = 0; b < sbits; b++)
                if (syn_get(v, b)) {
                    pc = b;
                    break;
                }
            if (pc != NONE32) {
                rref[probe_rk] = v;
                piv[probe_rk] = pc;
                probe_rk++;
            }
        }
    }
    uint32_t avail = sbits - probe_rk;
    if (avail <= B) die("P_anch left nullspace dim %u <= pass bits %u", avail, B);
    uint32_t key_bits = avail - B;
    if (key_bits > 64U) key_bits = 64U;

    build_annihilator_basis(base_syn, m, sbits, O, B + key_bits, 0x6d7364703130616eULL, S->syn, &nd);

    anch_tables_t AT;
    build_anch_tables(S->syn, O, &AT);
    S->AT = &AT;

    /* Case u_rest = 0: all 8 or 9 columns inside P_anch. */
    {
        syn_t zero = {{0, 0, 0}};
        match_anch_r(S, C, 8, zero, NULL, 0);
        /* r = 9 inside P_anch: split as a0 < A_4 < B_4. */
        const aset_t *a4 = AT.arr[4];
        uint32_t n4 = AT.cnt[4];
        for (uint32_t a0 = 0; a0 < O; a0++) {
            for (uint32_t i = 0; i < n4; i++) {
                uint64_t aid = a4[i].ids;
                uint32_t amin = (uint32_t)(aid & 0xFFFFU);
                if (amin <= a0) continue;
                uint32_t amax = (uint32_t)((aid >> 48) & 0xFFFFU);
                syn_t need = syn_xor(S->syn[a0], a4[i].syn);
                uint32_t lo = 0, hi = n4;
                while (lo < hi) {
                    uint32_t mid = lo + ((hi - lo) >> 1);
                    if (syn_cmp(a4[mid].syn, need) < 0) lo = mid + 1U;
                    else hi = mid;
                }
                for (; lo < n4 && syn_eq(a4[lo].syn, need); lo++) {
                    uint64_t bid = a4[lo].ids;
                    uint32_t bmin = (uint32_t)(bid & 0xFFFFU);
                    if (bmin <= amax) continue;
                    uint32_t pos9[9];
                    pos9[0] = a0;
                    for (int u = 0; u < 4; u++) pos9[1 + u] = (uint32_t)((aid >> (16 * u)) & 0xFFFFU);
                    for (int u = 0; u < 4; u++) pos9[5 + u] = (uint32_t)((bid >> (16 * u)) & 0xFFFFU);
                    record_set(S, C, 9, pos9);
                }
            }
        }
    }

    /* Cases u_rest = 1..8: single P_rest-only 4-set pass. */
    uint64_t total4 = binom_u64(R, 4U);
    uint64_t mean = total4 >> B;
    uint32_t fb = ceil_log2_u64(mean + 1U) + 5U;
    if (fb < 12U) fb = 12U;
    if (fb > 26U) fb = 26U;
    if (filter_bits_opt) fb = filter_bits_opt;
    if (fb < 7U || fb > 26U) die("filter bits out of range");
    S->fwmask = (1U << (fb - 6U)) - 1U;
    uint32_t pl2 = ceil_log2_u64(mean + 1U), pb = pl2 > 11U ? pl2 - 11U : 1U;
    if (pb > 11U) pb = 11U;
    if (pb > key_bits) pb = key_bits;
    S->pb_bits = pb;

    S->t = 4;
    S->qlo = 3;
    S->qhi = 3;
    S->self_q = 3;
    S->ann_mode = 1;

    pairs_free(S);
    pairs_build(S, O, B, key_bits);

    uint8_t *pass_done = xcalloc(S->NB, 1);
    atomic_uint next, done;
    atomic_init(&next, 0U);
    atomic_init(&done, 0U);
    thr_t *thr = xcalloc((size_t)nt, sizeof(thr_t));
    double t0 = now_sec();
    for (int i = 0; i < nt; i++) {
        thr[i].S = S;
        thr[i].next = &next;
        thr[i].pass_done = pass_done;
        thr[i].done = &done;
        thr[i].progress = progress;
        thr[i].t0 = t0;
    }
    if (run_workers(mitm_pass_worker, thr, sizeof(thr_t), nt, "mitm_pass_worker") != 0)
        die("annihilator search workers failed");
    uint32_t passes = 0;
    for (int i = 0; i < nt; i++) {
        if (thr[i].err || !thr[i].completed) die("mitm_pass_worker[%d] did not complete", i);
        passes += thr[i].passes;
        St->ann_table_items += thr[i].table_items;
        for (int q = 0; q < 3; q++) St->ann_rest_queries[q] += thr[i].queries[q];
        for (int w = 8; w <= 9; w++) {
            C->acc[w] += thr[i].C.acc[w];
            C->harm[w] += thr[i].C.harm[w];
            if (!C->has_wit[w] && thr[i].C.has_wit[w]) {
                C->has_wit[w] = 1;
                memcpy(C->wit[w], thr[i].C.wit[w], sizeof(C->wit[w]));
            }
        }
    }
    for (uint32_t p = 0; p < S->NB; p++)
        if (pass_done[p] != 1U) die("annihilator pass %u processed %u times", p, (unsigned)pass_done[p]);
    if (passes != S->NB) die("annihilator pass accounting failed");

    St->ann_ran = 1;
    St->ann_rest_cols = R;
    St->ann_key_bits = key_bits;
    St->ann_null_dim = nd;
    St->ann_table_expected = total4;
    St->ann_rest_queries_expected[0] = binom_u64(R, 1U);
    St->ann_rest_queries_expected[1] = binom_u64(R, 2U);
    St->ann_rest_queries_expected[2] = binom_u64(R, 3U);
    if (St->ann_table_items != St->ann_table_expected) die("annihilator P_rest table count mismatch");
    for (int q = 0; q < 3; q++)
        if (St->ann_rest_queries[q] != St->ann_rest_queries_expected[q]) die("annihilator P_rest query %d mismatch", q);
    St->pass_bits = B;
    St->filter_bits = fb;

    free(thr);
    free(pass_done);
    free_anch_tables(&AT);
    S->AT = NULL;
}

/* ------------------------------------------------------------------------------------ witness */

typedef struct {
    int verified;
    uint32_t weight, label_weight, cols[64];
} witness_t;

static void verify_witness(const design_t *D, const factory_t *F, witness_t *Wt) {
    memset(Wt, 0, sizeof(*Wt));
    if (D->n_F == 0U) return;
    uint8_t *wseen = xcalloc(F->N, 1);
    uint32_t cnt = 0;
    for (uint32_t i = 0; i < D->n_F; i++) {
        uint32_t pt = D->F[i];
        if (pt >= F->N || wseen[pt]) {
            free(wseen);
            die("invalid or duplicate witness point %u", pt);
        }
        wseen[pt] = 1;
        int32_t c = F->coord2col[pt];
        if (c >= 0) {
            if (cnt >= 64U) {
                free(wseen);
                return;
            }
            Wt->cols[cnt++] = (uint32_t)c;
        }
    }
    free(wseen);
    if (cnt == 0U) return;
    for (uint32_t r = 0; r < F->r_chk; r++) {
        int par = 0;
        for (uint32_t a = 0; a < cnt; a++) par ^= bget(F->G0 + (size_t)r * F->nw, Wt->cols[a]);
        if (par) return;
    }
    uint32_t lw = 0;
    for (uint32_t r = 0; r < F->k; r++) {
        int par = 0;
        for (uint32_t a = 0; a < cnt; a++) par ^= bget(F->G1 + (size_t)r * F->nw, Wt->cols[a]);
        lw += (uint32_t)par;
    }
    if (lw == 0U) return;
    Wt->verified = 1;
    Wt->weight = cnt;
    Wt->label_weight = lw;
}

/* ------------------------------------------------------------------------------------ main */

static void print_u32_list(FILE *out, const uint32_t *a, uint32_t n) {
    fputc('[', out);
    for (uint32_t i = 0; i < n; i++) fprintf(out, "%s%u", i ? ", " : "", a[i]);
    fputc(']', out);
}

int main(int argc, char **argv) {
    const char *design_path = NULL, *json_out = NULL;
    int max_weight = 4, nt = 3, check_moments = 0, count_all = 0, progress = 0;
    int tamper_w4 = 0, tamper_w7 = 0, tamper_w8 = 0, tamper_w9 = 0;
    uint32_t pass_bits_opt = 0, filter_bits_opt = 0;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--design") == 0 && i + 1 < argc) design_path = argv[++i];
        else if (strcmp(argv[i], "--json-out") == 0 && i + 1 < argc) json_out = argv[++i];
        else if (strcmp(argv[i], "--max-weight") == 0 && i + 1 < argc) max_weight = atoi(argv[++i]);
        else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) nt = atoi(argv[++i]);
        else if (strcmp(argv[i], "--pass-bits") == 0 && i + 1 < argc) pass_bits_opt = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--filter-bits") == 0 && i + 1 < argc) filter_bits_opt = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--check-moments") == 0) check_moments = 1;
        else if (strcmp(argv[i], "--count-all") == 0) count_all = 1;
        else if (strcmp(argv[i], "--progress") == 0) progress = 1;
        else if (strcmp(argv[i], "--tamper-w4") == 0) tamper_w4 = 1;
        else if (strcmp(argv[i], "--tamper-w7") == 0) tamper_w7 = 1;
        else if (strcmp(argv[i], "--tamper-w8") == 0) tamper_w8 = 1;
        else if (strcmp(argv[i], "--tamper-w9") == 0) tamper_w9 = 1;
        else die("unknown argument %s", argv[i]);
    }
    if (!design_path) die("usage: --design FILE [--max-weight W] [--threads T] [--check-moments] [--json-out OUT]");
    if (nt < 1 || nt > MAX_THREADS) die("threads must be in [1, %d]", MAX_THREADS);
    if (max_weight < 1 || max_weight > MAXW) die("max-weight must be in [1, %d]", MAXW);
    if (tamper_w4 + tamper_w7 + tamper_w8 + tamper_w9 > 1) die("at most one tamper option");

    double t_all = now_sec();
    design_t D;
    load_design(design_path, &D);

    double tb = now_sec();
    factory_t F;
    build_factory(&D, &F);
    double build_sec = now_sec() - tb;

    double ta = now_sec();
    aut_t AF;
    aut_verify(&D, &F, &AF);
    double aut_sec = now_sec() - ta;

    moments_t Mo;
    memset(&Mo, 0, sizeof(Mo));
    if (check_moments) verify_moments(&F, nt, &Mo);

    uint32_t m = F.n, sbits = F.r_chk;
    if (sbits == 0U || sbits > MAX_SBITS) die("%u check bits out of range [1, %d]", sbits, MAX_SBITS);
    if (m > 65535U) die("too many columns");

    syn_t *raw_col = xcalloc(m, sizeof(syn_t));
    for (uint32_t c = 0; c < sbits; c++)
        for (uint32_t j = 0; j < m; j++)
            if (bget(F.G0 + (size_t)c * F.nw, j)) syn_set(&raw_col[j], c);

    size_t nw_lbl = ((size_t)F.k + 63U) / 64U;
    uint64_t *labels = xcalloc((size_t)m * nw_lbl, sizeof(uint64_t));
    for (uint32_t i = 0; i < F.k; i++)
        for (uint32_t j = 0; j < m; j++)
            if (bget(F.G1 + (size_t)i * F.nw, j)) bset(labels + (size_t)j * nw_lbl, i);

    int tw = tamper_w4 ? 4 : (tamper_w7 ? 7 : (tamper_w8 ? 8 : (tamper_w9 ? 9 : 0)));
    if (tw) {
        if (m < (uint32_t)tw) die("too few columns to tamper");
        /* Inject a harmful set {pos 0, pos m-tw+1, ..., pos m-1} (1 anchor + tw-1 non-anchors when O < m). */
        uint32_t tpos[MAXW];
        tpos[0] = 0U;
        for (int a = 1; a < tw; a++) tpos[a] = m - (uint32_t)(tw - a);
        uint32_t last = AF.pos2col[tpos[tw - 1]];
        syn_t x = {{0, 0, 0}};
        for (int a = 0; a + 1 < tw; a++) x = syn_xor(x, raw_col[AF.pos2col[tpos[a]]]);
        raw_col[last] = x;
        int nz = 0;
        for (size_t w = 0; w < nw_lbl; w++) {
            uint64_t y = 0;
            for (int a = 0; a < tw; a++) y ^= labels[(size_t)AF.pos2col[tpos[a]] * nw_lbl + w];
            if (y) nz = 1;
        }
        if (!nz) labels[(size_t)last * nw_lbl] ^= 1ULL;
    }

    syn_t *base_pos = xmalloc((size_t)m * sizeof(syn_t));
    for (uint32_t p = 0; p < m; p++) base_pos[p] = raw_col[AF.pos2col[p]];
    free(raw_col);

    syn_t *mixed_pos = xmalloc((size_t)m * sizeof(syn_t));
    random_invertible_mix(base_pos, m, sbits, 0x6d73647031306d69ULL, mixed_pos);

    uint8_t *is_anchor = xcalloc(m, 1);
    for (uint32_t a = 0; a < AF.n_orbits; a++) is_anchor[AF.anchor_pos[a]] = 1;

    sctx_t S;
    memset(&S, 0, sizeof(S));
    S.m = m;
    S.sbits = sbits;
    S.labels = labels;
    S.nw_lbl = nw_lbl;
    S.pos2col = AF.pos2col;
    S.n_anchor = AF.n_orbits;
    S.anchor_pos = AF.anchor_pos;
    S.is_anchor = is_anchor;
    S.syn = mixed_pos;
    S.tampered = (tw != 0);
    S.raw_rows = F.G0;
    S.raw_n_rows = sbits;
    S.raw_nw = F.nw;
    S.self_q = -1;

    counts_t C;
    memset(&C, 0, sizeof(C));
    double tl = now_sec();
    {
        uint64_t npairs = (uint64_t)m * (uint64_t)(m - 1U) / 2U;
        uint32_t pl = ceil_log2_u64(npairs + 1U), blow = pl > 8U ? pl - 8U : 1U;
        if (blow > 20U) blow = 20U;
        if (blow >= sbits) blow = sbits > 2U ? sbits - 2U : 1U;
        uint32_t kb = sbits > blow ? sbits - blow : 0U;
        if (kb > 64U) kb = 64U;
        pairs_build(&S, 0U, blow, kb);
        low_weights(&S, max_weight < 4 ? max_weight : 4, &C);
    }
    double low_sec = now_sec() - tl;

    int searched = max_weight < 4 ? max_weight : 4;
    anch_stats_t St;
    memset(&St, 0, sizeof(St));
    double t_anch = now_sec();
    if (max_weight >= 5 && (count_all || (C.harm[1] == 0 && C.harm[2] == 0 && C.harm[3] == 0 && C.harm[4] == 0))) {
        if (max_weight <= 8) {
            run_anchored_stage(&S, max_weight, nt, pass_bits_opt, filter_bits_opt, progress, &C, &St);
            searched = max_weight;
        } else {
            run_anchored_stage(&S, 7, nt, 0U, filter_bits_opt, progress, &C, &St);
            searched = 7;
            if (count_all || (C.harm[5] == 0 && C.harm[6] == 0 && C.harm[7] == 0)) {
                run_separated_annihilator_w9(&S, base_pos, nt, pass_bits_opt, filter_bits_opt, progress, &C, &St);
                searched = 9;
            }
        }
    }
    St.sec = now_sec() - t_anch;
    pairs_free(&S);

    witness_t Wt;
    memset(&Wt, 0, sizeof(Wt));
    if (!tw) verify_witness(&D, &F, &Wt);

    int clean_below[MAXW + 3];
    clean_below[1] = 1;
    for (int w = 1; w <= MAXW + 1; w++) clean_below[w + 1] = clean_below[w] && w <= searched && w <= MAXW && C.harm[w] == 0;

    double total_sec = now_sec() - t_all;
    FILE *out = json_out ? fopen(json_out, "wb") : stdout;
    if (!out) die("cannot open %s for writing", json_out);
    fprintf(out, "{\n  \"schema\": \"msd_phase10_engine_result_v1\",\n  \"engine\": \"%s\",\n  \"algorithm\": \"%s\",\n", ENGINE_NAME, ENGINE_ALGO);
    fprintf(out, "  \"family\": \"punctured_rm\",\n  \"L\": %d,\n  \"r\": %d,\n  \"s\": %d,\n  \"n\": %u,\n  \"k\": %u,\n  \"r_chk\": %u,\n  \"n_parent\": %u,\n",
            D.L, D.r, D.s, F.n, F.k, F.r_chk, F.N);
    fprintf(out, "  \"dim_A\": %u,\n  \"G1_identity_and_G0_zero_on_punctures\": true,\n", F.dim_A);
    fprintf(out, "  \"aut_declared\": %s,\n  \"aut_group_verified\": %s,\n  \"aut_generators_count\": %u,\n",
            D.aut_declared ? "true" : "false", AF.verified ? "true" : "false", D.n_gens);
    fprintf(out, "  \"aut_group_order\": %u,\n  \"max_kept_orbit_size\": %u,\n  \"aut_kept_orbits\": %u,\n",
            AF.order, AF.max_orbit, AF.n_orbits);
    fprintf(out, "  \"search\": {\n    \"code\": \"factory\",\n    \"columns\": %u,\n    \"syndrome_bits\": %u,\n", m, sbits);
    fprintf(out, "    \"orbit_reduced\": %s,\n    \"anchors\": %u,\n    \"max_weight_requested\": %d,\n    \"weights_searched_max\": %d,\n",
            AF.verified ? "true" : "false", AF.n_orbits, max_weight, searched);
    fprintf(out, "    \"counts_w1_to_w4\": \"all zero-syndrome sets\",\n    \"counts_w5_up\": \"canonical zero-syndrome sets\",\n");
    fprintf(out, "    \"anchored_ran\": %s,\n    \"table_set_size\": %d,\n    \"pass_bits\": %u,\n    \"filter_bits\": %u,\n",
            St.ran ? "true" : "false", St.t, St.pass_bits, St.filter_bits);
    fprintf(out, "    \"table_items\": %" PRIu64 ",\n    \"table_items_expected\": %" PRIu64 ",\n", St.table_items, St.table_expected);
    fprintf(out, "    \"queries\": [%" PRIu64 ", %" PRIu64 ", %" PRIu64 ", %" PRIu64 "],\n",
            St.queries[0], St.queries[1], St.queries[2], St.queries[3]);
    fprintf(out, "    \"queries_expected\": [%" PRIu64 ", %" PRIu64 ", %" PRIu64 ", %" PRIu64 "],\n",
            St.queries_expected[0], St.queries_expected[1], St.queries_expected[2], St.queries_expected[3]);
    fprintf(out, "    \"annihilator_ran\": %s,\n    \"annihilator_rest_cols\": %u,\n    \"annihilator_key_bits\": %u,\n",
            St.ann_ran ? "true" : "false", St.ann_rest_cols, St.ann_key_bits);
    fprintf(out, "    \"annihilator_null_dim\": %u,\n    \"annihilator_table_items\": %" PRIu64 ",\n    \"annihilator_table_items_expected\": %" PRIu64 ",\n",
            St.ann_null_dim, St.ann_table_items, St.ann_table_expected);
    fprintf(out, "    \"annihilator_rest_queries\": [%" PRIu64 ", %" PRIu64 ", %" PRIu64 "],\n",
            St.ann_rest_queries[0], St.ann_rest_queries[1], St.ann_rest_queries[2]);
    fprintf(out, "    \"annihilator_rest_queries_expected\": [%" PRIu64 ", %" PRIu64 ", %" PRIu64 "]\n  },\n",
            St.ann_rest_queries_expected[0], St.ann_rest_queries_expected[1], St.ann_rest_queries_expected[2]);
    fprintf(out, "  \"tamper_w4\": %s,\n  \"tamper_w7\": %s,\n  \"tamper_w8\": %s,\n  \"tamper_w9\": %s,\n",
            tamper_w4 ? "true" : "false", tamper_w7 ? "true" : "false", tamper_w8 ? "true" : "false", tamper_w9 ? "true" : "false");
    for (int w = 1; w <= MAXW; w++)
        fprintf(out, "  \"w%d_accepted\": %" PRIu64 ",\n  \"w%d_harmful\": %" PRIu64 ",\n", w, w <= searched ? C.acc[w] : 0, w, w <= searched ? C.harm[w] : 0);
    for (int j = 5; j <= 10; j++) fprintf(out, "  \"d_ge_%d\": %s,\n", j, clean_below[j] ? "true" : "false");
    int fw = 0;
    for (int w = 1; w <= searched && !fw; w++)
        if (C.has_wit[w]) fw = w;
    fprintf(out, "  \"first_harmful_weight\": %d,\n  \"first_harmful_cols\": ", fw);
    print_u32_list(out, fw ? C.wit[fw] : NULL, (uint32_t)fw);
    fprintf(out, ",\n  \"explicit_witness_verified\": %s,\n  \"explicit_witness_weight\": %u,\n  \"explicit_witness_label_weight\": %u,\n",
            Wt.verified ? "true" : "false", Wt.verified ? Wt.weight : 0U, Wt.verified ? Wt.label_weight : 0U);
    fprintf(out, "  \"explicit_witness_cols\": ");
    print_u32_list(out, Wt.cols, Wt.verified ? Wt.weight : 0U);
    fprintf(out, ",\n");
    if (check_moments) {
        fprintf(out, "  \"moments\": {\n    \"passed\": %s,\n    \"rows\": %u,\n", Mo.passed ? "true" : "false", F.k + F.r_chk);
        fprintf(out, "    \"singles_checked\": %" PRIu64 ",\n    \"singles_bad\": %" PRIu64 ",\n", Mo.singles_checked, Mo.singles_bad);
        fprintf(out, "    \"pairs_checked\": %" PRIu64 ",\n    \"pairs_bad\": %" PRIu64 ",\n", Mo.pairs_checked, Mo.pairs_bad);
        fprintf(out, "    \"triples_checked\": %" PRIu64 ",\n    \"triples_bad\": %" PRIu64 ",\n", Mo.triples_checked, Mo.triples_bad);
        fprintf(out, "    \"triples_exhaustive\": true,\n    \"elapsed_sec\": %.3f\n  },\n", Mo.sec);
    } else {
        fprintf(out, "  \"moments\": null,\n");
    }
    fprintf(out, "  \"timings_sec\": {\n    \"build\": %.3f,\n    \"automorphisms\": %.3f,\n    \"weights_1_to_4\": %.3f,\n",
            build_sec, aut_sec, low_sec);
    fprintf(out, "    \"anchored\": %.3f,\n    \"total\": %.3f\n  }\n}\n", St.sec, total_sec);
    if (json_out && fclose(out) != 0) die("cannot close %s", json_out);

    free(base_pos);
    free(mixed_pos);
    free(labels);
    free(is_anchor);
    aut_free(&AF);
    free_factory(&F);
    free_design(&D);
    return (check_moments && !Mo.passed) ? 1 : 0;
}
