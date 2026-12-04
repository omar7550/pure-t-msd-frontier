/*
 * msd_phase9_verify_mitm.c -- Engine 1 (row Gauss-Jordan builder + sorted prefix-bucket arrays with
 * binary search; second stage by sorted slack tables).
 *
 * Exact C11 verifier for Phase 9 pure-T magic-state factories.  Two parent families:
 *   uuv_rm2       W = {(a, a + b) : a in RM(r, L), b in RM(2, L)}, 2r + 2 < L, one punctured copy
 *                 (h(x), x) per point x of P (plus the second copy for the points of Q).
 *   punctured_rm  RM(r, L) with 3r < L, punctured on the points of P.
 * In both, G_1 is the part of the parent that is the identity on the punctured coordinates and G_0
 * the part that vanishes there; d_Z is the least weight of a kept-column vector e with G_0 e = 0 and
 * G_1 e != 0.
 *
 * Two modes:
 *   direct     exhaustive search on the factory itself (check syndromes of at most 128 bits);
 *   two-stage  for uuv_rm2 with s = 0.  The engine rebuilds the full factory and the base code
 *              D = RM(r, L)^perp restricted to K = F_2^L \ P and verifies rank(A|_P) = |P|, the absence
 *              of double punctures, d(RM(2, L)^perp) = 8 and that the folded base checks (h | h) lie
 *              in the row space of G_0.
 *              Stage 1 lists every word of D of weight 1..W (all words for weights 1..4, canonical
 *              words from weight 5 on).
 *              Stage 2 takes every canonical base word u and every kept-column vector e whose fold
 *              on K is u and whose weight is at most W: one of the two copies of each point of u
 *              (2^wt(u) choices), plus s_P kept copies of points of P and s_K points of K outside u
 *              on both copies, s_P + 2 s_K <= W - wt(u).  Each such e (a lift of u) is tested against
 *              G_0 e = 0 on the syndromes of the reconstructed check matrix.  Slack weights
 *              s_P + 2 s_K up to 3 are enumerated; the engine stops with an error, and writes no
 *              result, if a base word of weight below W - 3 is found.
 *              A vector e with G_0 e = 0 whose fold vanishes on K consists of kept copies of points of
 *              P and of both copies of points of K; the engine checks on the reconstructed matrices
 *              that the syndromes of these slack columns are an injective linear image of the
 *              evaluation vectors of RM(2, L), so such an e has at least d(RM(2, L)^perp) points.
 *
 * Algorithm of this engine:
 *   1. Parent rows are monomial evaluation vectors in increasing mask order; row Gauss-Jordan on the
 *      punctured coordinates in the listed order gives [G_1; G_0], verified to be (I | 0) there.
 *   2. Automorphisms declared by the design (multiplication by g and Frobenius on the low bits) are
 *      checked on the reconstructed matrices: every permuted row is reduced against an echelon basis;
 *      the generated permutation group is closed by breadth-first search.
 *   3. Kept-column moments: all singles, all pairs and all triples.  For a pair (i, j) the parities
 *      of |g_i & g_j & g_l| for every l > j are obtained by adding the column-major columns in the
 *      support of g_i & g_j.
 *   4. d(RM(2, L)^perp): the affine generators (translations, transvections) are checked on the
 *      explicit matrix, the orbit chain that moves any three points of a zero-sum set to 0, e_0, e_1
 *      (and a fourth point outside their plane to e_2) is computed, and the remaining sets of at most
 *      three further columns are enumerated against a sorted column list by binary search.
 *   5. Weights 1..4: exact totals from pair blocks sorted by key.
 *   6. Weights 5..W: anchored meet in the middle.  Columns are put in the canonical order (orbits by
 *      decreasing size, then least column; columns increasing inside an orbit).  A zero-syndrome set
 *      is canonical when its first column in this order is the first column of its orbit; every
 *      zero-syndrome set has a canonical image under the verified group.  A canonical set splits
 *      uniquely as anchor < Q < T with |T| = t.  For each value of B linear syndrome bits (a pass)
 *      the engine materialises every t-set with that value into an array sorted by a 64-bit key
 *      (two-level bucket sort: cache-sized buckets on the low key bits, then byte-wise counting and
 *      insertion inside a bucket) and looks every query {anchor} + Q with |Q| < t - 1 up by binary
 *      search behind a two-bit blocked filter.  Weight 2t (|Q| = t - 1) is read off the sorted table
 *      itself: there {anchor} + Q is a table set too, so the canonical sets are the pairs of table
 *      sets A < B with equal syndromes in which A starts at an anchor.  Every key match is
 *      confirmed on the full syndromes.  The numbers of t-sets and queries enumerated are compared
 *      with the exact binomial totals.
 *   7. Second stage (two-stage mode), run on each canonical base word as soon as stage 1 finds it.
 *      Three tables sorted by full factory syndrome hold the kept copies of the points of P, the
 *      unordered pairs of them, and the two-copy columns of the base points.  For each of the
 *      2^wt(u) copy choices (in Gray-code order, one syndrome addition per step) the syndrome t of the
 *      chosen columns is tested for zero and looked up by binary search: in the first table (one slack
 *      column), in the pair table and the two-copy table (slack weight 2), and, for slack weight 3, t
 *      plus each kept copy of P in the pair table (larger indices only) and in the two-copy table.
 *      A table entry equal to the looked-up syndrome is exactly a lift with G_0 e = 0; such a lift is
 *      rechecked on the raw rows of G_0 and its G_1 label is computed.
 *   8. The explicit witness is checked on the raw matrices: G_0 e = 0 and G_1 e != 0.
 *
 * Tamper options (negative controls).  --tamper-w4 and --tamper-w7 inject a zero-syndrome set of that
 * weight on the first columns of the canonical order; in two-stage mode the injection reaches both
 * stages and --tamper-slack selects the slack columns of the injected fault (see main).
 *
 * Every thread start and join is checked, each worker reports completion, and no result file is
 * written unless every stage finished.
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

#define ENGINE_NAME "msd_phase9_verify_mitm"
#define ENGINE_ALGO "row_gauss_jordan_plus_sorted_prefix_bucket_arrays_and_binary_search_plus_sorted_slack_tables"
#define MAX_THREADS 8
#define FAM_UUV 0
#define FAM_PRM 1
#define NONE32 0xFFFFFFFFU
#define MAXW 8

typedef struct {
    uint64_t lo, hi;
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

static uint32_t gf_mul(uint32_t a, uint32_t b, int M, uint32_t poly) {
    uint32_t res = 0, top = 1U << (uint32_t)M;
    for (int i = 0; i < M; i++) {
        if (b & 1U) res ^= a;
        a <<= 1;
        if (a & top) a ^= poly;
        b >>= 1;
    }
    return res;
}

/* Fail-closed thread dispatch: every create and join return code is checked. */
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

/* ------------------------------------------------------------------------------------ design JSON */

typedef struct {
    int family, L, r, s;
    uint32_t n_P, n_Q, n_F;
    uint32_t *P, *Q, *F;
    uint8_t *h;
    int aut_declared, aut_field_bits, aut_frobenius;
    uint32_t gf_poly, aut_mul_g;
} design_t;

static char *read_file(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) die("cannot open %s: %s", path, strerror(errno));
    if (fseek(fp, 0, SEEK_END) != 0) die("cannot seek %s", path);
    long sz = ftell(fp);
    if (sz <= 0 || sz > 64L * 1024L * 1024L) die("bad size for %s", path);
    rewind(fp);
    char *buf = xmalloc((size_t)sz + 1U);
    if (fread(buf, 1, (size_t)sz, fp) != (size_t)sz) die("short read on %s", path);
    buf[sz] = '\0';
    fclose(fp);
    return buf;
}

static const char *jfind(const char *json, const char *key) {
    char pat[96];
    int n = snprintf(pat, sizeof(pat), "\"%s\"", key);
    if (n <= 0 || (size_t)n >= sizeof(pat)) return NULL;
    const char *p = json;
    while ((p = strstr(p, pat)) != NULL) {
        const char *q = p + n;
        while (*q && isspace((unsigned char)*q)) q++;
        if (*q == ':') {
            q++;
            while (*q && isspace((unsigned char)*q)) q++;
            return q;
        }
        p += n;
    }
    return NULL;
}

static int jint(const char *json, const char *key, long *out) {
    const char *p = jfind(json, key);
    if (!p) return -1;
    char *end = NULL;
    errno = 0;
    long v = strtol(p, &end, 10);
    if (errno != 0 || end == p || v < 0 || v > 1000000000L) return -1;
    *out = v;
    return 0;
}

static int ju32list(const char *json, const char *key, uint32_t **out, uint32_t *out_n) {
    const char *p = jfind(json, key);
    if (!p || *p != '[') return -1;
    p++;
    size_t cap = 64, len = 0;
    uint32_t *arr = xmalloc(cap * sizeof(uint32_t));
    for (;;) {
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == ']') break;
        char *end = NULL;
        errno = 0;
        unsigned long v = strtoul(p, &end, 10);
        if (errno != 0 || end == p || v > 0x7FFFFFFFUL || !isdigit((unsigned char)*p)) {
            free(arr);
            return -1;
        }
        if (len == cap) {
            cap *= 2U;
            arr = realloc(arr, cap * sizeof(uint32_t));
            if (!arr) die("out of memory");
        }
        arr[len++] = (uint32_t)v;
        p = end;
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == ',') p++;
        else if (*p != ']') {
            free(arr);
            return -1;
        }
    }
    *out = arr;
    *out_n = (uint32_t)len;
    return 0;
}

static int jstr(const char *json, const char *key, char *buf, size_t cap) {
    const char *p = jfind(json, key);
    if (!p || *p != '"') return -1;
    p++;
    size_t i = 0;
    while (p[i] && p[i] != '"') {
        if (i + 1U >= cap) return -1;
        buf[i] = p[i];
        i++;
    }
    if (p[i] != '"') return -1;
    buf[i] = '\0';
    return 0;
}

static int jbits(const char *json, const char *key, uint8_t **out, uint32_t expect) {
    const char *p = jfind(json, key);
    if (!p || *p != '"') return -1;
    p++;
    uint8_t *bits = xmalloc((size_t)expect + 1U);
    for (uint32_t i = 0; i < expect; i++) {
        if (p[i] != '0' && p[i] != '1') {
            free(bits);
            return -1;
        }
        bits[i] = (uint8_t)(p[i] - '0');
    }
    if (p[expect] != '"') {
        free(bits);
        return -1;
    }
    *out = bits;
    return 0;
}

static void load_design(const char *path, design_t *D) {
    memset(D, 0, sizeof(*D));
    char *json = read_file(path);
    char fam[64];
    D->family = FAM_UUV;
    if (jfind(json, "family")) {
        if (jstr(json, "family", fam, sizeof(fam)) != 0) die("malformed family in %s", path);
        if (strcmp(fam, "uuv_rm2") == 0) D->family = FAM_UUV;
        else if (strcmp(fam, "punctured_rm") == 0) D->family = FAM_PRM;
        else die("unknown family %s", fam);
    }
    long v = 0;
    if (jint(json, "L", &v) != 0) die("missing L in %s", path);
    D->L = (int)v;
    if (jint(json, "r", &v) != 0) die("missing r in %s", path);
    D->r = (int)v;
    if (jfind(json, "s")) {
        if (jint(json, "s", &v) != 0) die("malformed s in %s", path);
        D->s = (int)v;
    } else if (D->family == FAM_UUV) {
        die("missing s in %s", path);
    }
    if (D->family == FAM_UUV) {
        if (D->L < 7 || D->L > 15 || D->r < 2 || 2 * D->r + 2 >= D->L || D->s < 0 || D->s > 64)
            die("invalid uuv_rm2 parameters L=%d r=%d s=%d (need 2r + 2 < L <= 15)", D->L, D->r, D->s);
    } else {
        if (D->L < 6 || D->L > 16 || D->r < 1 || 3 * D->r >= D->L || D->s != 0)
            die("invalid punctured_rm parameters L=%d r=%d s=%d (need 3r < L <= 16, s = 0)", D->L, D->r, D->s);
    }
    uint32_t N = 1U << (uint32_t)D->L;
    if (ju32list(json, "points_P", &D->P, &D->n_P) != 0 || D->n_P == 0) die("missing or malformed points_P in %s", path);
    uint8_t *seen = xcalloc(N, 1);
    for (uint32_t i = 0; i < D->n_P; i++) {
        if (D->P[i] >= N || seen[D->P[i]]) die("invalid or repeated point in points_P at index %u", i);
        seen[D->P[i]] = 1;
    }
    if (D->family == FAM_UUV) {
        if (jbits(json, "copies_h_bits", &D->h, D->n_P) != 0) die("missing or malformed copies_h_bits in %s", path);
        if (ju32list(json, "double_puncture_Q", &D->Q, &D->n_Q) != 0) die("missing or malformed double_puncture_Q in %s", path);
        if ((int)D->n_Q != D->s) die("len(double_puncture_Q)=%u differs from s=%d", D->n_Q, D->s);
        for (uint32_t i = 0; i < D->n_Q; i++) {
            if (D->Q[i] >= N || seen[D->Q[i]] != 1) die("invalid or repeated point in double_puncture_Q at index %u", i);
            seen[D->Q[i]] = 2;
        }
    }
    free(seen);
    const char *wkey = jfind(json, "witness_flat_F") ? "witness_flat_F" : (jfind(json, "witness_3flat_F") ? "witness_3flat_F" : NULL);
    if (wkey) {
        if (ju32list(json, wkey, &D->F, &D->n_F) != 0 || D->n_F > 64U) die("malformed %s", wkey);
        for (uint32_t i = 0; i < D->n_F; i++) {
            if (D->F[i] >= N) die("witness point out of range");
            for (uint32_t j = 0; j < i; j++)
                if (D->F[i] == D->F[j]) die("repeated witness point");
        }
    }
    D->aut_field_bits = D->L;
    if (jfind(json, "aut_field_bits")) {
        if (jint(json, "aut_field_bits", &v) != 0 || v < 2 || v > D->L) die("malformed aut_field_bits");
        D->aut_field_bits = (int)v;
    }
    int have_poly = jfind(json, "gf_poly") != NULL, have_g = jfind(json, "aut_mul_g") != NULL;
    if (have_poly != have_g) die("gf_poly and aut_mul_g must be given together");
    if (have_poly) {
        if (jint(json, "gf_poly", &v) != 0) die("malformed gf_poly");
        D->gf_poly = (uint32_t)v;
        if (jint(json, "aut_mul_g", &v) != 0) die("malformed aut_mul_g");
        D->aut_mul_g = (uint32_t)v;
        if ((D->gf_poly >> (uint32_t)D->aut_field_bits) != 1U) die("gf_poly does not have degree aut_field_bits");
        if (D->aut_mul_g == 0U || D->aut_mul_g >= (1U << (uint32_t)D->aut_field_bits)) die("aut_mul_g out of range");
        D->aut_declared = 1;
        if (jfind(json, "aut_frobenius")) {
            if (jint(json, "aut_frobenius", &v) != 0 || v > 1) die("malformed aut_frobenius");
            D->aut_frobenius = (int)v;
        }
    }
    free(json);
}

/* ------------------------------------------------------------------------------------ GF(2) row spaces */

typedef struct {
    uint32_t rank;
    size_t nw;
    uint64_t *rows;
    uint32_t *piv;
} rsp_t;

/* Echelon basis: each stored vector is zero at the pivots of the vectors stored before it. */
static void rsp_build(rsp_t *R, const uint64_t *M, uint32_t n_rows, size_t nw) {
    R->rank = 0;
    R->nw = nw;
    R->rows = xcalloc((size_t)n_rows * nw, sizeof(uint64_t));
    R->piv = xmalloc((size_t)n_rows * sizeof(uint32_t));
    uint64_t *tmp = xmalloc(nw * sizeof(uint64_t));
    for (uint32_t r = 0; r < n_rows; r++) {
        memcpy(tmp, M + (size_t)r * nw, nw * sizeof(uint64_t));
        for (uint32_t b = 0; b < R->rank; b++)
            if (bget(tmp, R->piv[b])) bxor(tmp, R->rows + (size_t)b * nw, nw);
        for (size_t w = 0; w < nw; w++) {
            if (tmp[w]) {
                R->piv[R->rank] = (uint32_t)((w << 6) + (size_t)__builtin_ctzll(tmp[w]));
                memcpy(R->rows + (size_t)R->rank * nw, tmp, nw * sizeof(uint64_t));
                R->rank++;
                break;
            }
        }
    }
    free(tmp);
}

/* Reduces v in place; returns 1 when v lies in the row space. */
static int rsp_member(const rsp_t *R, uint64_t *v) {
    for (uint32_t b = 0; b < R->rank; b++)
        if (bget(v, R->piv[b])) bxor(v, R->rows + (size_t)b * R->nw, R->nw);
    for (size_t w = 0; w < R->nw; w++)
        if (v[w]) return 0;
    return 1;
}

static void rsp_free(rsp_t *R) {
    free(R->rows);
    free(R->piv);
    memset(R, 0, sizeof(*R));
}

/* ------------------------------------------------------------------------------------ parent rows */

static uint32_t list_monomials(int L, int deg, uint32_t *out) {
    uint32_t cnt = 0, size = 1U << (uint32_t)L;
    for (uint32_t m = 0; m < size; m++)
        if (__builtin_popcount(m) <= deg) out[cnt++] = m;
    return cnt;
}

static uint64_t *make_coord_masks(int L) {
    size_t N = (size_t)1 << L, nw = N / 64U;
    uint64_t *cm = xcalloc((size_t)L * nw, sizeof(uint64_t));
    for (int t = 0; t < L; t++)
        for (size_t x = 0; x < N; x++)
            if ((x >> t) & 1U) bset(cm + (size_t)t * nw, x);
    return cm;
}

static void eval_monomial(int L, uint32_t mask, const uint64_t *cm, size_t nw, uint64_t *dst) {
    memset(dst, 0xFF, nw * sizeof(uint64_t));
    for (int t = 0; t < L; t++)
        if ((mask >> (uint32_t)t) & 1U)
            for (size_t w = 0; w < nw; w++) dst[w] &= cm[(size_t)t * nw + w];
}

/* Row Gauss-Jordan on the listed columns, in order.  Returns the number of pivots found. */
static uint32_t gauss_on_columns(uint64_t *W, uint32_t n_rows, size_t nw, const uint32_t *cols, uint32_t ncols,
                                 uint32_t *piv_row, uint8_t *is_piv) {
    uint32_t rank = 0;
    memset(is_piv, 0, n_rows);
    for (uint32_t c = 0; c < ncols; c++) {
        uint32_t found = n_rows;
        for (uint32_t r = 0; r < n_rows; r++)
            if (!is_piv[r] && bget(W + (size_t)r * nw, cols[c])) {
                found = r;
                break;
            }
        piv_row[c] = found;
        if (found == n_rows) continue;
        is_piv[found] = 1;
        rank++;
        const uint64_t *prow = W + (size_t)found * nw;
        for (uint32_t r = 0; r < n_rows; r++)
            if (r != found && bget(W + (size_t)r * nw, cols[c])) bxor(W + (size_t)r * nw, prow, nw);
    }
    return rank;
}

/* ------------------------------------------------------------------------------------ factory */

typedef struct {
    uint32_t N, ncoord, n, k, r_chk, dim_A, dim_B;
    uint32_t *punct;     /* k punctured coordinates; row i of G1 is e_i there */
    uint32_t *kept;      /* n kept coordinates, increasing */
    int32_t *coord2col;  /* ncoord entries, -1 for a punctured coordinate */
    size_t nw;
    uint64_t *G1, *G0;
} factory_t;

static void build_factory(const design_t *D, factory_t *F) {
    memset(F, 0, sizeof(*F));
    uint32_t N = 1U << (uint32_t)D->L;
    int uuv = D->family == FAM_UUV;
    uint32_t ncoord = uuv ? 2U * N : N;
    F->N = N;
    F->ncoord = ncoord;
    uint32_t k = D->n_P + D->n_Q;
    F->k = k;
    F->punct = xmalloc((size_t)k * sizeof(uint32_t));
    uint8_t *is_punc = xcalloc(ncoord, 1);
    uint8_t *inQ = xcalloc(N, 1);
    for (uint32_t i = 0; i < D->n_Q; i++) inQ[D->Q[i]] = 1;
    for (uint32_t i = 0; i < D->n_P; i++) {
        uint32_t coord = (uuv ? (uint32_t)D->h[i] * N : 0U) + D->P[i];
        if (is_punc[coord]) die("repeated punctured coordinate");
        is_punc[coord] = 1;
        F->punct[i] = coord;
    }
    uint32_t qa = 0;
    for (uint32_t i = 0; i < D->n_P; i++) {
        if (!inQ[D->P[i]]) continue;
        uint32_t coord = (uint32_t)(1U - D->h[i]) * N + D->P[i];
        if (is_punc[coord]) die("repeated punctured coordinate");
        is_punc[coord] = 1;
        F->punct[D->n_P + qa++] = coord;
    }
    if (qa != D->n_Q) die("double puncture bookkeeping failed");
    free(inQ);

    uint32_t *monA = xmalloc((size_t)N * sizeof(uint32_t));
    uint32_t *monB = xmalloc((size_t)N * sizeof(uint32_t));
    uint32_t dimA = list_monomials(D->L, D->r, monA);
    uint32_t dimB = uuv ? list_monomials(D->L, 2, monB) : 0U;
    F->dim_A = dimA;
    F->dim_B = dimB;
    uint32_t n_rows = dimA + dimB;
    if (k >= n_rows) die("k=%u is not below the parent dimension %u", k, n_rows);
    size_t nwh = (size_t)N / 64U, nwf = (size_t)ncoord / 64U;
    uint64_t *cm = make_coord_masks(D->L);
    uint64_t *W = xcalloc((size_t)n_rows * nwf, sizeof(uint64_t));
    uint64_t *tmp = xmalloc(nwh * sizeof(uint64_t));
    for (uint32_t i = 0; i < dimA; i++) {
        eval_monomial(D->L, monA[i], cm, nwh, tmp);
        memcpy(W + (size_t)i * nwf, tmp, nwh * sizeof(uint64_t));
        if (uuv) memcpy(W + (size_t)i * nwf + nwh, tmp, nwh * sizeof(uint64_t));
    }
    for (uint32_t i = 0; i < dimB; i++) {
        eval_monomial(D->L, monB[i], cm, nwh, tmp);
        memcpy(W + (size_t)(dimA + i) * nwf + nwh, tmp, nwh * sizeof(uint64_t));
    }
    free(tmp);
    free(cm);
    free(monA);
    free(monB);

    uint32_t *piv_row = xmalloc((size_t)k * sizeof(uint32_t));
    uint8_t *is_piv = xmalloc(n_rows);
    uint32_t rank = gauss_on_columns(W, n_rows, nwf, F->punct, k, piv_row, is_piv);
    if (rank != k) die("parent code restricted to the punctured coordinates has rank %u < k = %u", rank, k);
    /* Direct check: G1 is the identity and G0 is zero on the punctured coordinates. */
    for (uint32_t i = 0; i < k; i++) {
        const uint64_t *row = W + (size_t)piv_row[i] * nwf;
        for (uint32_t j = 0; j < k; j++)
            if (bget(row, F->punct[j]) != (i == j ? 1 : 0)) die("G1 is not the identity on the punctured coordinates");
    }
    uint32_t r_chk = n_rows - k;
    F->r_chk = r_chk;
    uint32_t *g0_rows = xmalloc((size_t)r_chk * sizeof(uint32_t));
    uint32_t g0n = 0;
    for (uint32_t r = 0; r < n_rows; r++) {
        if (is_piv[r]) continue;
        const uint64_t *row = W + (size_t)r * nwf;
        for (uint32_t j = 0; j < k; j++)
            if (bget(row, F->punct[j])) die("G0 does not vanish on the punctured coordinates");
        g0_rows[g0n++] = r;
    }
    if (g0n != r_chk) die("check row bookkeeping failed");

    uint32_t n = ncoord - k;
    F->n = n;
    F->kept = xmalloc((size_t)n * sizeof(uint32_t));
    F->coord2col = xmalloc((size_t)ncoord * sizeof(int32_t));
    uint32_t nk = 0;
    for (uint32_t c = 0; c < ncoord; c++) {
        if (is_punc[c]) F->coord2col[c] = -1;
        else {
            F->coord2col[c] = (int32_t)nk;
            F->kept[nk++] = c;
        }
    }
    if (nk != n) die("kept column bookkeeping failed");
    F->nw = ((size_t)n + 63U) / 64U;
    F->G1 = xcalloc((size_t)k * F->nw, sizeof(uint64_t));
    F->G0 = xcalloc((size_t)r_chk * F->nw, sizeof(uint64_t));
    for (uint32_t i = 0; i < k; i++) {
        const uint64_t *row = W + (size_t)piv_row[i] * nwf;
        uint64_t *dst = F->G1 + (size_t)i * F->nw;
        for (uint32_t j = 0; j < n; j++)
            if (bget(row, F->kept[j])) bset(dst, j);
    }
    for (uint32_t c = 0; c < r_chk; c++) {
        const uint64_t *row = W + (size_t)g0_rows[c] * nwf;
        uint64_t *dst = F->G0 + (size_t)c * F->nw;
        for (uint32_t j = 0; j < n; j++)
            if (bget(row, F->kept[j])) bset(dst, j);
    }
    free(g0_rows);
    free(piv_row);
    free(is_piv);
    free(is_punc);
    free(W);
}

/* ------------------------------------------------------------------------------------ base code D */

typedef struct {
    uint32_t nb, delta, dim_A, rank_AP;
    uint32_t *pts;     /* nb base points, increasing */
    int32_t *pt2col;   /* N entries, -1 for a point of P */
    size_t nw;
    uint64_t *H;       /* delta x nb check matrix of D: the functions of RM(r, L) vanishing on P */
} base_t;

static void build_base(const design_t *D, base_t *Bc) {
    memset(Bc, 0, sizeof(*Bc));
    uint32_t N = 1U << (uint32_t)D->L;
    size_t nwh = (size_t)N / 64U;
    uint32_t *monA = xmalloc((size_t)N * sizeof(uint32_t));
    uint32_t dimA = list_monomials(D->L, D->r, monA);
    Bc->dim_A = dimA;
    uint64_t *cm = make_coord_masks(D->L);
    uint64_t *A = xcalloc((size_t)dimA * nwh, sizeof(uint64_t));
    for (uint32_t i = 0; i < dimA; i++) eval_monomial(D->L, monA[i], cm, nwh, A + (size_t)i * nwh);
    free(cm);
    free(monA);
    uint32_t *piv_row = xmalloc((size_t)D->n_P * sizeof(uint32_t));
    uint8_t *is_piv = xmalloc(dimA);
    Bc->rank_AP = gauss_on_columns(A, dimA, nwh, D->P, D->n_P, piv_row, is_piv);
    if (Bc->rank_AP != D->n_P)
        die("Base-Code Reduction hypothesis fails: rank(RM(%d,%d)|_P) = %u < |P| = %u", D->r, D->L, Bc->rank_AP, D->n_P);
    uint32_t delta = dimA - D->n_P;
    if (delta == 0U || delta > 128U) die("base check count delta=%u outside [1, 128]", delta);
    Bc->delta = delta;
    uint8_t *inP = xcalloc(N, 1);
    for (uint32_t i = 0; i < D->n_P; i++) inP[D->P[i]] = 1;
    Bc->nb = N - D->n_P;
    Bc->pts = xmalloc((size_t)Bc->nb * sizeof(uint32_t));
    Bc->pt2col = xmalloc((size_t)N * sizeof(int32_t));
    uint32_t c = 0;
    for (uint32_t x = 0; x < N; x++) {
        if (inP[x]) Bc->pt2col[x] = -1;
        else {
            Bc->pt2col[x] = (int32_t)c;
            Bc->pts[c++] = x;
        }
    }
    Bc->nw = ((size_t)Bc->nb + 63U) / 64U;
    Bc->H = xcalloc((size_t)delta * Bc->nw, sizeof(uint64_t));
    uint32_t t = 0;
    for (uint32_t r = 0; r < dimA; r++) {
        if (is_piv[r]) continue;
        const uint64_t *row = A + (size_t)r * nwh;
        for (uint32_t i = 0; i < D->n_P; i++)
            if (bget(row, D->P[i])) die("a base check does not vanish on P");
        uint64_t *dst = Bc->H + (size_t)t * Bc->nw;
        for (uint32_t j = 0; j < Bc->nb; j++)
            if (bget(row, Bc->pts[j])) bset(dst, j);
        t++;
    }
    if (t != delta) die("base check bookkeeping failed");
    free(inP);
    free(piv_row);
    free(is_piv);
    free(A);
}

/* ------------------------------------------------------------------------------------ automorphisms */

typedef struct {
    int declared, verified;
    uint32_t order, n_orbits, max_orbit, ncols;
    uint32_t *pos2col;    /* canonical order */
    uint32_t *orb_start;  /* n_orbits + 1 positions */
} aut_t;

static uint32_t aut_apply_point(const design_t *D, int gen, uint32_t x) {
    int M = D->aut_field_bits;
    uint32_t lo_mask = (1U << (uint32_t)M) - 1U;
    uint32_t xl = x & lo_mask, xh = x & ~lo_mask;
    uint32_t y = (gen == 0) ? gf_mul(xl, D->aut_mul_g, M, D->gf_poly) : gf_mul(xl, xl, M, D->gf_poly);
    return xh | y;
}

static uint64_t hash_perm(const uint32_t *p, uint32_t n) {
    uint64_t h = 0xcbf29ce484222325ULL;
    for (uint32_t i = 0; i < n; i++) {
        h ^= (uint64_t)p[i];
        h *= 0x100000001b3ULL;
    }
    return h ^ (h >> 29);
}

static uint32_t group_order(uint32_t n, uint32_t *const *gens, int ngen) {
    const uint32_t MAX_ORD = 8192U, HT = 32768U;
    uint32_t **el = xcalloc(MAX_ORD, sizeof(uint32_t *));
    uint32_t *ht = xcalloc(HT, sizeof(uint32_t));
    uint32_t *cand = xmalloc((size_t)n * sizeof(uint32_t));
    el[0] = xmalloc((size_t)n * sizeof(uint32_t));
    for (uint32_t j = 0; j < n; j++) el[0][j] = j;
    ht[hash_perm(el[0], n) & (HT - 1U)] = 1U;
    uint32_t head = 0, count = 1;
    while (head < count) {
        const uint32_t *cur = el[head++];
        for (int g = 0; g < ngen; g++) {
            for (uint32_t j = 0; j < n; j++) cand[j] = gens[g][cur[j]];
            uint32_t slot = (uint32_t)(hash_perm(cand, n) & (HT - 1U));
            int found = 0;
            while (ht[slot]) {
                if (memcmp(el[ht[slot] - 1U], cand, (size_t)n * sizeof(uint32_t)) == 0) {
                    found = 1;
                    break;
                }
                slot = (slot + 1U) & (HT - 1U);
            }
            if (found) continue;
            if (count >= MAX_ORD) die("generated permutation group exceeds %u elements", MAX_ORD);
            el[count] = xmalloc((size_t)n * sizeof(uint32_t));
            memcpy(el[count], cand, (size_t)n * sizeof(uint32_t));
            ht[slot] = ++count;
        }
    }
    for (uint32_t i = 0; i < count; i++) free(el[i]);
    free(el);
    free(ht);
    free(cand);
    return count;
}

/* Orbits of the generated group on 0..n-1; orbit ids increase with the least element. */
static uint32_t orbit_ids(uint32_t n, uint32_t *const *gens, int ngen, uint32_t *oid) {
    uint32_t *queue = xmalloc((size_t)n * sizeof(uint32_t));
    for (uint32_t j = 0; j < n; j++) oid[j] = NONE32;
    uint32_t norb = 0;
    for (uint32_t j = 0; j < n; j++) {
        if (oid[j] != NONE32) continue;
        uint32_t qs = 0, qe = 0;
        queue[qe++] = j;
        oid[j] = norb;
        while (qs < qe) {
            uint32_t u = queue[qs++];
            for (int g = 0; g < ngen; g++) {
                uint32_t v = gens[g][u];
                if (oid[v] == NONE32) {
                    oid[v] = norb;
                    queue[qe++] = v;
                }
            }
        }
        norb++;
    }
    free(queue);
    return norb;
}

static void aut_identity(uint32_t ncols, aut_t *A) {
    memset(A, 0, sizeof(*A));
    A->ncols = ncols;
    A->order = 1;
    A->n_orbits = ncols;
    A->max_orbit = 1;
    A->pos2col = xmalloc((size_t)ncols * sizeof(uint32_t));
    A->orb_start = xmalloc(((size_t)ncols + 1U) * sizeof(uint32_t));
    for (uint32_t j = 0; j < ncols; j++) {
        A->pos2col[j] = j;
        A->orb_start[j] = j;
    }
    A->orb_start[ncols] = ncols;
}

/* coords[j] = copy * N + x for column j; the generators act on x and fix the copy. */
static void aut_verify(const design_t *D, uint32_t N, const uint32_t *coords, uint32_t ncols, const int32_t *coord2col,
                       const uint64_t *const *mats, const uint32_t *mat_rows, int nmats, size_t nw, aut_t *A) {
    if (!D->aut_declared) {
        aut_identity(ncols, A);
        return;
    }
    memset(A, 0, sizeof(*A));
    A->declared = 1;
    A->ncols = ncols;
    int ngen = D->aut_frobenius ? 2 : 1;
    uint32_t *gens[2] = {NULL, NULL};
    uint8_t *seen = xmalloc(ncols);
    for (int g = 0; g < ngen; g++) {
        gens[g] = xmalloc((size_t)ncols * sizeof(uint32_t));
        memset(seen, 0, ncols);
        for (uint32_t j = 0; j < ncols; j++) {
            uint32_t copy = coords[j] / N, x = coords[j] % N;
            int32_t nj = coord2col[copy * N + aut_apply_point(D, g, x)];
            if (nj < 0 || seen[nj]) die("declared automorphism generator %d does not permute the columns", g);
            seen[nj] = 1;
            gens[g][j] = (uint32_t)nj;
        }
    }
    free(seen);
    uint64_t *tmp = xmalloc(nw * sizeof(uint64_t));
    for (int mi = 0; mi < nmats; mi++) {
        rsp_t R;
        rsp_build(&R, mats[mi], mat_rows[mi], nw);
        if (R.rank != mat_rows[mi]) die("matrix %d handed to the automorphism check is rank deficient", mi);
        for (int g = 0; g < ngen; g++) {
            for (uint32_t r = 0; r < mat_rows[mi]; r++) {
                const uint64_t *src = mats[mi] + (size_t)r * nw;
                memset(tmp, 0, nw * sizeof(uint64_t));
                for (size_t w = 0; w < nw; w++) {
                    uint64_t x = src[w];
                    while (x) {
                        size_t j = (w << 6) + (size_t)__builtin_ctzll(x);
                        x &= x - 1U;
                        bset(tmp, gens[g][j]);
                    }
                }
                if (!rsp_member(&R, tmp)) die("row space of matrix %d is not invariant under generator %d", mi, g);
            }
        }
        rsp_free(&R);
    }
    free(tmp);
    A->order = group_order(ncols, gens, ngen);
    uint32_t *oid = xmalloc((size_t)ncols * sizeof(uint32_t));
    uint32_t norb = orbit_ids(ncols, gens, ngen, oid);
    uint32_t *osz = xcalloc(norb, sizeof(uint32_t));
    for (uint32_t j = 0; j < ncols; j++) osz[oid[j]]++;
    uint32_t *ord = xmalloc((size_t)norb * sizeof(uint32_t));
    for (uint32_t o = 0; o < norb; o++) ord[o] = o;
    for (uint32_t a = 1; a < norb; a++) { /* stable insertion sort: size decreasing, then least column */
        uint32_t v = ord[a], b = a;
        while (b > 0 && osz[ord[b - 1U]] < osz[v]) {
            ord[b] = ord[b - 1U];
            b--;
        }
        ord[b] = v;
    }
    A->n_orbits = norb;
    A->orb_start = xmalloc(((size_t)norb + 1U) * sizeof(uint32_t));
    uint32_t *fill = xmalloc((size_t)norb * sizeof(uint32_t));
    uint32_t pos = 0;
    for (uint32_t a = 0; a < norb; a++) {
        uint32_t o = ord[a];
        if (osz[o] == 0U || A->order % osz[o] != 0U) die("orbit size %u does not divide the group order %u", osz[o], A->order);
        if (osz[o] > A->max_orbit) A->max_orbit = osz[o];
        A->orb_start[a] = pos;
        fill[o] = pos;
        pos += osz[o];
    }
    A->orb_start[norb] = pos;
    A->pos2col = xmalloc((size_t)ncols * sizeof(uint32_t));
    for (uint32_t j = 0; j < ncols; j++) A->pos2col[fill[oid[j]]++] = j;
    A->verified = 1;
    free(fill);
    free(ord);
    free(osz);
    free(oid);
    free(gens[0]);
    free(gens[1]);
}

/* ------------------------------------------------------------------------------------ kept-column moments */

typedef struct {
    uint64_t singles_checked, singles_bad, pairs_checked, pairs_bad, triples_checked, triples_bad;
    double sec;
    int passed;
} moments_t;

typedef struct {
    const uint64_t *R, *CM;
    uint32_t N;
    size_t nw, cw;
    atomic_uint *next;
    uint64_t pairs_checked, pairs_bad, triples_checked, triples_bad;
    uint32_t rows_done;
    int err, completed;
} mom_job_t;

static void *mitm_moment_worker(void *arg) {
    mom_job_t *J = (mom_job_t *)arg;
    uint32_t N = J->N;
    size_t nw = J->nw, cw = J->cw;
    uint64_t *v = malloc(nw * sizeof(uint64_t));
    uint64_t *acc = malloc(cw * sizeof(uint64_t));
    if (!v || !acc) {
        free(v);
        free(acc);
        J->err = 1;
        return NULL;
    }
    for (;;) {
        uint32_t i = atomic_fetch_add(J->next, 1U);
        if (i >= N) break;
        const uint64_t *ri = J->R + (size_t)i * nw;
        for (uint32_t j = i + 1U; j < N; j++) {
            const uint64_t *rj = J->R + (size_t)j * nw;
            uint64_t fold = 0;
            for (size_t w = 0; w < nw; w++) {
                v[w] = ri[w] & rj[w];
                fold ^= v[w];
            }
            J->pairs_checked++;
            if (par64(fold)) J->pairs_bad++;
            if (j + 1U >= N) continue;
            /* acc bit l = parity of |g_i & g_j & g_l|, needed for l > j only */
            size_t w0 = ((size_t)j + 1U) >> 6;
            memset(acc + w0, 0, (cw - w0) * sizeof(uint64_t));
            for (size_t w = 0; w < nw; w++) {
                uint64_t x = v[w];
                while (x) {
                    const uint64_t *col = J->CM + ((w << 6) + (size_t)__builtin_ctzll(x)) * cw;
                    x &= x - 1U;
                    for (size_t u = w0; u < cw; u++) acc[u] ^= col[u];
                }
            }
            uint64_t bad = pop64(acc[w0] & (~0ULL << (((size_t)j + 1U) & 63U)));
            for (size_t u = w0 + 1U; u < cw; u++) bad += pop64(acc[u]);
            J->triples_checked += (uint64_t)(N - 1U - j);
            J->triples_bad += bad;
        }
        J->rows_done++;
    }
    free(v);
    free(acc);
    J->completed = 1;
    return NULL;
}

static void verify_moments(const factory_t *F, int nt, moments_t *M) {
    memset(M, 0, sizeof(*M));
    double t0 = now_sec();
    uint32_t N = F->k + F->r_chk;
    size_t nw = F->nw, cw = ((size_t)N + 63U) / 64U;
    uint64_t *R = xmalloc((size_t)N * nw * sizeof(uint64_t));
    memcpy(R, F->G1, (size_t)F->k * nw * sizeof(uint64_t));
    memcpy(R + (size_t)F->k * nw, F->G0, (size_t)F->r_chk * nw * sizeof(uint64_t));
    uint64_t *CM = xcalloc((size_t)F->n * cw, sizeof(uint64_t));
    for (uint32_t l = 0; l < N; l++) {
        const uint64_t *row = R + (size_t)l * nw;
        uint32_t wt = 0;
        for (size_t w = 0; w < nw; w++) {
            uint64_t x = row[w];
            wt += pop64(x);
            while (x) {
                size_t c = (w << 6) + (size_t)__builtin_ctzll(x);
                x &= x - 1U;
                bset(CM + c * cw, l);
            }
        }
        M->singles_checked++;
        if ((wt & 1U) != (l < F->k ? 1U : 0U)) M->singles_bad++;
    }
    atomic_uint next;
    atomic_init(&next, 0U);
    mom_job_t jobs[MAX_THREADS];
    for (int t = 0; t < nt; t++) {
        memset(&jobs[t], 0, sizeof(jobs[t]));
        jobs[t].R = R;
        jobs[t].CM = CM;
        jobs[t].N = N;
        jobs[t].nw = nw;
        jobs[t].cw = cw;
        jobs[t].next = &next;
    }
    if (run_workers(mitm_moment_worker, jobs, sizeof(jobs[0]), nt, "mitm_moment_worker") != 0) die("moment workers failed");
    uint32_t rows = 0;
    for (int t = 0; t < nt; t++) {
        if (jobs[t].err || !jobs[t].completed) die("mitm_moment_worker[%d] did not complete", t);
        rows += jobs[t].rows_done;
        M->pairs_checked += jobs[t].pairs_checked;
        M->pairs_bad += jobs[t].pairs_bad;
        M->triples_checked += jobs[t].triples_checked;
        M->triples_bad += jobs[t].triples_bad;
    }
    if (rows != N || M->pairs_checked != binom_u64(N, 2) || M->triples_checked != binom_u64(N, 3))
        die("moment coverage failed (rows=%u/%u, pairs=%" PRIu64 ", triples=%" PRIu64 ")", rows, N, M->pairs_checked, M->triples_checked);
    M->passed = (M->singles_bad == 0 && M->pairs_bad == 0 && M->triples_bad == 0);
    M->sec = now_sec() - t0;
    free(R);
    free(CM);
}

/* ------------------------------------------------------------------------------------ d(RM(2, L)^perp) */

typedef struct {
    uint32_t dim_B, points, gens_verified, chain[4], distance;
    uint64_t lookups, zero_sum_found;
    int flat8_verified;
    double sec;
} bperp_t;

typedef struct {
    uint64_t hi, lo;
    uint32_t x;
} bsort_t;

static syn_t bcol(int L, uint32_t x) {
    syn_t s = {1ULL, 0ULL};
    uint32_t bit = 1;
    for (int i = 0; i < L; i++, bit++)
        if ((x >> (uint32_t)i) & 1U) {
            if (bit < 64U) s.lo |= 1ULL << bit;
            else s.hi |= 1ULL << (bit - 64U);
        }
    for (int i = 0; i < L; i++)
        for (int j = i + 1; j < L; j++, bit++)
            if (((x >> (uint32_t)i) & 1U) && ((x >> (uint32_t)j) & 1U)) {
                if (bit < 64U) s.lo |= 1ULL << bit;
                else s.hi |= 1ULL << (bit - 64U);
            }
    return s;
}

static int bsort_cmp(const void *a, const void *b) {
    const bsort_t *x = (const bsort_t *)a, *y = (const bsort_t *)b;
    if (x->hi != y->hi) return x->hi < y->hi ? -1 : 1;
    if (x->lo != y->lo) return x->lo < y->lo ? -1 : 1;
    return 0;
}

static int32_t bfind(const bsort_t *arr, uint32_t n, uint64_t lo, uint64_t hi) {
    uint32_t a = 0, b = n;
    while (a < b) {
        uint32_t m = a + ((b - a) >> 1);
        if (arr[m].hi < hi || (arr[m].hi == hi && arr[m].lo < lo)) a = m + 1U;
        else b = m;
    }
    if (a < n && arr[a].hi == hi && arr[a].lo == lo) return (int32_t)arr[a].x;
    return -1;
}

/* Orbit sizes of the group generated by the selected permutations: returns the number of orbits and
 * stores in *big the size of the largest one and in fixed_ok whether exactly the points < nfixed are
 * the singleton orbits. */
static uint32_t orbit_profile(uint32_t N, uint32_t *const *gens, int ngen, uint32_t nfixed, uint32_t *big, int *fixed_ok) {
    uint32_t *oid = xmalloc((size_t)N * sizeof(uint32_t));
    uint32_t norb = orbit_ids(N, gens, ngen, oid);
    uint32_t *osz = xcalloc(norb, sizeof(uint32_t));
    for (uint32_t x = 0; x < N; x++) osz[oid[x]]++;
    *big = 0;
    *fixed_ok = 1;
    for (uint32_t x = 0; x < N; x++) {
        uint32_t sz = osz[oid[x]];
        if (sz > *big) *big = sz;
        if ((x < nfixed) != (sz == 1U)) *fixed_ok = 0;
    }
    free(osz);
    free(oid);
    return norb;
}

static void verify_bperp(const design_t *D, bperp_t *Bp) {
    memset(Bp, 0, sizeof(*Bp));
    double t0 = now_sec();
    int L = D->L;
    uint32_t N = 1U << (uint32_t)L;
    uint32_t dimB = 1U + (uint32_t)L + (uint32_t)(L * (L - 1) / 2);
    size_t nw = (size_t)N / 64U;
    Bp->dim_B = dimB;
    Bp->points = N;
    syn_t *col = xmalloc((size_t)N * sizeof(syn_t));
    uint64_t *rows = xcalloc((size_t)dimB * nw, sizeof(uint64_t));
    for (uint32_t x = 0; x < N; x++) {
        col[x] = bcol(L, x);
        for (uint32_t t = 0; t < dimB; t++) {
            uint64_t bit = t < 64U ? (col[x].lo >> t) & 1ULL : (col[x].hi >> (t - 64U)) & 1ULL;
            if (bit) bset(rows + (size_t)t * nw, x);
        }
    }
    rsp_t R;
    rsp_build(&R, rows, dimB, nw);
    if (R.rank != dimB) die("RM(2,%d) generator matrix is rank deficient", L);

    /* Affine generators: L translations, then L(L-1) transvections x_i += x_j. */
    int ngen = L + L * (L - 1);
    uint32_t **gens = xmalloc((size_t)ngen * sizeof(uint32_t *));
    int *gj = xmalloc((size_t)ngen * sizeof(int));
    int g = 0;
    for (int i = 0; i < L; i++, g++) {
        gens[g] = xmalloc((size_t)N * sizeof(uint32_t));
        gj[g] = -1;
        for (uint32_t x = 0; x < N; x++) gens[g][x] = x ^ (1U << (uint32_t)i);
    }
    for (int i = 0; i < L; i++)
        for (int j = 0; j < L; j++) {
            if (i == j) continue;
            gens[g] = xmalloc((size_t)N * sizeof(uint32_t));
            gj[g] = j;
            for (uint32_t x = 0; x < N; x++) gens[g][x] = x ^ (((x >> (uint32_t)j) & 1U) << (uint32_t)i);
            g++;
        }
    uint64_t *tmp = xmalloc(nw * sizeof(uint64_t));
    for (g = 0; g < ngen; g++) {
        for (uint32_t t = 0; t < dimB; t++) {
            const uint64_t *src = rows + (size_t)t * nw;
            memset(tmp, 0, nw * sizeof(uint64_t));
            for (size_t w = 0; w < nw; w++) {
                uint64_t x = src[w];
                while (x) {
                    size_t p = (w << 6) + (size_t)__builtin_ctzll(x);
                    x &= x - 1U;
                    bset(tmp, gens[g][p]);
                }
            }
            if (!rsp_member(&R, tmp)) die("RM(2,%d) is not invariant under affine generator %d", L, g);
        }
        Bp->gens_verified++;
    }
    free(tmp);
    rsp_free(&R);

    /* Orbit chain: translations are transitive; transvections fix 0 and are transitive on the rest;
     * those with j != 0 also fix e_0; those with j not in {0, 1} fix the plane <e_0, e_1> pointwise
     * and are transitive outside it. */
    uint32_t **sel = xmalloc((size_t)ngen * sizeof(uint32_t *));
    uint32_t big = 0;
    int fixed_ok = 0, ns = 0;
    for (g = 0; g < L; g++) sel[ns++] = gens[g];
    if (orbit_profile(N, sel, ns, 0U, &big, &fixed_ok) != 1U || big != N) die("translations are not transitive");
    Bp->chain[0] = big;
    for (int stage = 1; stage <= 3; stage++) {
        ns = 0;
        for (g = L; g < ngen; g++)
            if (gj[g] >= stage - 1) sel[ns++] = gens[g];
        uint32_t nfixed = stage == 1 ? 1U : (stage == 2 ? 2U : 4U);
        uint32_t norb = orbit_profile(N, sel, ns, nfixed, &big, &fixed_ok);
        if (norb != nfixed + 1U || big != N - nfixed || !fixed_ok) die("affine orbit chain failed at stage %d", stage);
        Bp->chain[stage] = big;
    }
    free(sel);
    for (g = 0; g < ngen; g++) free(gens[g]);
    free(gens);
    free(gj);

    bsort_t *srt = xmalloc((size_t)N * sizeof(bsort_t));
    for (uint32_t x = 0; x < N; x++) srt[x] = (bsort_t){col[x].hi, col[x].lo, x};
    qsort(srt, N, sizeof(bsort_t), bsort_cmp);
    uint64_t found = 0;
    for (uint32_t x = 0; x < N; x++) {
        if ((srt[x].lo | srt[x].hi) == 0ULL) found++;                                         /* weight 1 */
        if (x + 1U < N && srt[x].lo == srt[x + 1U].lo && srt[x].hi == srt[x + 1U].hi) found++; /* weight 2 */
    }
    /* Sets inside the plane {0, 1, 2, 3} that contain 0, e_0, e_1. */
    syn_t s3 = {col[0].lo ^ col[1].lo ^ col[2].lo, col[0].hi ^ col[1].hi ^ col[2].hi};
    if ((s3.lo | s3.hi) == 0ULL) found++;
    if (((s3.lo ^ col[3].lo) | (s3.hi ^ col[3].hi)) == 0ULL) found++;
    /* Sets containing 0, e_0, e_1, e_2 (points 0, 1, 2, 4) and at most three further points. */
    syn_t t4 = {s3.lo ^ col[4].lo, s3.hi ^ col[4].hi};
    if ((t4.lo | t4.hi) == 0ULL) found++;
#define IS_FIXED(p) ((p) == 0U || (p) == 1U || (p) == 2U || (p) == 4U)
    int32_t z = bfind(srt, N, t4.lo, t4.hi);
    Bp->lookups++;
    if (z >= 0 && !IS_FIXED((uint32_t)z)) found++;
    for (uint32_t x = 0; x < N; x++) {
        if (IS_FIXED(x)) continue;
        uint64_t xlo = t4.lo ^ col[x].lo, xhi = t4.hi ^ col[x].hi;
        z = bfind(srt, N, xlo, xhi);
        Bp->lookups++;
        if (z > (int32_t)x && !IS_FIXED((uint32_t)z)) found++;
        for (uint32_t y = x + 1U; y < N; y++) {
            if (IS_FIXED(y)) continue;
            z = bfind(srt, N, xlo ^ col[y].lo, xhi ^ col[y].hi);
            Bp->lookups++;
            if (z > (int32_t)y && !IS_FIXED((uint32_t)z)) found++;
        }
    }
#undef IS_FIXED
    Bp->zero_sum_found = found;
    if (found != 0) die("RM(2,%d)^perp has a nonzero codeword of weight <= 7", L);
    if (D->n_F == 8U) {
        uint64_t lo = 0, hi = 0;
        for (uint32_t i = 0; i < 8U; i++) {
            lo ^= col[D->F[i]].lo;
            hi ^= col[D->F[i]].hi;
        }
        Bp->flat8_verified = (lo | hi) == 0ULL;
    }
    Bp->distance = 8;
    free(srt);
    free(rows);
    free(col);
    Bp->sec = now_sec() - t0;
}

/* ------------------------------------------------------------------------------------ syndrome mixing */

/* Replaces the check basis by an invertible random recombination, so that every syndrome bit is a
 * generic combination of all checks.  The row space, hence the code, is unchanged. */
static void mix_syndromes(const syn_t *in, uint32_t m, uint32_t sbits, uint64_t seed, syn_t *out) {
    syn_t mask[128], work[128];
    uint64_t lo_m = sbits >= 64U ? ~0ULL : ((1ULL << sbits) - 1ULL);
    uint64_t hi_m = sbits <= 64U ? 0ULL : (sbits >= 128U ? ~0ULL : ((1ULL << (sbits - 64U)) - 1ULL));
    for (uint32_t attempt = 0;; attempt++) {
        if (attempt > 1000U) die("could not draw an invertible mixing matrix");
        uint64_t st = seed + 0x9e3779b97f4a7c15ULL * (uint64_t)(attempt + 1U);
        for (uint32_t i = 0; i < sbits; i++) {
            uint64_t z[2];
            for (int q = 0; q < 2; q++) {
                st += 0x9e3779b97f4a7c15ULL;
                uint64_t x = st;
                x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
                x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
                z[q] = x ^ (x >> 31);
            }
            mask[i] = (syn_t){z[0] & lo_m, z[1] & hi_m};
            work[i] = mask[i];
        }
        uint32_t rank = 0;
        for (uint32_t bit = 0; bit < sbits && rank < sbits; bit++) {
            uint32_t p = rank;
            while (p < sbits && !((bit < 64U ? work[p].lo >> bit : work[p].hi >> (bit - 64U)) & 1ULL)) p++;
            if (p == sbits) break;
            syn_t t = work[p];
            work[p] = work[rank];
            work[rank] = t;
            for (uint32_t q = 0; q < sbits; q++)
                if (q != rank && ((bit < 64U ? work[q].lo >> bit : work[q].hi >> (bit - 64U)) & 1ULL)) {
                    work[q].lo ^= work[rank].lo;
                    work[q].hi ^= work[rank].hi;
                }
            rank++;
        }
        if (rank == sbits) break;
    }
    for (uint32_t c = 0; c < m; c++) {
        syn_t o = {0, 0};
        for (uint32_t i = 0; i < sbits; i++) {
            uint64_t b = (uint64_t)(par64(mask[i].lo & in[c].lo) ^ par64(mask[i].hi & in[c].hi));
            if (i < 64U) o.lo |= b << i;
            else o.hi |= b << (i - 64U);
        }
        out[c] = o;
    }
}

/* ------------------------------------------------------------------------------------ stage 2 types */

#define FSW 3          /* a factory syndrome holds at most 64 * FSW check bits */
#define S2_MAX_SLACK 3 /* largest slack weight s_P + 2 s_K that stage 2 enumerates */
enum { SL_NONE = 0, SL_P, SL_PP, SL_K, SL_PPP, SL_PK, SL_TYPES };

typedef struct {
    uint64_t w[FSW];
} fsyn_t;

typedef struct {
    fsyn_t s;
    uint32_t a, b;
} s2ent_t;

typedef struct {
    uint64_t words[MAXW + 1]; /* canonical base words lifted, by weight of the base word */
    uint64_t lifts[MAXW + 1]; /* lifts covered, by weight of the base word */
    uint64_t acc[MAXW + 1];   /* lifts with G_0 e = 0, by weight of e */
    uint64_t harm[MAXW + 1];  /* of these, lifts with G_1 e != 0 */
    uint64_t by_slack[SL_TYPES];
    int has_min;
    uint32_t min_w, min_cols[MAXW]; /* least accepted lift: smallest weight, then least sorted column list */
    int has_word;
    uint32_t word_w, word_pts[MAXW]; /* least canonical base word: smallest weight, then least sorted point list */
} s2tally_t;

typedef struct {
    int W, tampered;
    uint32_t nP, nK, bits;
    fsyn_t *sig0, *sig1, *kap; /* by base column: column on copy 0, on copy 1, and their sum */
    fsyn_t *sigP;              /* by index in points_P: the kept copy */
    uint32_t *col0, *col1, *colP;
    const uint32_t *pts;   /* base column -> point */
    s2ent_t *T1, *T2, *TK; /* sorted by syndrome: kept copies of P, unordered pairs of them, two-copy columns */
    size_t n1, n2, nk;
    uint64_t n3; /* triples i < a < b of kept copies of P, counted from the pair table */
    const uint64_t *G0, *G1;
    uint32_t r_chk, k;
    size_t nw;
    uint32_t dim_B, rank_beta, rank_slack, rank_joint;
} stage2_t;

/* ------------------------------------------------------------------------------------ search context */

typedef struct {
    uint32_t m, sbits;
    const uint64_t *labels; /* per column, NULL when every codeword counts */
    size_t nw_lbl;
    const uint32_t *pos2col;
    uint32_t n_anchor;
    const uint32_t *anchor_pos;
    uint64_t *slo, *shi; /* mixed syndromes by position */
    /* pair blocks for the current number of pass bits */
    uint32_t B, NB;
    uint64_t *skey;
    uint32_t *sbeta, *sstart, *sidx;
    size_t n_pairs;
    uint32_t *bstart;
    uint64_t *pk;
    uint32_t *pf;
    uint16_t *pi, *pj;
    /* anchored search configuration */
    int t, qlo, qhi, tampered;
    int self_q;              /* t - 1 when weight 2t is searched, else -1 (see self_join) */
    const uint8_t *is_anchor; /* by position */
    uint32_t fwmask, pb_bits;
    /* raw recheck */
    const uint64_t *raw_rows;
    uint32_t raw_n_rows;
    size_t raw_nw;
    const stage2_t *stage2; /* NULL in direct mode */
} sctx_t;

typedef struct {
    uint64_t acc[MAXW + 1], harm[MAXW + 1];
    int has_wit[MAXW + 1];
    uint32_t wit[MAXW + 1][MAXW];
    s2tally_t s2;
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

/* Pairs (i < j) of positions grouped by the B pass bits of their syndrome sum; inside a block the
 * smaller position i decreases, so "pairs with i > p" is a prefix of the block. */
static void pairs_build(sctx_t *S, uint32_t B) {
    uint32_t m = S->m, NB = 1U << B;
    S->B = B;
    S->NB = NB;
    S->skey = xmalloc((size_t)m * sizeof(uint64_t));
    S->sbeta = xmalloc((size_t)m * sizeof(uint32_t));
    for (uint32_t p = 0; p < m; p++) {
        S->sbeta[p] = (uint32_t)(S->slo[p] & (uint64_t)(NB - 1U));
        S->skey[p] = (S->slo[p] >> B) | (S->shi[p] << (64U - B));
    }
    S->sstart = xcalloc((size_t)NB + 1U, sizeof(uint32_t));
    S->sidx = xmalloc((size_t)m * sizeof(uint32_t));
    for (uint32_t p = 0; p < m; p++) S->sstart[S->sbeta[p] + 1U]++;
    for (uint32_t b = 0; b < NB; b++) S->sstart[b + 1U] += S->sstart[b];
    uint32_t *cur = xmalloc((size_t)NB * sizeof(uint32_t));
    memcpy(cur, S->sstart, (size_t)NB * sizeof(uint32_t));
    for (uint32_t p = 0; p < m; p++) S->sidx[cur[S->sbeta[p]]++] = p;
    size_t np = (size_t)m * (size_t)(m - 1U) / 2U;
    if (np >= 0xFFFFFFFFULL) die("too many column pairs");
    S->n_pairs = np;
    S->bstart = xcalloc((size_t)NB + 1U, sizeof(uint32_t));
    for (uint32_t i = 0; i < m; i++)
        for (uint32_t j = i + 1U; j < m; j++) S->bstart[(S->sbeta[i] ^ S->sbeta[j]) + 1U]++;
    for (uint32_t b = 0; b < NB; b++) S->bstart[b + 1U] += S->bstart[b];
    memcpy(cur, S->bstart, (size_t)NB * sizeof(uint32_t));
    S->pk = xmalloc(np * sizeof(uint64_t));
    S->pf = xmalloc(np * sizeof(uint32_t));
    S->pi = xmalloc(np * sizeof(uint16_t));
    S->pj = xmalloc(np * sizeof(uint16_t));
    for (uint32_t ii = m; ii-- > 0U;) {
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

/* A zero-syndrome set found by the search is rechecked on the raw check rows. */
static void raw_recheck(const sctx_t *S, const uint32_t *pos, int cnt) {
    if (S->tampered || !S->raw_rows) return;
    for (uint32_t r = 0; r < S->raw_n_rows; r++) {
        const uint64_t *row = S->raw_rows + (size_t)r * S->raw_nw;
        int par = 0;
        for (int a = 0; a < cnt; a++) par ^= bget(row, S->pos2col[pos[a]]);
        if (par) die("internal error: a zero-syndrome set fails the raw check rows");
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

/* ------------------------------------------------------------------------------------ stage 2 */

static inline void fs_add(fsyn_t *d, const fsyn_t *s) {
    for (int i = 0; i < FSW; i++) d->w[i] ^= s->w[i];
}

static inline int fs_is_zero(const fsyn_t *a) {
    uint64_t x = 0;
    for (int i = 0; i < FSW; i++) x |= a->w[i];
    return x == 0ULL;
}

static inline int fs_order(const fsyn_t *a, const fsyn_t *b) {
    for (int i = FSW - 1; i >= 0; i--)
        if (a->w[i] != b->w[i]) return a->w[i] < b->w[i] ? -1 : 1;
    return 0;
}

static int s2ent_cmp(const void *x, const void *y) {
    const s2ent_t *a = (const s2ent_t *)x, *b = (const s2ent_t *)y;
    int c = fs_order(&a->s, &b->s);
    if (c) return c;
    if (a->a != b->a) return a->a < b->a ? -1 : 1;
    return a->b < b->b ? -1 : (a->b > b->b ? 1 : 0);
}

/* First entry of a sorted table whose syndrome is not below the key. */
static size_t s2_lower(const s2ent_t *T, size_t n, const fsyn_t *key) {
    size_t lo = 0, hi = n;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (fs_order(&T[mid].s, key) < 0) lo = mid + 1U;
        else hi = mid;
    }
    return lo;
}

/* Syndromes of the factory columns that stage 2 uses, read off the reconstructed G_0. */
static void stage2_build(const design_t *D, const factory_t *F, const base_t *Bc, int W, stage2_t *Z) {
    memset(Z, 0, sizeof(*Z));
    if (F->r_chk > 64U * (uint32_t)FSW) die("%u factory checks exceed the %d-bit stage-2 syndromes", F->r_chk, 64 * FSW);
    Z->W = W;
    Z->nP = D->n_P;
    Z->nK = Bc->nb;
    Z->bits = F->r_chk;
    Z->G0 = F->G0;
    Z->G1 = F->G1;
    Z->r_chk = F->r_chk;
    Z->k = F->k;
    Z->nw = F->nw;
    Z->pts = Bc->pts;
    fsyn_t *col = xcalloc(F->n, sizeof(fsyn_t));
    for (uint32_t c = 0; c < F->r_chk; c++) {
        const uint64_t *row = F->G0 + (size_t)c * F->nw;
        for (size_t w = 0; w < F->nw; w++) {
            uint64_t x = row[w];
            while (x) {
                size_t j = (w << 6) + (size_t)__builtin_ctzll(x);
                x &= x - 1U;
                col[j].w[c >> 6] |= 1ULL << (c & 63U);
            }
        }
    }
    Z->sig0 = xmalloc((size_t)Z->nK * sizeof(fsyn_t));
    Z->sig1 = xmalloc((size_t)Z->nK * sizeof(fsyn_t));
    Z->kap = xmalloc((size_t)Z->nK * sizeof(fsyn_t));
    Z->col0 = xmalloc((size_t)Z->nK * sizeof(uint32_t));
    Z->col1 = xmalloc((size_t)Z->nK * sizeof(uint32_t));
    for (uint32_t j = 0; j < Z->nK; j++) {
        int32_t c0 = F->coord2col[Bc->pts[j]], c1 = F->coord2col[F->N + Bc->pts[j]];
        if (c0 < 0 || c1 < 0) die("a base point has a punctured copy");
        Z->col0[j] = (uint32_t)c0;
        Z->col1[j] = (uint32_t)c1;
        Z->sig0[j] = col[c0];
        Z->sig1[j] = col[c1];
        Z->kap[j] = col[c0];
        fs_add(&Z->kap[j], &col[c1]);
    }
    Z->sigP = xmalloc((size_t)Z->nP * sizeof(fsyn_t));
    Z->colP = xmalloc((size_t)Z->nP * sizeof(uint32_t));
    for (uint32_t i = 0; i < Z->nP; i++) {
        int32_t c = F->coord2col[(uint32_t)(1U - D->h[i]) * F->N + D->P[i]];
        if (c < 0) die("a punctured point has no kept copy");
        Z->colP[i] = (uint32_t)c;
        Z->sigP[i] = col[c];
    }
    free(col);
}

/* For a point x let slack(x) be the syndrome of the kept copy of x when x is in P, and the sum of the
 * syndromes of its two copies otherwise, and let beta(x) be the evaluation vector of RM(2, L) at x.
 * The three ranks computed here (of the vectors beta(x), of the vectors slack(x) and of the joined
 * vectors (beta(x) | slack(x)) over all 2^L points) are equal exactly when slack = M beta for an
 * injective linear map M.  A set of points then has zero slack sum exactly when its indicator is
 * orthogonal to RM(2, L). */
static void stage2_check_slack(const design_t *D, const base_t *Bc, stage2_t *Z) {
    uint32_t N = 1U << (uint32_t)D->L;
    size_t nw = 2U + (size_t)FSW;
    uint64_t *M = xcalloc((size_t)N * nw, sizeof(uint64_t)), *T = xmalloc((size_t)N * nw * sizeof(uint64_t));
    uint8_t *seen = xcalloc(N, 1);
    for (uint32_t j = 0; j < Z->nK; j++) {
        uint32_t x = Bc->pts[j];
        syn_t b = bcol(D->L, x);
        uint64_t *row = M + (size_t)x * nw;
        row[0] = b.lo;
        row[1] = b.hi;
        for (int i = 0; i < FSW; i++) row[2 + i] = Z->kap[j].w[i];
        seen[x]++;
    }
    for (uint32_t i = 0; i < Z->nP; i++) {
        uint32_t x = D->P[i];
        syn_t b = bcol(D->L, x);
        uint64_t *row = M + (size_t)x * nw;
        row[0] = b.lo;
        row[1] = b.hi;
        for (int t = 0; t < FSW; t++) row[2 + t] = Z->sigP[i].w[t];
        seen[x]++;
    }
    for (uint32_t x = 0; x < N; x++)
        if (seen[x] != 1U) die("slack column bookkeeping failed at point %u", x);
    free(seen);
    rsp_t R;
    rsp_build(&R, M, N, nw);
    Z->rank_joint = R.rank;
    rsp_free(&R);
    memcpy(T, M, (size_t)N * nw * sizeof(uint64_t));
    for (uint32_t x = 0; x < N; x++)
        for (int i = 0; i < FSW; i++) T[(size_t)x * nw + 2U + (size_t)i] = 0;
    rsp_build(&R, T, N, nw);
    Z->rank_beta = R.rank;
    rsp_free(&R);
    memcpy(T, M, (size_t)N * nw * sizeof(uint64_t));
    for (uint32_t x = 0; x < N; x++) T[(size_t)x * nw] = T[(size_t)x * nw + 1U] = 0;
    rsp_build(&R, T, N, nw);
    Z->rank_slack = R.rank;
    rsp_free(&R);
    Z->dim_B = 1U + (uint32_t)D->L + (uint32_t)(D->L * (D->L - 1) / 2);
    free(T);
    free(M);
}

static void stage2_tables(stage2_t *Z) {
    uint32_t nP = Z->nP;
    Z->n1 = nP;
    Z->T1 = xmalloc((size_t)nP * sizeof(s2ent_t));
    for (uint32_t i = 0; i < nP; i++) Z->T1[i] = (s2ent_t){Z->sigP[i], i, NONE32};
    qsort(Z->T1, Z->n1, sizeof(s2ent_t), s2ent_cmp);
    Z->n2 = (size_t)nP * (size_t)(nP - 1U) / 2U;
    Z->T2 = xmalloc(Z->n2 * sizeof(s2ent_t));
    size_t at = 0;
    for (uint32_t i = 0; i < nP; i++)
        for (uint32_t j = i + 1U; j < nP; j++) {
            s2ent_t e = {Z->sigP[i], i, j};
            fs_add(&e.s, &Z->sigP[j]);
            Z->T2[at++] = e;
            Z->n3 += (uint64_t)i;
        }
    if (at != Z->n2) die("pair table bookkeeping failed");
    qsort(Z->T2, Z->n2, sizeof(s2ent_t), s2ent_cmp);
    Z->nk = Z->nK;
    Z->TK = xmalloc((size_t)Z->nK * sizeof(s2ent_t));
    for (uint32_t j = 0; j < Z->nK; j++) Z->TK[j] = (s2ent_t){Z->kap[j], j, NONE32};
    qsort(Z->TK, Z->nk, sizeof(s2ent_t), s2ent_cmp);
}

static void stage2_free(stage2_t *Z) {
    free(Z->sig0);
    free(Z->sig1);
    free(Z->kap);
    free(Z->sigP);
    free(Z->col0);
    free(Z->col1);
    free(Z->colP);
    free(Z->T1);
    free(Z->T2);
    free(Z->TK);
    memset(Z, 0, sizeof(*Z));
}

/* A lift with zero syndrome.  Outside the tamper runs it is rechecked on the raw rows of G_0 and its
 * G_1 label is computed; in a tamper run the raw matrices no longer describe the searched columns and
 * every accepted lift is counted as harmful. */
static void stage2_accept(const stage2_t *Z, s2tally_t *Y, int type, const uint32_t *cols, int cnt) {
    if (cnt < 1 || cnt > MAXW) die("internal error: lift weight out of range");
    int harmful = 1;
    if (!Z->tampered) {
        for (uint32_t r = 0; r < Z->r_chk; r++) {
            const uint64_t *row = Z->G0 + (size_t)r * Z->nw;
            int par = 0;
            for (int a = 0; a < cnt; a++) par ^= bget(row, cols[a]);
            if (par) die("internal error: an accepted lift fails the raw check rows");
        }
        harmful = 0;
        for (uint32_t r = 0; r < Z->k && !harmful; r++) {
            const uint64_t *row = Z->G1 + (size_t)r * Z->nw;
            int par = 0;
            for (int a = 0; a < cnt; a++) par ^= bget(row, cols[a]);
            harmful = par;
        }
    }
    Y->acc[cnt]++;
    if (harmful) Y->harm[cnt]++;
    Y->by_slack[type]++;
    uint32_t srt[MAXW];
    for (int a = 0; a < cnt; a++) {
        uint32_t v = cols[a];
        int b = a;
        while (b > 0 && srt[b - 1] > v) {
            srt[b] = srt[b - 1];
            b--;
        }
        srt[b] = v;
    }
    int better = !Y->has_min || (uint32_t)cnt < Y->min_w;
    if (!better && (uint32_t)cnt == Y->min_w)
        for (int a = 0; a < cnt; a++)
            if (srt[a] != Y->min_cols[a]) {
                better = srt[a] < Y->min_cols[a];
                break;
            }
    if (better) {
        Y->has_min = 1;
        Y->min_w = (uint32_t)cnt;
        memcpy(Y->min_cols, srt, (size_t)cnt * sizeof(uint32_t));
    }
}

static inline int in_word(const uint32_t *bc, int w, uint32_t x) {
    for (int a = 0; a < w; a++)
        if (bc[a] == x) return 1;
    return 0;
}

/* Every lift of the base word with base columns bc[0..w-1] and total weight at most Z->W. */
static void stage2_word(const stage2_t *Z, s2tally_t *Y, int w, const uint32_t *bc) {
    int slack = Z->W - w;
    if (w < 1 || slack < 0) die("internal error: base word weight %d outside [1, %d]", w, Z->W);
    if (slack > S2_MAX_SLACK) die("stage 2 does not enumerate slack weight %d (a base word of weight %d was found)", slack, w);
    uint64_t nP = Z->nP, free_k = (uint64_t)Z->nK - (uint64_t)w, per = 1;
    if (Z->n1 != (size_t)nP || Z->nk != (size_t)Z->nK) die("internal error: slack tables are incomplete");
    if (slack >= 1) per += (uint64_t)Z->n1;
    if (slack >= 2) per += (uint64_t)Z->n2 + free_k;
    if (slack >= 3) per += Z->n3 + nP * free_k;
    Y->words[w]++;
    Y->lifts[w] += per << w;
    uint32_t wp[MAXW];
    for (int a = 0; a < w; a++) { /* the word as a sorted list of points */
        uint32_t v = Z->pts[bc[a]];
        int b = a;
        while (b > 0 && wp[b - 1] > v) {
            wp[b] = wp[b - 1];
            b--;
        }
        wp[b] = v;
    }
    int lighter = !Y->has_word || (uint32_t)w < Y->word_w;
    if (!lighter && (uint32_t)w == Y->word_w)
        for (int a = 0; a < w; a++)
            if (wp[a] != Y->word_pts[a]) {
                lighter = wp[a] < Y->word_pts[a];
                break;
            }
    if (lighter) {
        Y->has_word = 1;
        Y->word_w = (uint32_t)w;
        memcpy(Y->word_pts, wp, (size_t)w * sizeof(uint32_t));
    }
    fsyn_t t;
    memset(&t, 0, sizeof(t));
    for (int a = 0; a < w; a++) fs_add(&t, &Z->sig0[bc[a]]);
    uint32_t mask = 0, cols[MAXW];
    for (uint32_t g = 0; g < (1U << w); g++) {
        if (g) { /* Gray code: one copy bit changes per step */
            int bit = __builtin_ctz(g);
            mask ^= 1U << bit;
            fs_add(&t, &Z->kap[bc[bit]]);
        }
        for (int a = 0; a < w; a++) cols[a] = ((mask >> a) & 1U) ? Z->col1[bc[a]] : Z->col0[bc[a]];
        if (fs_is_zero(&t)) stage2_accept(Z, Y, SL_NONE, cols, w);
        if (slack >= 1)
            for (size_t e = s2_lower(Z->T1, Z->n1, &t); e < Z->n1 && fs_order(&Z->T1[e].s, &t) == 0; e++) {
                cols[w] = Z->colP[Z->T1[e].a];
                stage2_accept(Z, Y, SL_P, cols, w + 1);
            }
        if (slack >= 2) {
            for (size_t e = s2_lower(Z->T2, Z->n2, &t); e < Z->n2 && fs_order(&Z->T2[e].s, &t) == 0; e++) {
                cols[w] = Z->colP[Z->T2[e].a];
                cols[w + 1] = Z->colP[Z->T2[e].b];
                stage2_accept(Z, Y, SL_PP, cols, w + 2);
            }
            for (size_t e = s2_lower(Z->TK, Z->nk, &t); e < Z->nk && fs_order(&Z->TK[e].s, &t) == 0; e++) {
                uint32_t x = Z->TK[e].a;
                if (in_word(bc, w, x)) continue;
                cols[w] = Z->col0[x];
                cols[w + 1] = Z->col1[x];
                stage2_accept(Z, Y, SL_K, cols, w + 2);
            }
        }
        if (slack >= 3)
            for (uint32_t i = 0; i < Z->nP; i++) {
                fsyn_t u = t;
                fs_add(&u, &Z->sigP[i]);
                for (size_t e = s2_lower(Z->T2, Z->n2, &u); e < Z->n2 && fs_order(&Z->T2[e].s, &u) == 0; e++) {
                    if (Z->T2[e].a <= i) continue; /* each triple once: i < a < b */
                    cols[w] = Z->colP[i];
                    cols[w + 1] = Z->colP[Z->T2[e].a];
                    cols[w + 2] = Z->colP[Z->T2[e].b];
                    stage2_accept(Z, Y, SL_PPP, cols, w + 3);
                }
                for (size_t e = s2_lower(Z->TK, Z->nk, &u); e < Z->nk && fs_order(&Z->TK[e].s, &u) == 0; e++) {
                    uint32_t x = Z->TK[e].a;
                    if (in_word(bc, w, x)) continue;
                    cols[w] = Z->colP[i];
                    cols[w + 1] = Z->col0[x];
                    cols[w + 2] = Z->col1[x];
                    stage2_accept(Z, Y, SL_PK, cols, w + 3);
                }
            }
    }
}

/* Stage 2 on a zero-syndrome set of the base code, given by positions in the canonical order.  Only
 * canonical sets are lifted: the verified group acts on the factory by the same permutation of the
 * points on both copies, so the lifts of an image of the set are the images of its lifts. */
static void lift_set(const sctx_t *S, counts_t *C, int weight, const uint32_t *pos) {
    if (!S->stage2) return;
    uint32_t first = pos[0], bc[MAXW];
    for (int a = 1; a < weight; a++)
        if (pos[a] < first) first = pos[a];
    if (!S->is_anchor[first]) {
        if (weight >= 5) die("internal error: the anchored search returned a non-canonical set");
        return;
    }
    for (int a = 0; a < weight; a++) bc[a] = S->pos2col[pos[a]];
    stage2_word(S->stage2, &C->s2, weight, bc);
}

static void s2_merge_word(s2tally_t *into, const s2tally_t *from);

static void s2_merge(s2tally_t *into, const s2tally_t *from) {
    for (int w = 0; w <= MAXW; w++) {
        into->words[w] += from->words[w];
        into->lifts[w] += from->lifts[w];
        into->acc[w] += from->acc[w];
        into->harm[w] += from->harm[w];
    }
    for (int t = 0; t < SL_TYPES; t++) into->by_slack[t] += from->by_slack[t];
    s2_merge_word(into, from);
    if (!from->has_min) return;
    int better = !into->has_min || from->min_w < into->min_w;
    if (!better && from->min_w == into->min_w)
        for (uint32_t a = 0; a < from->min_w; a++)
            if (from->min_cols[a] != into->min_cols[a]) {
                better = from->min_cols[a] < into->min_cols[a];
                break;
            }
    if (better) {
        into->has_min = 1;
        into->min_w = from->min_w;
        memcpy(into->min_cols, from->min_cols, sizeof(into->min_cols));
    }
}

static void s2_merge_word(s2tally_t *into, const s2tally_t *from) {
    if (!from->has_word) return;
    int lighter = !into->has_word || from->word_w < into->word_w;
    if (!lighter && from->word_w == into->word_w)
        for (uint32_t a = 0; a < from->word_w; a++)
            if (from->word_pts[a] != into->word_pts[a]) {
                lighter = from->word_pts[a] < into->word_pts[a];
                break;
            }
    if (lighter) {
        into->has_word = 1;
        into->word_w = from->word_w;
        memcpy(into->word_pts, from->word_pts, sizeof(into->word_pts));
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
    uint64_t hi, lo;
    uint32_t pos;
} sps_t;

static int sps_cmp(const void *a, const void *b) {
    const sps_t *x = (const sps_t *)a, *y = (const sps_t *)b;
    if (x->hi != y->hi) return x->hi < y->hi ? -1 : 1;
    if (x->lo != y->lo) return x->lo < y->lo ? -1 : 1;
    return x->pos < y->pos ? -1 : (x->pos > y->pos ? 1 : 0);
}

/* Exact totals of zero-syndrome sets of weight 1..maxw (maxw <= 4) over all columns. */
static void low_weights(const sctx_t *S, int maxw, counts_t *C) {
    uint32_t m = S->m, pos[4];
    for (uint32_t p = 0; p < m; p++)
        if ((S->slo[p] | S->shi[p]) == 0ULL) {
            pos[0] = p;
            record_set(S, C, 1, pos);
            lift_set(S, C, 1, pos);
        }
    if (maxw < 2) return;
    sps_t *srt = xmalloc((size_t)m * sizeof(sps_t));
    for (uint32_t p = 0; p < m; p++) srt[p] = (sps_t){S->shi[p], S->slo[p], p};
    qsort(srt, m, sizeof(sps_t), sps_cmp);
    for (uint32_t a = 0; a < m;) {
        uint32_t b = a + 1U;
        while (b < m && srt[b].lo == srt[a].lo && srt[b].hi == srt[a].hi) b++;
        for (uint32_t u = a; u < b; u++)
            for (uint32_t v = u + 1U; v < b; v++) {
                pos[0] = srt[u].pos;
                pos[1] = srt[v].pos;
                record_set(S, C, 2, pos);
                lift_set(S, C, 2, pos);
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
            if ((S->slo[s] ^ S->slo[i] ^ S->slo[j]) | (S->shi[s] ^ S->shi[i] ^ S->shi[j])) continue;
            pos[0] = s;
            pos[1] = i;
            pos[2] = j;
            record_set(S, &raw, 3, pos);
            if (s < i) lift_set(S, C, 3, pos); /* the set is met three times; lifted for the split with s first */
        }
    }
    if (raw.acc[3] % 3U || raw.harm[3] % 3U) die("weight-3 split counts are not divisible by 3");
    C->acc[3] = raw.acc[3] / 3U;
    C->harm[3] = raw.harm[3] / 3U;
    C->has_wit[3] = raw.has_wit[3];
    memcpy(C->wit[3], raw.wit[3], sizeof(raw.wit[3]));
    if (maxw < 4) return;
    uint32_t maxblk = 0;
    for (uint32_t b = 0; b < S->NB; b++)
        if (S->bstart[b + 1U] - S->bstart[b] > maxblk) maxblk = S->bstart[b + 1U] - S->bstart[b];
    kidx_t *ks = xmalloc((size_t)maxblk * sizeof(kidx_t));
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
                    if ((S->slo[i1] ^ S->slo[j1] ^ S->slo[i2] ^ S->slo[j2]) | (S->shi[i1] ^ S->shi[j1] ^ S->shi[i2] ^ S->shi[j2])) continue;
                    pos[0] = i1;
                    pos[1] = j1;
                    pos[2] = i2;
                    pos[3] = j2;
                    record_set(S, &raw, 4, pos);
                    if (j1 < i2 || j2 < i1) lift_set(S, C, 4, pos); /* of its three pairings, the one that splits the sorted set in the middle */
                }
            a = e;
        }
    }
    free(ks);
    if (raw.acc[4] % 3U || raw.harm[4] % 3U) die("weight-4 split counts are not divisible by 3");
    C->acc[4] = raw.acc[4] / 3U;
    C->harm[4] = raw.harm[4] / 3U;
    C->has_wit[4] = raw.has_wit[4];
    memcpy(C->wit[4], raw.wit[4], sizeof(raw.wit[4]));
}

/* ------------------------------------------------------------------------------------ anchored search */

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
    atomic_uint *done; /* passes finished by all workers, for --progress */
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

/* A query {pa} + Q whose key matches a table record: confirm on the full syndromes and count it when
 * the split is the canonical one (every table position after every query position). */
static void confirm_hit(const sctx_t *S, thr_t *T, int weight, uint32_t pa, uint32_t ks, uint32_t pidx, uint64_t ids) {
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
    uint64_t lo = 0, hi = 0;
    for (int a = 0; a < n; a++) {
        lo ^= S->slo[pos[a]];
        hi ^= S->shi[pos[a]];
    }
    if (lo | hi) return;
    record_set(S, &T->C, weight, pos);
    lift_set(S, &T->C, weight, pos);
}

/* Order of the records inside a level-1 bucket: the 16 key bits above the bucket bits, then the key. */
static inline int rec_before(uint64_t ka, uint64_t kb, uint32_t b1) {
    uint32_t da = (uint32_t)(ka >> b1) & 0xFFFFU, db = (uint32_t)(kb >> b1) & 0xFFFFU;
    return da != db ? da < db : ka < kb;
}

static void lookup_key(const sctx_t *S, thr_t *T, uint64_t key, int weight, uint32_t pa, uint32_t ks, uint32_t pidx) {
    uint32_t b1 = S->pb_bits, b = (uint32_t)(key & (uint64_t)((1U << b1) - 1U));
    uint32_t lo = T->pref[b], end = T->pref[b + 1U], hi = end;
    while (lo < hi) {
        uint32_t mid = lo + ((hi - lo) >> 1);
        if (rec_before(T->srt[mid].key, key, b1)) lo = mid + 1U;
        else hi = mid;
    }
    for (; lo < end && T->srt[lo].key == key; lo++) confirm_hit(S, T, weight, pa, ks, pidx, T->srt[lo].ids);
}

/* Weight 2t.  A canonical set of weight 2t splits as A < B with |A| = |B| = t, where A starts at an
 * anchor; A and B are both table records and have the same syndrome.  (Looking A up as a query would
 * always find A itself.)  So this weight is read off the sorted table: every pair of records with
 * equal keys is confirmed on the full syndromes. */
static void confirm_pair(const sctx_t *S, thr_t *T, uint64_t a, uint64_t b) {
    int t = S->t;
    uint32_t amin = (uint32_t)(a & 0xFFFFU), amax = (uint32_t)((a >> (16 * (t - 1))) & 0xFFFFU), bmin = (uint32_t)(b & 0xFFFFU);
    if (!S->is_anchor[amin] || bmin <= amax) return;
    uint32_t pos[MAXW];
    uint64_t lo = 0, hi = 0;
    for (int u = 0; u < t; u++) {
        pos[u] = (uint32_t)((a >> (16 * u)) & 0xFFFFU);
        pos[t + u] = (uint32_t)((b >> (16 * u)) & 0xFFFFU);
    }
    for (int u = 0; u < 2 * t; u++) {
        lo ^= S->slo[pos[u]];
        hi ^= S->shi[pos[u]];
    }
    if (lo | hi) return;
    record_set(S, &T->C, 2 * t, pos);
    lift_set(S, &T->C, 2 * t, pos);
}

static void self_join(const sctx_t *S, thr_t *T, size_t cnt) {
    uint32_t npb = 1U << S->pb_bits;
    uint64_t starts = 0;
    for (size_t i = 0; i < cnt; i++) starts += S->is_anchor[T->srt[i].ids & 0xFFFFU];
    T->queries[S->self_q] += starts; /* table sets that start at an anchor: the A sides */
    for (uint32_t b = 0; b < npb; b++) {
        uint32_t e = T->pref[b + 1U];
        for (uint32_t u = T->pref[b]; u + 1U < e;) {
            uint32_t v = u + 1U;
            while (v < e && T->srt[v].key == T->srt[u].key) v++;
            for (uint32_t x = u; x + 1U < v; x++)
                for (uint32_t y = x + 1U; y < v; y++) {
                    confirm_pair(S, T, T->srt[x].ids, T->srt[y].ids);
                    confirm_pair(S, T, T->srt[y].ids, T->srt[x].ids);
                }
            u = v;
        }
    }
}

/* Queries {pa} (+ single ks) + pair from block blk with smaller position > thr. */
static inline uint64_t scan_pairs(const sctx_t *S, thr_t *T, uint32_t blk, uint32_t thr, uint64_t kk, int weight, uint32_t pa, uint32_t ks) {
    const uint16_t *pi = S->pi;
    const uint32_t *pf = S->pf;
    const uint64_t *bm = T->bm;
    uint32_t bs = S->bstart[blk], be = S->bstart[blk + 1U], idx = bs, fb = (uint32_t)kk, wmask = S->fwmask;
    for (; idx < be && pi[idx] > thr; idx++) {
        if (filter_test(bm, fb ^ pf[idx], wmask)) lookup_key(S, T, kk ^ S->pk[idx], weight, pa, ks, idx);
    }
    return (uint64_t)(idx - bs);
}

static void do_pass(const sctx_t *S, thr_t *T, uint32_t pass) {
    uint32_t m = S->m, wmask = S->fwmask;
    const uint16_t *pi = S->pi, *pj = S->pj;
    const uint64_t *pk = S->pk;
    size_t cnt = 0;
    memset(T->bm, 0, ((size_t)wmask + 1U) * sizeof(uint64_t));

    /* 1. Materialise every t-set whose syndrome has pass bits equal to `pass`. */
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
        for (uint32_t k = 0; k < m; k++) {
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

    /* 2. Sort.  Level 1: counting sort on the low b1 key bits into buckets that fit the cache.
     * Level 2, per bucket: two byte-wise counting passes on the next 16 key bits (through T->rec as
     * scratch), then an insertion sort that settles records sharing those 16 bits. */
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

    if (S->self_q >= 0) self_join(S, T, cnt);

    /* 3. Queries {anchor} + Q with the same pass bits (|Q| = t - 1 is handled by self_join). */
    int t = S->t;
    for (uint32_t ai = 0; ai < S->n_anchor; ai++) {
        uint32_t pa = S->anchor_pos[ai], tgt = pass ^ S->sbeta[pa];
        uint64_t ka = S->skey[pa];
        if (S->qlo <= 0 && S->qhi >= 0 && tgt == 0U) {
            T->queries[0]++;
            if (filter_test(T->bm, (uint32_t)ka, wmask)) lookup_key(S, T, ka, 1 + t, pa, NONE32, NONE32);
        }
        if (S->qlo <= 1 && S->qhi >= 1 && S->self_q != 1) {
            for (uint32_t u = S->sstart[tgt]; u < S->sstart[tgt + 1U]; u++) {
                uint32_t k = S->sidx[u];
                if (k <= pa) continue;
                T->queries[1]++;
                uint64_t key = ka ^ S->skey[k];
                if (filter_test(T->bm, (uint32_t)key, wmask)) lookup_key(S, T, key, 2 + t, pa, k, NONE32);
            }
        }
        if (S->qlo <= 2 && S->qhi >= 2 && S->self_q != 2) T->queries[2] += scan_pairs(S, T, tgt, pa, ka, 3 + t, pa, NONE32);
        if (S->qlo <= 3 && S->qhi >= 3 && S->self_q != 3) {
            for (uint32_t k = pa + 1U; k < m; k++) {
                if (k + 3U < m) {
                    uint32_t nb = S->bstart[tgt ^ S->sbeta[k + 3U]];
                    __builtin_prefetch(pi + nb);
                    __builtin_prefetch(S->pf + nb);
                }
                T->queries[3] += scan_pairs(S, T, tgt ^ S->sbeta[k], k, ka ^ S->skey[k], 4 + t, pa, k);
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
    double sec;
} anch_stats_t;

/* Weights 5..W: canonical zero-syndrome sets {anchor} + Q + T with |T| = t and |Q| = w - 1 - t. */
static void anchored_search(sctx_t *S, int W, int nt, uint32_t pass_bits_opt, uint32_t filter_bits_opt, int progress, counts_t *C, anch_stats_t *St) {
    double t0 = now_sec();
    memset(St, 0, sizeof(*St));
    uint32_t m = S->m;
    int t = W >= 8 ? 4 : (W >= 6 ? 3 : 2);
    if (m < (uint32_t)(t + 2)) die("too few columns for the anchored search");
    S->t = t;
    S->qlo = 5 - 1 - t;
    S->qhi = W - 1 - t;
    S->self_q = (S->qlo <= t - 1 && t - 1 <= S->qhi) ? t - 1 : -1;
    uint64_t total = binom_u64(m, (uint32_t)t);
    uint64_t npairs = (uint64_t)m * (uint64_t)(m - 1U) / 2U;
    uint32_t tb = ceil_log2_u64(total), B = tb > 19U ? tb - 19U : 1U;
    uint32_t pl = ceil_log2_u64(npairs + 1U), bmax = pl > 6U ? pl - 6U : 1U;
    if (B > bmax) B = bmax;
    if (B > 20U) B = 20U;
    if (pass_bits_opt) B = pass_bits_opt;
    if (B < 1U || B > 24U) die("pass bits out of range");
    uint64_t mean = total >> B;
    uint32_t fb = ceil_log2_u64(mean + 1U) + 5U;
    if (fb < 12U) fb = 12U;
    if (fb > 26U) fb = 26U;
    if (filter_bits_opt) fb = filter_bits_opt;
    if (fb < 7U || fb > 26U) die("filter bits out of range");
    S->fwmask = (1U << (fb - 6U)) - 1U;
    uint32_t pl2 = ceil_log2_u64(mean + 1U), pb = pl2 > 11U ? pl2 - 11U : 1U; /* about 2^11 records per bucket */
    if (pb > 11U) pb = 11U;
    S->pb_bits = pb;
    pairs_free(S);
    pairs_build(S, B);

    uint8_t *pass_done = xcalloc(S->NB, 1);
    atomic_uint next, done;
    atomic_init(&next, 0U);
    atomic_init(&done, 0U);
    thr_t *thr = xcalloc((size_t)nt, sizeof(thr_t));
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
        s2_merge(&C->s2, &thr[i].C.s2);
    }
    for (uint32_t p = 0; p < S->NB; p++)
        if (pass_done[p] != 1U) die("pass %u was processed %u times", p, (unsigned)pass_done[p]);
    if (passes != S->NB) die("pass accounting failed (%u of %u)", passes, S->NB);
    St->table_expected = total;
    for (uint32_t ai = 0; ai < S->n_anchor; ai++) {
        uint64_t rest = (uint64_t)(m - 1U - S->anchor_pos[ai]);
        for (int q = 0; q < 4; q++)
            if (q >= S->qlo && q <= S->qhi) St->queries_expected[q] += binom_u64(rest, (uint32_t)q);
    }
    if (St->table_items != St->table_expected) die("table enumeration incomplete (%" PRIu64 " of %" PRIu64 ")", St->table_items, St->table_expected);
    for (int q = 0; q < 4; q++)
        if (St->queries[q] != St->queries_expected[q])
            die("query enumeration incomplete for |Q|=%d (%" PRIu64 " of %" PRIu64 ")", q, St->queries[q], St->queries_expected[q]);
    St->ran = 1;
    St->t = t;
    St->pass_bits = B;
    St->filter_bits = fb;
    St->sec = now_sec() - t0;
    free(thr);
    free(pass_done);
}

/* ------------------------------------------------------------------------------------ witness */

typedef struct {
    int verified;
    uint32_t weight, label_weight, cols[64];
} witness_t;

static void verify_witness(const design_t *D, const factory_t *F, witness_t *Wt) {
    memset(Wt, 0, sizeof(*Wt));
    if (D->n_F == 0U) return;
    uint32_t N = F->N, cnt = 0;
    for (uint32_t i = 0; i < D->n_F; i++) {
        uint32_t x = D->F[i];
        int idx = -1, inQ = 0;
        for (uint32_t p = 0; p < D->n_P; p++)
            if (D->P[p] == x) {
                idx = (int)p;
                break;
            }
        for (uint32_t q = 0; q < D->n_Q; q++)
            if (D->Q[q] == x) inQ = 1;
        if (D->family == FAM_UUV) {
            if (inQ) continue;   /* both copies punctured */
            if (idx < 0) return; /* the flat must lie inside P */
            int32_t c = F->coord2col[(uint32_t)(1U - D->h[idx]) * N + x];
            if (c < 0) return;
            Wt->cols[cnt++] = (uint32_t)c;
        } else if (idx < 0) {
            int32_t c = F->coord2col[x];
            if (c < 0) return;
            Wt->cols[cnt++] = (uint32_t)c;
        }
    }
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
    const char *design_path = NULL, *json_out = NULL, *mode = "direct";
    int max_weight = 4, nt = 3, check_moments = 0, count_all = 0, progress = 0, tamper_w4 = 0, tamper_w7 = 0, tamper_w8 = 0;
    const char *tamper_slack = "none";
    uint32_t pass_bits_opt = 0, filter_bits_opt = 0;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--design") == 0 && i + 1 < argc) design_path = argv[++i];
        else if (strcmp(argv[i], "--json-out") == 0 && i + 1 < argc) json_out = argv[++i];
        else if (strcmp(argv[i], "--mode") == 0 && i + 1 < argc) mode = argv[++i];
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
        else if (strcmp(argv[i], "--tamper-slack") == 0 && i + 1 < argc) tamper_slack = argv[++i];
        else die("unknown argument %s", argv[i]);
    }
    int base_mode = strcmp(mode, "two-stage") == 0;
    if (!design_path || (!base_mode && strcmp(mode, "direct") != 0)) die("usage: --design FILE [--mode direct|two-stage] [--max-weight W] [--threads T]");
    if (nt < 1 || nt > MAX_THREADS) die("threads must be in [1, %d]", MAX_THREADS);
    if (max_weight < 1 || max_weight > (base_mode ? 7 : 8)) die("max-weight must be in [1, %d] in %s mode", base_mode ? 7 : 8, mode);
    if (tamper_w4 + tamper_w7 + tamper_w8 > 1) die("at most one tamper option");
    if (base_mode && tamper_w8) die("--tamper-w8 is a direct-mode option");
    /* Slack columns of an injected fault: n_tp kept copies of P (the first ones of points_P) and n_tk base points on both copies. */
    int n_tp = 0, n_tk = 0;
    if (strcmp(tamper_slack, "P") == 0) n_tp = 1;
    else if (strcmp(tamper_slack, "PP") == 0) n_tp = 2;
    else if (strcmp(tamper_slack, "K") == 0) n_tk = 1;
    else if (strcmp(tamper_slack, "PPP") == 0) n_tp = 3;
    else if (strcmp(tamper_slack, "PK") == 0) n_tp = n_tk = 1;
    else if (strcmp(tamper_slack, "none") != 0) die("--tamper-slack must be one of none, P, PP, K, PPP, PK");
    if ((n_tp || n_tk) && !(base_mode && (tamper_w4 || tamper_w7))) die("--tamper-slack needs two-stage mode and --tamper-w4 or --tamper-w7");

    double t_all = now_sec();
    design_t D;
    load_design(design_path, &D);
    if (base_mode && (D.family != FAM_UUV || D.s != 0)) die("two-stage mode needs the uuv_rm2 family with s = 0");

    double tb = now_sec();
    factory_t F;
    build_factory(&D, &F);
    base_t Bc;
    memset(&Bc, 0, sizeof(Bc));
    if (base_mode) build_base(&D, &Bc);
    double build_sec = now_sec() - tb;

    /* Automorphisms on the factory matrices, and on the base check matrix in base mode. */
    double ta = now_sec();
    aut_t AF, AB;
    memset(&AB, 0, sizeof(AB));
    uint32_t Ntot = F.k + F.r_chk;
    uint64_t *Gall = xmalloc((size_t)Ntot * F.nw * sizeof(uint64_t));
    memcpy(Gall, F.G1, (size_t)F.k * F.nw * sizeof(uint64_t));
    memcpy(Gall + (size_t)F.k * F.nw, F.G0, (size_t)F.r_chk * F.nw * sizeof(uint64_t));
    {
        const uint64_t *mats[2] = {F.G0, Gall};
        uint32_t mrows[2] = {F.r_chk, Ntot};
        aut_verify(&D, F.N, F.kept, F.n, F.coord2col, mats, mrows, 2, F.nw, &AF);
    }
    if (base_mode) {
        const uint64_t *mats[1] = {Bc.H};
        uint32_t mrows[1] = {Bc.delta};
        aut_verify(&D, F.N, Bc.pts, Bc.nb, Bc.pt2col, mats, mrows, 1, Bc.nw, &AB);
    }
    double aut_sec = now_sec() - ta;

    moments_t Mo;
    memset(&Mo, 0, sizeof(Mo));
    if (check_moments) verify_moments(&F, nt, &Mo);

    /* Hypotheses of the two-stage reduction that are not searches. */
    bperp_t Bp;
    memset(&Bp, 0, sizeof(Bp));
    uint32_t fold_rows = 0;
    if (base_mode) {
        verify_bperp(&D, &Bp);
        rsp_t R0;
        rsp_build(&R0, F.G0, F.r_chk, F.nw);
        if (R0.rank != F.r_chk) die("G0 is rank deficient");
        uint64_t *v = xmalloc(F.nw * sizeof(uint64_t));
        for (uint32_t t = 0; t < Bc.delta; t++) {
            memset(v, 0, F.nw * sizeof(uint64_t));
            for (uint32_t j = 0; j < Bc.nb; j++) {
                if (!bget(Bc.H + (size_t)t * Bc.nw, j)) continue;
                int32_t c0 = F.coord2col[Bc.pts[j]], c1 = F.coord2col[F.N + Bc.pts[j]];
                if (c0 < 0 || c1 < 0) die("a base point has a punctured copy");
                bset(v, (size_t)c0);
                bset(v, (size_t)c1);
            }
            if (!rsp_member(&R0, v)) die("a folded base check (h | h) is not in the row space of G0");
            fold_rows++;
        }
        free(v);
        rsp_free(&R0);
    }
    free(Gall);

    /* Search columns. */
    sctx_t S;
    memset(&S, 0, sizeof(S));
    const aut_t *AS = base_mode ? &AB : &AF;
    uint32_t m = base_mode ? Bc.nb : F.n, sbits = base_mode ? Bc.delta : F.r_chk;
    if (sbits > 128U) die("%u check bits exceed the 128-bit syndrome of %s mode", sbits, mode);
    if (m > 65535U) die("too many search columns");
    const uint64_t *rows = base_mode ? Bc.H : F.G0;
    size_t rnw = base_mode ? Bc.nw : F.nw;
    syn_t *raw = xcalloc(m, sizeof(syn_t)), *mixed = xmalloc((size_t)m * sizeof(syn_t));
    for (uint32_t c = 0; c < sbits; c++)
        for (uint32_t j = 0; j < m; j++)
            if (bget(rows + (size_t)c * rnw, j)) {
                if (c < 64U) raw[j].lo |= 1ULL << c;
                else raw[j].hi |= 1ULL << (c - 64U);
            }
    mix_syndromes(raw, m, sbits, 0x6d736470386d6974ULL, mixed);
    free(raw);
    uint64_t *labels = NULL;
    size_t nw_lbl = ((size_t)F.k + 63U) / 64U;
    if (!base_mode) {
        labels = xcalloc((size_t)m * nw_lbl, sizeof(uint64_t));
        for (uint32_t i = 0; i < F.k; i++)
            for (uint32_t j = 0; j < m; j++)
                if (bget(F.G1 + (size_t)i * F.nw, j)) bset(labels + (size_t)j * nw_lbl, i);
    }
    int tw = tamper_w4 ? 4 : (tamper_w7 ? 7 : (tamper_w8 ? 8 : 0));
    if (tw > max_weight) die("the tamper weight exceeds --max-weight");
    /* A tamper run injects a zero-syndrome set on the first columns of the canonical order.  In direct mode
     * and in stage 1 the syndrome of the column at position bw - 1 becomes the sum of the syndromes at
     * positions 0 to bw - 2, where bw = tw in direct mode.
     * In two-stage mode the injection is end to end: the injected fault has weight tw and consists of a
     * base word of weight bw = tw - (slack weight) on positions 0 to bw - 1 together with the slack columns
     * selected by --tamper-slack (the kept copies of the first points of points_P, and both copies of the
     * base point at position bw).  The syndromes of both factory columns over the base point at position
     * bw - 1 are replaced by the sums of the corresponding syndromes over positions 0 to bw - 2, plus the
     * syndromes of the slack columns.  The word then has two lifts with zero syndrome (every point on copy
     * 0, every point on copy 1), both using exactly the selected slack columns. */
    int bw = tw - n_tp - 2 * n_tk;
    if (tw && bw < 1) die("the tamper weight is too small for the selected slack");
    stage2_t Z;
    memset(&Z, 0, sizeof(Z));
    double ts2 = now_sec();
    if (base_mode) {
        stage2_build(&D, &F, &Bc, max_weight, &Z);
        stage2_check_slack(&D, &Bc, &Z);
        if (tw) {
            if (m < (uint32_t)bw + 1U || Z.nP < 3U) die("too few columns to tamper");
            uint32_t last = AS->pos2col[bw - 1];
            fsyn_t x0, x1, sl;
            memset(&x0, 0, sizeof(x0));
            memset(&x1, 0, sizeof(x1));
            memset(&sl, 0, sizeof(sl));
            for (int a = 0; a + 1 < bw; a++) {
                fs_add(&x0, &Z.sig0[AS->pos2col[a]]);
                fs_add(&x1, &Z.sig1[AS->pos2col[a]]);
            }
            for (int i = 0; i < n_tp; i++) fs_add(&sl, &Z.sigP[i]);
            if (n_tk) fs_add(&sl, &Z.kap[AS->pos2col[bw]]);
            fs_add(&x0, &sl);
            fs_add(&x1, &sl);
            Z.sig0[last] = x0;
            Z.sig1[last] = x1;
            Z.kap[last] = x0;
            fs_add(&Z.kap[last], &x1);
            Z.tampered = 1;
        }
        stage2_tables(&Z);
    }
    double s2_sec = now_sec() - ts2;
    if (tw) {
        if (m < (uint32_t)bw) die("too few columns to tamper");
        uint32_t last = AS->pos2col[bw - 1];
        syn_t x = {0, 0};
        for (int a = 0; a + 1 < bw; a++) {
            x.lo ^= mixed[AS->pos2col[a]].lo;
            x.hi ^= mixed[AS->pos2col[a]].hi;
        }
        mixed[last] = x;
        if (labels) {
            int nz = 0;
            for (size_t w = 0; w < nw_lbl; w++) {
                uint64_t y = 0;
                for (int a = 0; a < tw; a++) y ^= labels[(size_t)AS->pos2col[a] * nw_lbl + w];
                if (y) nz = 1;
            }
            if (!nz) labels[(size_t)last * nw_lbl] ^= 1ULL;
        }
    }
    S.m = m;
    S.sbits = sbits;
    S.labels = labels;
    S.nw_lbl = nw_lbl;
    S.pos2col = AS->pos2col;
    S.n_anchor = AS->n_orbits;
    S.anchor_pos = AS->orb_start;
    S.tampered = tw != 0;
    S.raw_rows = rows;
    S.raw_n_rows = sbits;
    S.raw_nw = rnw;
    S.stage2 = base_mode ? &Z : NULL;
    S.slo = xmalloc((size_t)m * sizeof(uint64_t));
    S.shi = xmalloc((size_t)m * sizeof(uint64_t));
    uint8_t *is_anchor = xcalloc(m, 1);
    for (uint32_t a = 0; a < AS->n_orbits; a++) is_anchor[AS->orb_start[a]] = 1;
    S.is_anchor = is_anchor;
    S.self_q = -1;
    for (uint32_t p = 0; p < m; p++) {
        S.slo[p] = mixed[AS->pos2col[p]].lo;
        S.shi[p] = mixed[AS->pos2col[p]].hi;
    }
    free(mixed);

    counts_t C;
    memset(&C, 0, sizeof(C));
    double tl = now_sec();
    {
        uint64_t npairs = (uint64_t)m * (uint64_t)(m - 1U) / 2U;
        uint32_t pl = ceil_log2_u64(npairs + 1U), blow = pl > 8U ? pl - 8U : 1U;
        if (blow > 20U) blow = 20U;
        pairs_build(&S, blow);
        low_weights(&S, max_weight < 4 ? max_weight : 4, &C);
    }
    double low_sec = now_sec() - tl;
    int searched = max_weight < 4 ? max_weight : 4;
    anch_stats_t St;
    memset(&St, 0, sizeof(St));
    /* In direct mode the anchored search is skipped once a lower weight is harmful, unless --count-all asks for
     * every count.  In two-stage mode it always runs: light base words do not decide anything by themselves. */
    if (max_weight >= 5 && (count_all || base_mode || (C.harm[1] == 0 && C.harm[2] == 0 && C.harm[3] == 0 && C.harm[4] == 0))) {
        anchored_search(&S, max_weight, nt, pass_bits_opt, filter_bits_opt, progress, &C, &St);
        searched = max_weight;
    }
    pairs_free(&S);

    witness_t Wt;
    memset(&Wt, 0, sizeof(Wt));
    if (!tw) verify_witness(&D, &F, &Wt);

    int clean_below[MAXW + 3];
    clean_below[1] = 1;
    for (int w = 1; w <= MAXW + 1; w++) clean_below[w + 1] = clean_below[w] && w <= searched && w <= MAXW && C.harm[w] == 0;
    int slack_ok = base_mode && Z.rank_beta == Z.dim_B && Z.rank_slack == Z.dim_B && Z.rank_joint == Z.dim_B;
    int hyp_ok = base_mode ? (Bc.rank_AP == D.n_P && D.n_Q == 0U && Bp.distance == 8U && fold_rows == Bc.delta && slack_ok) : 1;
    /* Two-stage mode: d >= j needs every lift of weight below j to fail, which stage 2 has examined up to max_weight. */
    const s2tally_t *Y = &C.s2;
    int s2_clean[MAXW + 3];
    s2_clean[1] = 1;
    for (int w = 1; w <= MAXW + 1; w++) s2_clean[w + 1] = s2_clean[w] && w <= searched && w <= MAXW && Y->acc[w] == 0;
    if (base_mode) {
        if (searched != max_weight) die("internal error: stage 1 did not reach the requested weight");
        uint64_t nP = D.n_P, n2 = nP * (nP - 1U) / 2U;
        for (int w = 1; w <= max_weight; w++) {
            int slack = max_weight - w;
            uint64_t free_k = (uint64_t)Bc.nb - (uint64_t)w, per = 1;
            if (slack >= 1) per += nP;
            if (slack >= 2) per += n2 + free_k;
            if (slack >= 3) per += binom_u64(nP, 3) + nP * free_k;
            if (Y->words[w] && slack > S2_MAX_SLACK) die("internal error: a base word beyond the slack limit was lifted");
            if (Y->lifts[w] != (Y->words[w] * per) << w) die("stage-2 lift accounting failed at base weight %d", w);
            if (w >= 5 && Y->words[w] != C.acc[w]) die("stage 2 did not lift every canonical base word of weight %d", w);
            if (w <= 4 && Y->words[w] > C.acc[w]) die("stage 2 lifted more base words of weight %d than stage 1 found", w);
            if (w <= 4 && C.acc[w] && !Y->words[w]) die("stage 2 lifted no canonical base word of weight %d", w);
        }
    }

    double total_sec = now_sec() - t_all;
    FILE *out = json_out ? fopen(json_out, "wb") : stdout;
    if (!out) die("cannot open %s for writing", json_out);
    fprintf(out, "{\n  \"schema\": \"msd_phase9_engine_result_v1\",\n  \"engine\": \"%s\",\n  \"algorithm\": \"%s\",\n", ENGINE_NAME, ENGINE_ALGO);
    fprintf(out, "  \"family\": \"%s\",\n  \"mode\": \"%s\",\n", D.family == FAM_UUV ? "uuv_rm2" : "punctured_rm", mode);
    fprintf(out, "  \"L\": %d,\n  \"r\": %d,\n  \"s\": %d,\n  \"n\": %u,\n  \"k\": %u,\n  \"r_chk\": %u,\n  \"n_parent\": %u,\n", D.L, D.r, D.s, F.n, F.k, F.r_chk, F.ncoord);
    fprintf(out, "  \"dim_A\": %u,\n  \"dim_B\": %u,\n", F.dim_A, F.dim_B);
    fprintf(out, "  \"G1_identity_and_G0_zero_on_punctures\": true,\n");
    fprintf(out, "  \"aut_declared\": %s,\n  \"aut_group_verified\": %s,\n  \"aut_field_bits\": %d,\n", D.aut_declared ? "true" : "false",
            AF.verified ? "true" : "false", D.aut_declared ? D.aut_field_bits : 0);
    fprintf(out, "  \"aut_group_order\": %u,\n  \"max_kept_orbit_size\": %u,\n  \"aut_kept_orbits\": %u,\n", AF.order, AF.max_orbit, AF.n_orbits);
    if (base_mode) {
        fprintf(out, "  \"base\": {\n");
        fprintf(out, "    \"n_base\": %u,\n    \"delta\": %u,\n    \"n_P\": %u,\n    \"rank_A_on_P\": %u,\n", Bc.nb, Bc.delta, D.n_P, Bc.rank_AP);
        fprintf(out, "    \"hyp_rank_A_on_P_full\": %s,\n    \"double_punctures\": %u,\n    \"hyp_no_double_punctures\": %s,\n",
                Bc.rank_AP == D.n_P ? "true" : "false", D.n_Q, D.n_Q == 0U ? "true" : "false");
        fprintf(out, "    \"fold_rows_checked\": %u,\n    \"fold_rows_in_G0_rowspace\": %s,\n", fold_rows, fold_rows == Bc.delta ? "true" : "false");
        fprintf(out, "    \"bperp_dim_B\": %u,\n    \"bperp_points\": %u,\n    \"bperp_generators_verified\": %u,\n", Bp.dim_B, Bp.points, Bp.gens_verified);
        fprintf(out, "    \"bperp_orbit_chain\": [%u, %u, %u, %u],\n", Bp.chain[0], Bp.chain[1], Bp.chain[2], Bp.chain[3]);
        fprintf(out, "    \"bperp_lookups\": %" PRIu64 ",\n    \"bperp_zero_sum_sets_weight_le_7\": %" PRIu64 ",\n", Bp.lookups, Bp.zero_sum_found);
        fprintf(out, "    \"bperp_weight8_flat_verified\": %s,\n    \"bperp_distance\": %u,\n", Bp.flat8_verified ? "true" : "false", Bp.distance);
        fprintf(out, "    \"aut_group_verified\": %s,\n    \"aut_group_order\": %u,\n    \"max_orbit_size\": %u,\n    \"orbits\": %u,\n",
                AB.verified ? "true" : "false", AB.order, AB.max_orbit, AB.n_orbits);
        fprintf(out, "    \"slack_rank_RM2_points\": %u,\n    \"slack_rank_columns\": %u,\n    \"slack_rank_joint\": %u,\n", Z.rank_beta, Z.rank_slack, Z.rank_joint);
        fprintf(out, "    \"slack_columns_equivalent_to_RM2_points\": %s,\n", slack_ok ? "true" : "false");
        fprintf(out, "    \"hypotheses_verified\": %s\n  },\n", hyp_ok ? "true" : "false");
    } else {
        fprintf(out, "  \"base\": null,\n");
    }
    fprintf(out, "  \"search\": {\n    \"code\": \"%s\",\n    \"columns\": %u,\n    \"syndrome_bits\": %u,\n", base_mode ? "base_code_D" : "factory", m, sbits);
    fprintf(out, "    \"orbit_reduced\": %s,\n    \"anchors\": %u,\n    \"max_weight_requested\": %d,\n    \"weights_searched_max\": %d,\n",
            AS->verified ? "true" : "false", AS->n_orbits, max_weight, searched);
    fprintf(out, "    \"counts_w1_to_w4\": \"all zero-syndrome sets\",\n    \"counts_w5_up\": \"canonical zero-syndrome sets\",\n");
    fprintf(out, "    \"anchored_ran\": %s,\n    \"table_set_size\": %d,\n    \"pass_bits\": %u,\n    \"filter_bits\": %u,\n", St.ran ? "true" : "false", St.t,
            St.pass_bits, St.filter_bits);
    fprintf(out, "    \"table_items\": %" PRIu64 ",\n    \"table_items_expected\": %" PRIu64 ",\n", St.table_items, St.table_expected);
    fprintf(out, "    \"queries\": [%" PRIu64 ", %" PRIu64 ", %" PRIu64 ", %" PRIu64 "],\n", St.queries[0], St.queries[1], St.queries[2], St.queries[3]);
    fprintf(out, "    \"queries_expected\": [%" PRIu64 ", %" PRIu64 ", %" PRIu64 ", %" PRIu64 "]\n  },\n", St.queries_expected[0], St.queries_expected[1],
            St.queries_expected[2], St.queries_expected[3]);
    fprintf(out, "  \"tamper_w4\": %s,\n  \"tamper_w7\": %s,\n  \"tamper_w8\": %s,\n", tamper_w4 ? "true" : "false", tamper_w7 ? "true" : "false",
            tamper_w8 ? "true" : "false");
    fprintf(out, "  \"tamper_slack\": \"%s\",\n  \"tamper_base_weight\": %d,\n", tamper_slack, tw ? bw : 0);
    if (base_mode) {
        /* Stage 1: words of the base code (all words for weights 1..4, canonical words from weight 5 on). */
        fprintf(out, "  \"base_words\": [");
        for (int w = 1; w <= 7; w++) fprintf(out, "%s%" PRIu64, w > 1 ? ", " : "", w <= searched ? C.acc[w] : 0);
        fprintf(out, "],\n  \"stage2\": {\n    \"max_total_weight\": %d,\n    \"max_slack_weight\": %d,\n    \"syndrome_bits\": %u,\n", max_weight,
                S2_MAX_SLACK, Z.bits);
        fprintf(out, "    \"kept_copies_of_P\": %u,\n    \"base_points\": %u,\n    \"pair_table_entries\": %zu,\n    \"triples_of_P\": %" PRIu64 ",\n", Z.nP, Z.nK,
                Z.n2, Z.n3);
        fprintf(out, "    \"lift_accounting\": \"table entries behind each lookup\",\n");
        const char *names[4] = {"canonical_words", "lifts", "accepted", "harmful"};
        const uint64_t *arrs[4] = {Y->words, Y->lifts, Y->acc, Y->harm};
        for (int q = 0; q < 4; q++) {
            fprintf(out, "    \"%s\": [", names[q]);
            for (int w = 1; w <= 7; w++) fprintf(out, "%s%" PRIu64, w > 1 ? ", " : "", arrs[q][w]);
            fprintf(out, "],\n");
        }
        fprintf(out, "    \"accepted_by_slack\": {\"none\": %" PRIu64 ", \"one_P\": %" PRIu64 ", \"two_P\": %" PRIu64 ", \"pair_K\": %" PRIu64
                     ", \"three_P\": %" PRIu64 ", \"one_P_and_pair_K\": %" PRIu64 "},\n",
                Y->by_slack[SL_NONE], Y->by_slack[SL_P], Y->by_slack[SL_PP], Y->by_slack[SL_K], Y->by_slack[SL_PPP], Y->by_slack[SL_PK]);
        fprintf(out, "    \"least_accepted_weight\": %u,\n    \"least_accepted_cols\": ", Y->has_min ? Y->min_w : 0U);
        print_u32_list(out, Y->min_cols, Y->has_min ? Y->min_w : 0U);
        fprintf(out, ",\n    \"least_base_word_weight\": %u,\n    \"least_base_word_points\": ", Y->has_word ? Y->word_w : 0U);
        print_u32_list(out, Y->word_pts, Y->has_word ? Y->word_w : 0U);
        fprintf(out, "\n  },\n");
        for (int j = 5; j <= 9; j++) fprintf(out, "  \"d_ge_%d\": %s,\n", j, (s2_clean[j] && hyp_ok && j <= 8) ? "true" : "false");
    } else {
        for (int w = 1; w <= MAXW; w++)
            fprintf(out, "  \"w%d_accepted\": %" PRIu64 ",\n  \"w%d_harmful\": %" PRIu64 ",\n", w, w <= searched ? C.acc[w] : 0, w, w <= searched ? C.harm[w] : 0);
        for (int j = 5; j <= 9; j++) fprintf(out, "  \"d_ge_%d\": %s,\n", j, (clean_below[j] && hyp_ok) ? "true" : "false");
    }
    if (!base_mode) {
        int fw = 0;
        for (int w = 1; w <= searched && !fw; w++)
            if (C.has_wit[w]) fw = w;
        fprintf(out, "  \"first_harmful_weight\": %d,\n  \"first_harmful_cols\": ", fw);
        print_u32_list(out, fw ? C.wit[fw] : NULL, (uint32_t)fw);
        fprintf(out, ",\n");
    }
    fprintf(out, "  \"explicit_witness_verified\": %s,\n  \"explicit_witness_weight\": %u,\n  \"explicit_witness_label_weight\": %u,\n",
            Wt.verified ? "true" : "false", Wt.verified ? Wt.weight : 0U, Wt.verified ? Wt.label_weight : 0U);
    fprintf(out, "  \"explicit_witness_cols\": ");
    print_u32_list(out, Wt.cols, Wt.verified ? Wt.weight : 0U);
    fprintf(out, ",\n");
    if (check_moments) {
        fprintf(out, "  \"moments\": {\n    \"passed\": %s,\n    \"rows\": %u,\n", Mo.passed ? "true" : "false", Ntot);
        fprintf(out, "    \"singles_checked\": %" PRIu64 ",\n    \"singles_bad\": %" PRIu64 ",\n", Mo.singles_checked, Mo.singles_bad);
        fprintf(out, "    \"pairs_checked\": %" PRIu64 ",\n    \"pairs_bad\": %" PRIu64 ",\n", Mo.pairs_checked, Mo.pairs_bad);
        fprintf(out, "    \"triples_checked\": %" PRIu64 ",\n    \"triples_bad\": %" PRIu64 ",\n", Mo.triples_checked, Mo.triples_bad);
        fprintf(out, "    \"triples_exhaustive\": true,\n    \"elapsed_sec\": %.3f\n  },\n", Mo.sec);
    } else {
        fprintf(out, "  \"moments\": null,\n");
    }
    fprintf(out, "  \"timings_sec\": {\n    \"build\": %.3f,\n    \"automorphisms\": %.3f,\n    \"bperp\": %.3f,\n    \"weights_1_to_4\": %.3f,\n", build_sec, aut_sec,
            Bp.sec, low_sec);
    fprintf(out, "    \"stage2_tables\": %.3f,\n    \"anchored\": %.3f,\n    \"total\": %.3f\n  }\n}\n", s2_sec, St.sec, total_sec);
    if (json_out && fclose(out) != 0) die("cannot close %s", json_out);
    stage2_free(&Z);
    return (check_moments && !Mo.passed) ? 1 : 0;
}
