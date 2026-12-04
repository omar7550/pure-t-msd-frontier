/*
 * msd_phase9_verify_hash.c -- Engine 2 (reverse-order RREF and point-evaluation builders + blocked
 * Bloom filters and a reversed-candidate open-addressing hash table; second stage by literal
 * enumeration of every lift).
 *
 * Exact C11 verifier for Phase 9 pure-T magic-state factories, written independently of Engine 1
 * (msd_phase9_verify_mitm.c).  It accepts the same design files, the same two parent families
 * (uuv_rm2: W = {(a, a + b) : a in RM(r, L), b in RM(2, L)}; punctured_rm: RM(r, L)) and the same two
 * modes (direct, two-stage), and reports the same quantities.
 *
 * Two-stage mode (uuv_rm2, s = 0).  Stage 1 lists every word of the base code D = RM(r, L)^perp
 * restricted to the points outside P, of weight 1..W.  Stage 2 takes every canonical base word u and
 * tests every kept-column vector e of weight at most W whose fold on the points outside P is u: one
 * copy of each point of u, plus s_P kept copies of points of P and s_K further base points on both
 * copies, with s_P + 2 s_K <= W - wt(u).  Slack weights s_P + 2 s_K up to 3 are enumerated; a base word
 * of weight below W - 3 stops the engine with an error and no result.  The tamper options
 * (--tamper-w4, --tamper-w7, --tamper-slack) inject a known fault as a negative control (see main).
 *
 * Differences from Engine 1:
 *   1. Factory builder: monomial values are computed from the definition (x & mask) == mask, rows are
 *      listed in the reverse order, the punctured coordinates are eliminated from the last to the
 *      first and pivot rows are taken from the bottom.  This gives other representatives of G_1 and
 *      another basis of G_0.
 *   2. Base code D: no row elimination.  The evaluation vector of each point of P is inserted into an
 *      echelon basis indexed by its lowest monomial; the syndrome of a base point is the residue of
 *      its evaluation vector on the free monomials.
 *   3. Row-space membership uses a fully reduced basis with highest-bit pivots and compares a vector
 *      with its reconstruction; orbits are computed by union-find; the generated group is closed with
 *      a plain element list.
 *   4. Kept-column moments: for a pair (i, j) the column-major sum gives the triples (l, i, j) with
 *      l < i.
 *   5. d(RM(2, L)^perp): same affine reduction, but the remaining sets are looked up in an
 *      open-addressing hash set of the columns.
 *   6. Weights 1..4: open-addressing hash tables of single and pair syndromes (no sorting).
 *   7. Weights 5..W: the columns are taken in the mirror image of the canonical order, passes are
 *      formed on the top B syndrome bits of a different random recombination of the checks, and no
 *      table is stored.  Per pass: (a) every t-set sets two bits of one word of a blocked Bloom
 *      filter, and a second bitmap records the bits hit twice; (b) every query {anchor} + Q with
 *      |Q| < t - 1 that passes the filter is kept as a candidate with its full 128-bit syndrome in an
 *      open-addressing hash table; (c) every t-set is enumerated again, looked up among the
 *      candidates, and kept as a possible duplicate when all its bits were hit twice; (d) possible
 *      duplicates are grouped by full syndrome, which gives the sets of weight 2t (there {anchor} + Q
 *      is a t-set itself).  A zero-syndrome set is counted for the one split in which every position
 *      of T precedes every position of Q, which precede the anchor.
 *   8. Second stage: no tables and no lookups.  The factory syndromes are read column by column from
 *      this engine's own G_0 and kept as three word arrays.  For each canonical base word and each of
 *      its 2^wt(u) copy choices (in counting order, the syndrome summed afresh each time) the engine
 *      runs through every slack placement in nested loops (nothing; each kept copy of P; each pair of
 *      them; each further base point on both copies; each triple of kept copies of P; each kept copy
 *      of P with each further base point) and compares the last slack column with the syndrome still
 *      missing.  The number of lifts reported is the number of comparisons made.
 *   9. The equivalence of the slack columns with the evaluation vectors of RM(2, L) is checked with
 *      the fully reduced basis of point 3 (three ranks).
 *
 * The counts reported (all zero-syndrome sets for weights 1..4, canonical zero-syndrome sets from
 * weight 5 on; lifts of canonical base words) are defined independently of either engine, so the two
 * engines must agree exactly.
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

#define ENGINE_NAME "msd_phase9_verify_hash"
#define ENGINE_ALGO "reverse_rref_and_point_reduction_plus_blocked_bloom_and_reversed_candidate_hash_plus_literal_lift_enumeration"
#define THREADS_MAX 8
#define NOIDX 0xFFFFFFFFU
#define WMAX 8

enum { FAMILY_UUV = 0, FAMILY_PRM = 1 };

typedef struct {
    uint64_t lo, hi;
} s128;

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
    if (!p) fatal("out of memory (%zu x %zu bytes)", n, sz);
    return p;
}

static double wall(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static inline int tbit(const uint64_t *v, size_t i) { return (int)((v[i / 64U] >> (i % 64U)) & 1ULL); }
static inline void sbit(uint64_t *v, size_t i) { v[i / 64U] |= 1ULL << (i % 64U); }
static inline uint64_t mix64(uint64_t x) {
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ULL;
    return x ^ (x >> 33);
}
static inline uint64_t hash128(uint64_t lo, uint64_t hi) { return mix64(lo + 0x9e3779b97f4a7c15ULL * mix64(hi + 1U)); }

static uint64_t choose_u64(uint64_t n, unsigned k) {
    if ((uint64_t)k > n) return 0;
    unsigned __int128 acc = 1;
    for (unsigned i = 0; i < k; i++) {
        acc = acc * (unsigned __int128)(n - i) / (unsigned __int128)(i + 1U);
        if (acc > (unsigned __int128)UINT64_MAX) fatal("binomial coefficient overflow");
    }
    return (uint64_t)acc;
}

static unsigned bits_for(uint64_t x) { /* least b with 2^b >= x */
    unsigned b = 0;
    while (b < 63U && (1ULL << b) < x) b++;
    return b;
}

static uint32_t field_mul(uint32_t a, uint32_t b, unsigned bits, uint32_t poly) {
    uint32_t acc = 0;
    for (unsigned i = 0; i < bits; i++) {
        if ((b >> i) & 1U) acc ^= a;
        a <<= 1;
        if ((a >> bits) & 1U) a ^= poly;
    }
    return acc;
}

/* Starts nt workers and joins them; any failed create or join is an error. */
static int spawn_join(void *(*entry)(void *), void *jobs, size_t stride, int nt, const char *what) {
    pthread_t tid[THREADS_MAX];
    int started = 0, bad = 0;
    if (nt < 1 || nt > THREADS_MAX) return 1;
    while (started < nt) {
        int rc = pthread_create(&tid[started], NULL, entry, (char *)jobs + (size_t)started * stride);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_create failed for %s[%d] (rc=%d: %s)\n", what, started, rc, strerror(rc));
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
    return (bad || started != nt) ? 1 : 0;
}

/* ------------------------------------------------------------------------------------ design file */

typedef struct {
    int family, L, r, s;
    uint32_t np, nq, nf;
    uint32_t *P, *Q, *F;
    uint8_t *copy;
    int has_aut, field_bits, frobenius;
    uint32_t poly, gmul;
} spec_t;

static char *slurp(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) fatal("cannot open %s: %s", path, strerror(errno));
    size_t cap = 1U << 16, len = 0;
    char *buf = zalloc(cap + 1U, 1);
    for (;;) {
        size_t got = fread(buf + len, 1, cap - len, fp);
        len += got;
        if (got == 0) break;
        if (len == cap) {
            if (cap > (1U << 26)) fatal("%s is too large", path);
            cap *= 2U;
            buf = realloc(buf, cap + 1U);
            if (!buf) fatal("out of memory");
        }
    }
    if (ferror(fp) || len == 0) fatal("cannot read %s", path);
    fclose(fp);
    buf[len] = '\0';
    return buf;
}

/* Returns the first character of the value of "key", or NULL. */
static const char *value_of(const char *txt, const char *key) {
    size_t kl = strlen(key);
    for (const char *p = txt; (p = strchr(p, '"')) != NULL; p++) {
        if (strncmp(p + 1, key, kl) != 0 || p[1 + kl] != '"') continue;
        const char *q = p + kl + 2;
        while (isspace((unsigned char)*q)) q++;
        if (*q != ':') continue;
        q++;
        while (isspace((unsigned char)*q)) q++;
        return q;
    }
    return NULL;
}

static int read_uint(const char *txt, const char *key, uint32_t *out) {
    const char *p = value_of(txt, key);
    if (!p || !isdigit((unsigned char)*p)) return 0;
    uint64_t v = 0;
    while (isdigit((unsigned char)*p)) {
        v = v * 10U + (uint64_t)(*p - '0');
        if (v > 1000000000ULL) return 0;
        p++;
    }
    *out = (uint32_t)v;
    return 1;
}

static int read_list(const char *txt, const char *key, uint32_t **out, uint32_t *count) {
    const char *p = value_of(txt, key);
    if (!p || *p != '[') return 0;
    p++;
    uint32_t n = 0, cap = 32;
    uint32_t *a = zalloc(cap, sizeof(uint32_t));
    for (;;) {
        while (isspace((unsigned char)*p)) p++;
        if (*p == ']') break;
        if (!isdigit((unsigned char)*p)) {
            free(a);
            return 0;
        }
        uint64_t v = 0;
        while (isdigit((unsigned char)*p)) {
            v = v * 10U + (uint64_t)(*p - '0');
            if (v > 0x7FFFFFFFULL) {
                free(a);
                return 0;
            }
            p++;
        }
        if (n == cap) {
            cap *= 2U;
            a = realloc(a, (size_t)cap * sizeof(uint32_t));
            if (!a) fatal("out of memory");
        }
        a[n++] = (uint32_t)v;
        while (isspace((unsigned char)*p)) p++;
        if (*p == ',') p++;
        else if (*p != ']') {
            free(a);
            return 0;
        }
    }
    *out = a;
    *count = n;
    return 1;
}

static void read_spec(const char *path, spec_t *S) {
    memset(S, 0, sizeof(*S));
    char *txt = slurp(path);
    const char *fv = value_of(txt, "family");
    S->family = FAMILY_UUV;
    if (fv) {
        if (strncmp(fv, "\"uuv_rm2\"", 9) == 0) S->family = FAMILY_UUV;
        else if (strncmp(fv, "\"punctured_rm\"", 14) == 0) S->family = FAMILY_PRM;
        else fatal("unknown family in %s", path);
    }
    uint32_t u = 0;
    if (!read_uint(txt, "L", &u)) fatal("missing L in %s", path);
    S->L = (int)u;
    if (!read_uint(txt, "r", &u)) fatal("missing r in %s", path);
    S->r = (int)u;
    if (value_of(txt, "s")) {
        if (!read_uint(txt, "s", &u)) fatal("malformed s in %s", path);
        S->s = (int)u;
    } else if (S->family == FAMILY_UUV) {
        fatal("missing s in %s", path);
    }
    if (S->family == FAMILY_UUV) {
        if (S->L < 7 || S->L > 15 || S->r < 2 || 2 * S->r + 2 >= S->L || S->s > 64)
            fatal("invalid uuv_rm2 parameters L=%d r=%d s=%d (need 2r + 2 < L <= 15)", S->L, S->r, S->s);
    } else if (S->L < 6 || S->L > 16 || S->r < 1 || 3 * S->r >= S->L || S->s != 0) {
        fatal("invalid punctured_rm parameters L=%d r=%d s=%d (need 3r < L <= 16, s = 0)", S->L, S->r, S->s);
    }
    uint32_t N = 1U << S->L;
    if (!read_list(txt, "points_P", &S->P, &S->np) || S->np == 0) fatal("missing or malformed points_P in %s", path);
    uint8_t *mark = zalloc(N, 1);
    for (uint32_t i = 0; i < S->np; i++) {
        if (S->P[i] >= N || mark[S->P[i]]) fatal("invalid or repeated point in points_P at index %u", i);
        mark[S->P[i]] = 1;
    }
    if (S->family == FAMILY_UUV) {
        const char *cv = value_of(txt, "copies_h_bits");
        if (!cv || *cv != '"') fatal("missing or malformed copies_h_bits in %s", path);
        S->copy = zalloc(S->np, 1);
        for (uint32_t i = 0; i < S->np; i++) {
            char ch = cv[1 + i];
            if (ch != '0' && ch != '1') fatal("missing or malformed copies_h_bits in %s", path);
            S->copy[i] = (uint8_t)(ch - '0');
        }
        if (cv[1 + S->np] != '"') fatal("missing or malformed copies_h_bits in %s", path);
        if (!read_list(txt, "double_puncture_Q", &S->Q, &S->nq)) fatal("missing or malformed double_puncture_Q in %s", path);
        if ((int)S->nq != S->s) fatal("len(double_puncture_Q)=%u differs from s=%d", S->nq, S->s);
        for (uint32_t i = 0; i < S->nq; i++) {
            if (S->Q[i] >= N || mark[S->Q[i]] != 1) fatal("invalid or repeated point in double_puncture_Q at index %u", i);
            mark[S->Q[i]] = 2;
        }
    }
    free(mark);
    const char *wk = value_of(txt, "witness_flat_F") ? "witness_flat_F" : (value_of(txt, "witness_3flat_F") ? "witness_3flat_F" : NULL);
    if (wk) {
        if (!read_list(txt, wk, &S->F, &S->nf) || S->nf > 64U) fatal("malformed %s", wk);
        for (uint32_t i = 0; i < S->nf; i++) {
            if (S->F[i] >= N) fatal("witness point out of range");
            for (uint32_t j = i + 1U; j < S->nf; j++)
                if (S->F[i] == S->F[j]) fatal("repeated witness point");
        }
    }
    S->field_bits = S->L;
    if (value_of(txt, "aut_field_bits")) {
        if (!read_uint(txt, "aut_field_bits", &u) || u < 2U || (int)u > S->L) fatal("malformed aut_field_bits");
        S->field_bits = (int)u;
    }
    int hp = value_of(txt, "gf_poly") != NULL, hg = value_of(txt, "aut_mul_g") != NULL;
    if (hp != hg) fatal("gf_poly and aut_mul_g must be given together");
    if (hp) {
        if (!read_uint(txt, "gf_poly", &S->poly) || !read_uint(txt, "aut_mul_g", &S->gmul)) fatal("malformed gf_poly or aut_mul_g");
        if ((S->poly >> S->field_bits) != 1U) fatal("gf_poly does not have degree aut_field_bits");
        if (S->gmul == 0U || (S->gmul >> S->field_bits) != 0U) fatal("aut_mul_g out of range");
        S->has_aut = 1;
        if (value_of(txt, "aut_frobenius")) {
            if (!read_uint(txt, "aut_frobenius", &u) || u > 1U) fatal("malformed aut_frobenius");
            S->frobenius = (int)u;
        }
    }
    free(txt);
}

/* ------------------------------------------------------------------------------------ reduced bases */

typedef struct {
    uint32_t rank, cap;
    size_t words;
    uint64_t *vec;  /* rank x words, fully reduced */
    uint32_t *top;  /* highest set bit of each basis vector */
} rref_t;

static int high_bit(const uint64_t *v, size_t words, uint32_t *pos) {
    for (size_t w = words; w-- > 0U;)
        if (v[w]) {
            *pos = (uint32_t)(w * 64U + 63U - (size_t)__builtin_clzll(v[w]));
            return 1;
        }
    return 0;
}

static void rref_init(rref_t *R, uint32_t cap, size_t words) {
    R->rank = 0;
    R->cap = cap;
    R->words = words;
    R->vec = zalloc((size_t)cap * words, sizeof(uint64_t));
    R->top = zalloc(cap, sizeof(uint32_t));
}

/* Adds a vector; returns 1 when it enlarged the span.  v is used as scratch. */
static int rref_add(rref_t *R, uint64_t *v) {
    size_t nw = R->words;
    for (uint32_t b = 0; b < R->rank; b++)
        if (tbit(v, R->top[b])) {
            const uint64_t *row = R->vec + (size_t)b * nw;
            for (size_t w = 0; w < nw; w++) v[w] ^= row[w];
        }
    uint32_t t = 0;
    if (!high_bit(v, nw, &t)) return 0;
    if (R->rank == R->cap) fatal("reduced basis overflow");
    for (uint32_t b = 0; b < R->rank; b++) {
        uint64_t *row = R->vec + (size_t)b * nw;
        if (tbit(row, t))
            for (size_t w = 0; w < nw; w++) row[w] ^= v[w];
    }
    memcpy(R->vec + (size_t)R->rank * nw, v, nw * sizeof(uint64_t));
    R->top[R->rank++] = t;
    return 1;
}

/* Membership by reconstruction: the pivot bits of v select the only possible combination. */
static int rref_has(const rref_t *R, const uint64_t *v, uint64_t *scratch) {
    size_t nw = R->words;
    memset(scratch, 0, nw * sizeof(uint64_t));
    for (uint32_t b = 0; b < R->rank; b++)
        if (tbit(v, R->top[b])) {
            const uint64_t *row = R->vec + (size_t)b * nw;
            for (size_t w = 0; w < nw; w++) scratch[w] ^= row[w];
        }
    return memcmp(scratch, v, nw * sizeof(uint64_t)) == 0;
}

static void rref_drop(rref_t *R) {
    free(R->vec);
    free(R->top);
    memset(R, 0, sizeof(*R));
}

/* ------------------------------------------------------------------------------------ factory (reverse RREF) */

typedef struct {
    uint32_t N, coords, n, k, checks, dimA, dimB;
    uint32_t *punct, *kept;
    int32_t *col_of;
    size_t words;
    uint64_t *G1, *G0;
} fac_t;

static void make_factory(const spec_t *S, fac_t *F) {
    memset(F, 0, sizeof(*F));
    uint32_t N = 1U << S->L;
    int uuv = S->family == FAMILY_UUV;
    uint32_t coords = uuv ? 2U * N : N;
    F->N = N;
    F->coords = coords;
    uint32_t k = S->np + S->nq;
    F->k = k;
    F->punct = zalloc(k, sizeof(uint32_t));
    uint8_t *gone = zalloc(coords, 1);
    uint8_t *dbl = zalloc(N, 1);
    for (uint32_t i = 0; i < S->nq; i++) dbl[S->Q[i]] = 1;
    uint32_t extra = 0;
    for (uint32_t i = 0; i < S->np; i++) {
        uint32_t c = (uuv && S->copy[i]) ? N + S->P[i] : S->P[i];
        if (gone[c]) fatal("repeated punctured coordinate");
        gone[c] = 1;
        F->punct[i] = c;
    }
    for (uint32_t i = 0; i < S->np; i++)
        if (dbl[S->P[i]]) {
            uint32_t c = S->copy[i] ? S->P[i] : N + S->P[i];
            if (gone[c]) fatal("repeated punctured coordinate");
            gone[c] = 1;
            F->punct[S->np + extra++] = c;
        }
    if (extra != S->nq) fatal("double puncture bookkeeping failed");
    free(dbl);

    /* Rows in reverse order: the (0 | b) rows first, then the (a | a) rows by decreasing mask. */
    uint32_t dimA = 0, dimB = 0;
    for (uint32_t msk = 0; msk < N; msk++) {
        int pc = __builtin_popcount(msk);
        if (pc <= S->r) dimA++;
        if (uuv && pc <= 2) dimB++;
    }
    F->dimA = dimA;
    F->dimB = dimB;
    uint32_t rows = dimA + dimB;
    if (k >= rows) fatal("k=%u is not below the parent dimension %u", k, rows);
    size_t fw = (size_t)coords / 64U;
    uint64_t *W = zalloc((size_t)rows * fw, sizeof(uint64_t));
    uint32_t at = 0;
    if (uuv)
        for (uint32_t msk = N; msk-- > 0U;) {
            if (__builtin_popcount(msk) > 2) continue;
            uint64_t *row = W + (size_t)at++ * fw;
            for (uint32_t x = 0; x < N; x++)
                if ((x & msk) == msk) sbit(row, (size_t)N + x);
        }
    for (uint32_t msk = N; msk-- > 0U;) {
        if (__builtin_popcount(msk) > S->r) continue;
        uint64_t *row = W + (size_t)at++ * fw;
        for (uint32_t x = 0; x < N; x++)
            if ((x & msk) == msk) {
                sbit(row, x);
                if (uuv) sbit(row, (size_t)N + x);
            }
    }
    if (at != rows) fatal("parent row bookkeeping failed");

    /* Eliminate the punctured coordinates from the last to the first, pivots from the bottom. */
    uint32_t *prow = zalloc(k, sizeof(uint32_t));
    uint8_t *used = zalloc(rows, 1);
    for (uint32_t ci = k; ci-- > 0U;) {
        uint32_t c = F->punct[ci], hit = NOIDX;
        for (uint32_t rr = rows; rr-- > 0U;)
            if (!used[rr] && tbit(W + (size_t)rr * fw, c)) {
                hit = rr;
                break;
            }
        if (hit == NOIDX) fatal("parent code restricted to the punctured coordinates has rank below k = %u", k);
        used[hit] = 1;
        prow[ci] = hit;
        const uint64_t *src = W + (size_t)hit * fw;
        for (uint32_t rr = 0; rr < rows; rr++) {
            uint64_t *dst = W + (size_t)rr * fw;
            if (rr != hit && tbit(dst, c))
                for (size_t w = 0; w < fw; w++) dst[w] ^= src[w];
        }
    }
    for (uint32_t i = 0; i < k; i++)
        for (uint32_t j = 0; j < k; j++)
            if (tbit(W + (size_t)prow[i] * fw, F->punct[j]) != (i == j)) fatal("G1 is not the identity on the punctured coordinates");
    F->checks = rows - k;
    F->n = coords - k;
    F->kept = zalloc(F->n, sizeof(uint32_t));
    F->col_of = zalloc(coords, sizeof(int32_t));
    uint32_t nk = 0;
    for (uint32_t c = 0; c < coords; c++) {
        F->col_of[c] = gone[c] ? -1 : (int32_t)nk;
        if (!gone[c]) F->kept[nk++] = c;
    }
    if (nk != F->n) fatal("kept column bookkeeping failed");
    F->words = ((size_t)F->n + 63U) / 64U;
    F->G1 = zalloc((size_t)k * F->words, sizeof(uint64_t));
    F->G0 = zalloc((size_t)F->checks * F->words, sizeof(uint64_t));
    for (uint32_t i = 0; i < k; i++) {
        const uint64_t *src = W + (size_t)prow[i] * fw;
        for (uint32_t j = 0; j < F->n; j++)
            if (tbit(src, F->kept[j])) sbit(F->G1 + (size_t)i * F->words, j);
    }
    uint32_t g0 = 0;
    for (uint32_t rr = 0; rr < rows; rr++) {
        if (used[rr]) continue;
        const uint64_t *src = W + (size_t)rr * fw;
        for (uint32_t j = 0; j < k; j++)
            if (tbit(src, F->punct[j])) fatal("G0 does not vanish on the punctured coordinates");
        for (uint32_t j = 0; j < F->n; j++)
            if (tbit(src, F->kept[j])) sbit(F->G0 + (size_t)g0 * F->words, j);
        g0++;
    }
    if (g0 != F->checks) fatal("check row bookkeeping failed");
    free(prow);
    free(used);
    free(gone);
    free(W);
}

/* ------------------------------------------------------------------------------------ base code (point reduction) */

typedef struct {
    uint32_t nb, delta, dimA, rank;
    uint32_t *pts;
    int32_t *col_of_pt;
    size_t words;
    uint64_t *H;
} basecode_t;

static void point_vector(const spec_t *S, const uint32_t *mons, uint32_t dimA, uint32_t x, uint64_t *v, size_t vw) {
    memset(v, 0, vw * sizeof(uint64_t));
    for (uint32_t i = 0; i < dimA; i++)
        if ((x & mons[i]) == mons[i]) sbit(v, i);
    (void)S;
}

/* Clears every pivot coordinate of v, lowest first; each pivot vector has its pivot as lowest bit. */
static void clear_pivots(uint64_t *v, size_t vw, const uint64_t *piv, const uint64_t *is_piv) {
    for (size_t w = 0; w < vw; w++) {
        uint64_t pend = v[w] & is_piv[w];
        while (pend) {
            unsigned bb = (unsigned)__builtin_ctzll(pend);
            const uint64_t *row = piv + (w * 64U + bb) * vw;
            for (size_t u = w; u < vw; u++) v[u] ^= row[u];
            pend = v[w] & is_piv[w] & ~((2ULL << bb) - 1ULL);
        }
    }
}

static void make_base(const spec_t *S, basecode_t *B) {
    memset(B, 0, sizeof(*B));
    uint32_t N = 1U << S->L;
    uint32_t *mons = zalloc(N, sizeof(uint32_t));
    uint32_t dimA = 0;
    for (uint32_t msk = 0; msk < N; msk++)
        if (__builtin_popcount(msk) <= S->r) mons[dimA++] = msk;
    B->dimA = dimA;
    size_t vw = ((size_t)dimA + 63U) / 64U;
    uint64_t *piv = zalloc((size_t)dimA * vw, sizeof(uint64_t));
    uint64_t *is_piv = zalloc(vw, sizeof(uint64_t));
    uint64_t *v = zalloc(vw, sizeof(uint64_t));
    uint32_t rank = 0;
    for (uint32_t i = S->np; i-- > 0U;) {
        point_vector(S, mons, dimA, S->P[i], v, vw);
        clear_pivots(v, vw, piv, is_piv);
        for (size_t w = 0; w < vw; w++)
            if (v[w]) {
                size_t b = w * 64U + (size_t)__builtin_ctzll(v[w]);
                memcpy(piv + b * vw, v, vw * sizeof(uint64_t));
                sbit(is_piv, b);
                rank++;
                break;
            }
    }
    B->rank = rank;
    if (rank != S->np) fatal("Base-Code Reduction hypothesis fails: rank(RM(%d,%d)|_P) = %u < |P| = %u", S->r, S->L, rank, S->np);
    uint32_t delta = dimA - rank;
    if (delta == 0U || delta > 128U) fatal("base check count delta=%u outside [1, 128]", delta);
    B->delta = delta;
    uint32_t *free_at = zalloc(delta, sizeof(uint32_t));
    uint32_t nf = 0;
    for (uint32_t i = 0; i < dimA; i++)
        if (!tbit(is_piv, i)) free_at[nf++] = i;
    if (nf != delta) fatal("free monomial bookkeeping failed");
    uint8_t *inP = zalloc(N, 1);
    for (uint32_t i = 0; i < S->np; i++) inP[S->P[i]] = 1;
    B->nb = N - S->np;
    B->pts = zalloc(B->nb, sizeof(uint32_t));
    B->col_of_pt = zalloc(N, sizeof(int32_t));
    B->words = ((size_t)B->nb + 63U) / 64U;
    B->H = zalloc((size_t)delta * B->words, sizeof(uint64_t));
    uint32_t col = 0;
    for (uint32_t x = 0; x < N; x++) {
        if (inP[x]) {
            B->col_of_pt[x] = -1;
            continue;
        }
        B->col_of_pt[x] = (int32_t)col;
        B->pts[col] = x;
        point_vector(S, mons, dimA, x, v, vw);
        clear_pivots(v, vw, piv, is_piv);
        for (uint32_t t = 0; t < delta; t++)
            if (tbit(v, free_at[t])) sbit(B->H + (size_t)t * B->words, col);
        col++;
    }
    free(inP);
    free(free_at);
    free(v);
    free(is_piv);
    free(piv);
    free(mons);
}

/* ------------------------------------------------------------------------------------ automorphisms */

typedef struct {
    int declared, verified;
    uint32_t order, orbits, largest, cols;
    uint32_t *order_col;   /* canonical order: position -> column */
    uint32_t *first_pos;   /* orbits + 1 entries */
} sym_t;

static uint32_t act_on_point(const spec_t *S, int which, uint32_t x) {
    uint32_t mask = (1U << S->field_bits) - 1U, low = x & mask;
    uint32_t img = which ? field_mul(low, low, (unsigned)S->field_bits, S->poly) : field_mul(low, S->gmul, (unsigned)S->field_bits, S->poly);
    return (x & ~mask) | img;
}

static uint32_t uf_find(uint32_t *parent, uint32_t x) {
    while (parent[x] != x) {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    return x;
}

/* Union-find orbits; root[x] is the least element of the orbit of x. */
static void orbit_roots(uint32_t n, uint32_t *const *perm, int np, uint32_t *root) {
    for (uint32_t x = 0; x < n; x++) root[x] = x;
    for (int g = 0; g < np; g++)
        for (uint32_t x = 0; x < n; x++) {
            uint32_t a = uf_find(root, x), b = uf_find(root, perm[g][x]);
            if (a < b) root[b] = a;
            else if (b < a) root[a] = b;
        }
    for (uint32_t x = 0; x < n; x++) root[x] = uf_find(root, x);
}

typedef struct {
    uint32_t size, least;
} orb_key_t;

static int orb_key_cmp(const void *a, const void *b) {
    const orb_key_t *x = (const orb_key_t *)a, *y = (const orb_key_t *)b;
    if (x->size != y->size) return x->size > y->size ? -1 : 1;
    return x->least < y->least ? -1 : (x->least > y->least ? 1 : 0);
}

static uint32_t closure_size(uint32_t n, uint32_t *const *perm, int np) {
    const uint32_t LIMIT = 8192U;
    uint32_t **list = zalloc(LIMIT, sizeof(uint32_t *));
    uint32_t *tmp = zalloc(n, sizeof(uint32_t));
    list[0] = zalloc(n, sizeof(uint32_t));
    for (uint32_t x = 0; x < n; x++) list[0][x] = x;
    uint32_t count = 1;
    for (uint32_t at = 0; at < count; at++)
        for (int g = 0; g < np; g++) {
            for (uint32_t x = 0; x < n; x++) tmp[x] = perm[g][list[at][x]];
            int known = 0;
            for (uint32_t e = 0; e < count && !known; e++) known = memcmp(list[e], tmp, (size_t)n * sizeof(uint32_t)) == 0;
            if (known) continue;
            if (count == LIMIT) fatal("generated permutation group exceeds %u elements", LIMIT);
            list[count] = zalloc(n, sizeof(uint32_t));
            memcpy(list[count++], tmp, (size_t)n * sizeof(uint32_t));
        }
    for (uint32_t e = 0; e < count; e++) free(list[e]);
    free(list);
    free(tmp);
    return count;
}

static void sym_trivial(uint32_t cols, sym_t *Y) {
    memset(Y, 0, sizeof(*Y));
    Y->cols = cols;
    Y->order = 1;
    Y->orbits = cols;
    Y->largest = 1;
    Y->order_col = zalloc(cols, sizeof(uint32_t));
    Y->first_pos = zalloc((size_t)cols + 1U, sizeof(uint32_t));
    for (uint32_t j = 0; j <= cols; j++) {
        if (j < cols) Y->order_col[j] = j;
        Y->first_pos[j] = j;
    }
}

static void sym_verify(const spec_t *S, uint32_t N, const uint32_t *coord, uint32_t cols, const int32_t *col_of, const uint64_t *const *mat,
                       const uint32_t *mat_rows, int nmat, size_t words, sym_t *Y) {
    if (!S->has_aut) {
        sym_trivial(cols, Y);
        return;
    }
    memset(Y, 0, sizeof(*Y));
    Y->declared = 1;
    Y->cols = cols;
    int np = S->frobenius ? 2 : 1;
    uint32_t *perm[2] = {NULL, NULL};
    uint8_t *hit = zalloc(cols, 1);
    for (int g = 0; g < np; g++) {
        perm[g] = zalloc(cols, sizeof(uint32_t));
        memset(hit, 0, cols);
        for (uint32_t j = 0; j < cols; j++) {
            uint32_t half = coord[j] >= N ? N : 0U;
            int32_t to = col_of[half + act_on_point(S, g, coord[j] - half)];
            if (to < 0 || hit[to]) fatal("declared automorphism generator %d does not permute the columns", g);
            hit[to] = 1;
            perm[g][j] = (uint32_t)to;
        }
    }
    free(hit);
    uint64_t *img = zalloc(words, sizeof(uint64_t)), *scratch = zalloc(words, sizeof(uint64_t));
    for (int mi = 0; mi < nmat; mi++) {
        rref_t R;
        rref_init(&R, mat_rows[mi], words);
        for (uint32_t r = 0; r < mat_rows[mi]; r++) {
            memcpy(scratch, mat[mi] + (size_t)r * words, words * sizeof(uint64_t));
            if (!rref_add(&R, scratch)) fatal("matrix %d handed to the automorphism check is rank deficient", mi);
        }
        for (int g = 0; g < np; g++)
            for (uint32_t r = 0; r < mat_rows[mi]; r++) {
                const uint64_t *src = mat[mi] + (size_t)r * words;
                memset(img, 0, words * sizeof(uint64_t));
                for (uint32_t j = 0; j < cols; j++)
                    if (tbit(src, j)) sbit(img, perm[g][j]);
                if (!rref_has(&R, img, scratch)) fatal("row space of matrix %d is not invariant under generator %d", mi, g);
            }
        rref_drop(&R);
    }
    free(img);
    free(scratch);
    Y->order = closure_size(cols, perm, np);
    uint32_t *root = zalloc(cols, sizeof(uint32_t)), *size = zalloc(cols, sizeof(uint32_t));
    orbit_roots(cols, perm, np, root);
    uint32_t norb = 0;
    for (uint32_t j = 0; j < cols; j++) {
        if (root[j] == j) norb++;
        size[root[j]]++;
    }
    orb_key_t *keys = zalloc(norb, sizeof(orb_key_t));
    uint32_t at = 0;
    for (uint32_t j = 0; j < cols; j++)
        if (root[j] == j) keys[at++] = (orb_key_t){size[j], j};
    qsort(keys, norb, sizeof(orb_key_t), orb_key_cmp);
    Y->orbits = norb;
    Y->first_pos = zalloc((size_t)norb + 1U, sizeof(uint32_t));
    uint32_t *slot = zalloc(cols, sizeof(uint32_t));
    uint32_t pos = 0;
    for (uint32_t o = 0; o < norb; o++) {
        if (Y->order % keys[o].size != 0U) fatal("orbit size %u does not divide the group order %u", keys[o].size, Y->order);
        if (keys[o].size > Y->largest) Y->largest = keys[o].size;
        Y->first_pos[o] = pos;
        slot[keys[o].least] = pos;
        pos += keys[o].size;
    }
    Y->first_pos[norb] = pos;
    Y->order_col = zalloc(cols, sizeof(uint32_t));
    for (uint32_t j = 0; j < cols; j++) Y->order_col[slot[root[j]]++] = j;
    Y->verified = 1;
    free(slot);
    free(keys);
    free(size);
    free(root);
    free(perm[0]);
    free(perm[1]);
}

/* ------------------------------------------------------------------------------------ moments */

typedef struct {
    uint64_t singles, singles_bad, pairs, pairs_bad, triples, triples_bad;
    double sec;
    int ok;
} mom_t;

typedef struct {
    const uint64_t *rows, *colmaj;
    uint32_t N;
    size_t rw, cw;
    atomic_uint *cursor;
    uint64_t pairs, pairs_bad, triples, triples_bad;
    uint32_t done;
    int failed, finished;
} mom_work_t;

static void *hash_moment_worker(void *arg) {
    mom_work_t *J = (mom_work_t *)arg;
    size_t rw = J->rw, cw = J->cw;
    uint64_t *v = malloc(rw * sizeof(uint64_t)), *sum = malloc(cw * sizeof(uint64_t));
    if (!v || !sum) {
        free(v);
        free(sum);
        J->failed = 1;
        return NULL;
    }
    for (;;) {
        uint32_t j = atomic_fetch_add(J->cursor, 1U);
        if (j >= J->N) break;
        const uint64_t *rj = J->rows + (size_t)j * rw;
        for (uint32_t i = 0; i < j; i++) {
            const uint64_t *ri = J->rows + (size_t)i * rw;
            uint64_t par = 0;
            for (size_t w = 0; w < rw; w++) {
                v[w] = ri[w] & rj[w];
                par ^= v[w];
            }
            J->pairs++;
            J->pairs_bad += (uint64_t)__builtin_parityll(par);
            if (i == 0U) continue;
            /* sum bit l = parity of |g_l & g_i & g_j|, needed for l < i only */
            size_t top = ((size_t)i - 1U) / 64U + 1U;
            memset(sum, 0, top * sizeof(uint64_t));
            for (size_t w = 0; w < rw; w++)
                for (uint64_t x = v[w]; x; x &= x - 1U) {
                    const uint64_t *col = J->colmaj + (w * 64U + (size_t)__builtin_ctzll(x)) * cw;
                    for (size_t u = 0; u < top; u++) sum[u] ^= col[u];
                }
            uint64_t bad = 0;
            for (size_t u = 0; u + 1U < top; u++) bad += (uint64_t)__builtin_popcountll(sum[u]);
            unsigned rem = (unsigned)(i % 64U);
            bad += (uint64_t)__builtin_popcountll(rem ? (sum[top - 1U] & ((1ULL << rem) - 1ULL)) : sum[top - 1U]);
            J->triples += (uint64_t)i;
            J->triples_bad += bad;
        }
        J->done++;
    }
    free(v);
    free(sum);
    J->finished = 1;
    return NULL;
}

static void check_moments_all(const fac_t *F, int nt, mom_t *M) {
    memset(M, 0, sizeof(*M));
    double t0 = wall();
    uint32_t N = F->k + F->checks;
    size_t rw = F->words, cw = ((size_t)N + 63U) / 64U;
    uint64_t *rows = zalloc((size_t)N * rw, sizeof(uint64_t));
    memcpy(rows, F->G1, (size_t)F->k * rw * sizeof(uint64_t));
    memcpy(rows + (size_t)F->k * rw, F->G0, (size_t)F->checks * rw * sizeof(uint64_t));
    uint64_t *colmaj = zalloc((size_t)F->n * cw, sizeof(uint64_t));
    for (uint32_t l = 0; l < N; l++) {
        uint32_t weight = 0;
        for (uint32_t c = 0; c < F->n; c++)
            if (tbit(rows + (size_t)l * rw, c)) {
                weight++;
                sbit(colmaj + (size_t)c * cw, l);
            }
        M->singles++;
        if ((weight % 2U) != (l < F->k ? 1U : 0U)) M->singles_bad++;
    }
    atomic_uint cursor;
    atomic_init(&cursor, 0U);
    mom_work_t work[THREADS_MAX];
    memset(work, 0, sizeof(work));
    for (int t = 0; t < nt; t++) {
        work[t].rows = rows;
        work[t].colmaj = colmaj;
        work[t].N = N;
        work[t].rw = rw;
        work[t].cw = cw;
        work[t].cursor = &cursor;
    }
    if (spawn_join(hash_moment_worker, work, sizeof(work[0]), nt, "hash_moment_worker")) fatal("moment workers failed");
    uint32_t done = 0;
    for (int t = 0; t < nt; t++) {
        if (work[t].failed || !work[t].finished) fatal("hash_moment_worker[%d] did not complete", t);
        done += work[t].done;
        M->pairs += work[t].pairs;
        M->pairs_bad += work[t].pairs_bad;
        M->triples += work[t].triples;
        M->triples_bad += work[t].triples_bad;
    }
    if (done != N || M->pairs != choose_u64(N, 2) || M->triples != choose_u64(N, 3))
        fatal("moment coverage failed (rows=%u/%u, pairs=%" PRIu64 ", triples=%" PRIu64 ")", done, N, M->pairs, M->triples);
    M->ok = !(M->singles_bad || M->pairs_bad || M->triples_bad);
    M->sec = wall() - t0;
    free(rows);
    free(colmaj);
}

/* ------------------------------------------------------------------------------------ d(RM(2, L)^perp) */

typedef struct {
    uint32_t dimB, points, gens, chain[4], distance;
    uint64_t lookups, found;
    int flat8;
    double sec;
} dual_t;

static s128 quad_column(int L, uint32_t x) {
    s128 c = {1ULL, 0ULL};
    unsigned at = 1;
    for (int i = 0; i < L; i++, at++)
        if ((x >> i) & 1U) {
            if (at < 64U) c.lo |= 1ULL << at;
            else c.hi |= 1ULL << (at - 64U);
        }
    for (int i = 0; i < L; i++)
        for (int j = i + 1; j < L; j++, at++)
            if ((x >> i) & (x >> j) & 1U) {
                if (at < 64U) c.lo |= 1ULL << at;
                else c.hi |= 1ULL << (at - 64U);
            }
    return c;
}

typedef struct {
    uint32_t mask;
    int32_t *slot;
    const s128 *col;
} colset_t;

static int32_t colset_find(const colset_t *T, uint64_t lo, uint64_t hi) {
    for (uint32_t h = (uint32_t)hash128(lo, hi) & T->mask;; h = (h + 1U) & T->mask) {
        int32_t x = T->slot[h];
        if (x < 0) return -1;
        if (T->col[x].lo == lo && T->col[x].hi == hi) return x;
    }
}

static void check_orbits(uint32_t N, uint32_t *const *perm, int np, uint32_t fixed, uint32_t expect_big, const char *what) {
    uint32_t *root = zalloc(N, sizeof(uint32_t)), *size = zalloc(N, sizeof(uint32_t));
    orbit_roots(N, perm, np, root);
    uint32_t norb = 0, big = 0;
    for (uint32_t x = 0; x < N; x++) {
        if (root[x] == x) norb++;
        size[root[x]]++;
    }
    for (uint32_t x = 0; x < N; x++) {
        if (size[root[x]] > big) big = size[root[x]];
        if ((x < fixed) != (size[root[x]] == 1U)) fatal("affine orbit chain failed (%s): unexpected fixed points", what);
    }
    if (norb != fixed + 1U || big != expect_big) fatal("affine orbit chain failed (%s)", what);
    free(root);
    free(size);
}

static void check_dual_distance(const spec_t *S, dual_t *Dd) {
    memset(Dd, 0, sizeof(*Dd));
    double t0 = wall();
    int L = S->L;
    uint32_t N = 1U << L, dimB = (uint32_t)(1 + L + L * (L - 1) / 2);
    size_t words = (size_t)N / 64U;
    Dd->dimB = dimB;
    Dd->points = N;
    s128 *col = zalloc(N, sizeof(s128));
    for (uint32_t x = 0; x < N; x++) col[x] = quad_column(L, x);
    /* Explicit generator matrix of RM(2, L), one row per monomial, built from the definition. */
    uint64_t *rows = zalloc((size_t)dimB * words, sizeof(uint64_t));
    uint32_t at = 0;
    for (uint32_t msk = 0; msk < N; msk++) {
        if (__builtin_popcount(msk) > 2) continue;
        for (uint32_t x = 0; x < N; x++)
            if ((x & msk) == msk) sbit(rows + (size_t)at * words, x);
        at++;
    }
    if (at != dimB) fatal("RM(2,%d) row bookkeeping failed", L);
    rref_t R;
    rref_init(&R, dimB, words);
    uint64_t *img = zalloc(words, sizeof(uint64_t)), *scratch = zalloc(words, sizeof(uint64_t));
    for (uint32_t t = 0; t < dimB; t++) {
        memcpy(scratch, rows + (size_t)t * words, words * sizeof(uint64_t));
        if (!rref_add(&R, scratch)) fatal("RM(2,%d) generator matrix is rank deficient", L);
    }
    int np = L + L * (L - 1);
    uint32_t **perm = zalloc((size_t)np, sizeof(uint32_t *));
    int *src_coord = zalloc((size_t)np, sizeof(int));
    int g = 0;
    for (int i = 0; i < L; i++) {
        perm[g] = zalloc(N, sizeof(uint32_t));
        src_coord[g] = -1;
        for (uint32_t x = 0; x < N; x++) perm[g][x] = x ^ (1U << i);
        g++;
    }
    for (int j = 0; j < L; j++)
        for (int i = 0; i < L; i++) {
            if (i == j) continue;
            perm[g] = zalloc(N, sizeof(uint32_t));
            src_coord[g] = j;
            for (uint32_t x = 0; x < N; x++) perm[g][x] = ((x >> j) & 1U) ? (x ^ (1U << i)) : x;
            g++;
        }
    for (g = 0; g < np; g++) {
        for (uint32_t t = 0; t < dimB; t++) {
            memset(img, 0, words * sizeof(uint64_t));
            for (uint32_t x = 0; x < N; x++)
                if (tbit(rows + (size_t)t * words, x)) sbit(img, perm[g][x]);
            if (!rref_has(&R, img, scratch)) fatal("RM(2,%d) is not invariant under affine generator %d", L, g);
        }
        Dd->gens++;
    }
    rref_drop(&R);
    free(img);
    free(scratch);
    free(rows);
    /* Orbit chain: translations transitive; all transvections fix 0 only; those reading a coordinate
     * j >= 1 also fix e_0; those reading j >= 2 fix the plane <e_0, e_1> and nothing else. */
    uint32_t **pick = zalloc((size_t)np, sizeof(uint32_t *));
    check_orbits(N, perm, L, 0U, N, "translations");
    Dd->chain[0] = N;
    for (int stage = 0; stage < 3; stage++) {
        int cnt = 0;
        for (g = L; g < np; g++)
            if (src_coord[g] >= stage) pick[cnt++] = perm[g];
        uint32_t fixed = stage == 0 ? 1U : (stage == 1 ? 2U : 4U);
        check_orbits(N, pick, cnt, fixed, N - fixed, "transvections");
        Dd->chain[stage + 1] = N - fixed;
    }
    free(pick);
    for (g = 0; g < np; g++) free(perm[g]);
    free(perm);
    free(src_coord);

    colset_t T;
    T.mask = (1U << (bits_for(N) + 2U)) - 1U;
    T.slot = zalloc((size_t)T.mask + 1U, sizeof(int32_t));
    T.col = col;
    for (uint32_t h = 0; h <= T.mask; h++) T.slot[h] = -1;
    uint64_t found = 0;
    for (uint32_t x = 0; x < N; x++) {
        if ((col[x].lo | col[x].hi) == 0ULL) found++;                 /* weight 1 */
        if (colset_find(&T, col[x].lo, col[x].hi) >= 0) found++;      /* weight 2 */
        uint32_t h = (uint32_t)hash128(col[x].lo, col[x].hi) & T.mask;
        while (T.slot[h] >= 0) h = (h + 1U) & T.mask;
        T.slot[h] = (int32_t)x;
    }
    const uint32_t fix[4] = {0U, 1U, 2U, 4U};
    uint64_t alo = col[0].lo ^ col[1].lo ^ col[2].lo, ahi = col[0].hi ^ col[1].hi ^ col[2].hi;
    if ((alo | ahi) == 0ULL) found++;                                   /* {0, e0, e1} */
    if (((alo ^ col[3].lo) | (ahi ^ col[3].hi)) == 0ULL) found++;       /* the whole plane */
    alo ^= col[4].lo;
    ahi ^= col[4].hi;
    if ((alo | ahi) == 0ULL) found++;                                   /* {0, e0, e1, e2} */
    uint8_t *is_fix = zalloc(N, 1);
    for (int i = 0; i < 4; i++) is_fix[fix[i]] = 1;
    int32_t z = colset_find(&T, alo, ahi);
    Dd->lookups++;
    if (z >= 0 && !is_fix[z]) found++;                                  /* one more point */
    for (uint32_t x = 0; x < N; x++) {
        if (is_fix[x]) continue;
        uint64_t blo = alo ^ col[x].lo, bhi = ahi ^ col[x].hi;
        z = colset_find(&T, blo, bhi);
        Dd->lookups++;
        if (z > (int32_t)x && !is_fix[z]) found++;                      /* two more points */
        for (uint32_t y = x + 1U; y < N; y++) {
            if (is_fix[y]) continue;
            z = colset_find(&T, blo ^ col[y].lo, bhi ^ col[y].hi);
            Dd->lookups++;
            if (z > (int32_t)y && !is_fix[z]) found++;                  /* three more points */
        }
    }
    Dd->found = found;
    if (found) fatal("RM(2,%d)^perp has a nonzero codeword of weight <= 7", L);
    if (S->nf == 8U) {
        uint64_t lo = 0, hi = 0;
        for (uint32_t i = 0; i < 8U; i++) {
            lo ^= col[S->F[i]].lo;
            hi ^= col[S->F[i]].hi;
        }
        Dd->flat8 = (lo | hi) == 0ULL;
    }
    Dd->distance = 8;
    free(is_fix);
    free(T.slot);
    free(col);
    Dd->sec = wall() - t0;
}

/* ------------------------------------------------------------------------------------ check recombination */

/* Multiplies every syndrome by a random invertible matrix (rows drawn from a xorshift generator and
 * tested by elimination).  The code is unchanged; only the coordinates of the syndromes move. */
static void recombine(s128 *syn, uint32_t m, uint32_t bits, uint64_t seed) {
    s128 row[128], red[128];
    uint64_t state = seed;
    for (uint32_t tries = 0;; tries++) {
        if (tries > 2000U) fatal("could not draw an invertible recombination");
        for (uint32_t i = 0; i < bits; i++) {
            uint64_t w[2];
            for (int q = 0; q < 2; q++) {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                w[q] = state * 0x2545f4914f6cdd1dULL;
            }
            row[i].lo = bits >= 64U ? w[0] : (w[0] >> (64U - bits));
            row[i].hi = bits <= 64U ? 0ULL : (bits == 128U ? w[1] : (w[1] >> (128U - bits)));
            red[i] = row[i];
        }
        uint32_t rank = 0;
        for (uint32_t i = 0; i < bits; i++) {
            s128 v = red[i];
            for (uint32_t b = 0; b < rank; b++) {
                s128 p = red[b]; /* lowest set bit of red[b] is its pivot */
                uint64_t plo = p.lo & (0ULL - p.lo), phi = p.lo ? 0ULL : (p.hi & (0ULL - p.hi));
                if ((v.lo & plo) | (v.hi & phi)) {
                    v.lo ^= p.lo;
                    v.hi ^= p.hi;
                }
            }
            if (v.lo | v.hi) {
                /* keep earlier vectors free of the new pivot */
                uint64_t plo = v.lo & (0ULL - v.lo), phi = v.lo ? 0ULL : (v.hi & (0ULL - v.hi));
                for (uint32_t b = 0; b < rank; b++)
                    if ((red[b].lo & plo) | (red[b].hi & phi)) {
                        red[b].lo ^= v.lo;
                        red[b].hi ^= v.hi;
                    }
                red[rank++] = v;
            }
        }
        if (rank == bits) break;
    }
    for (uint32_t c = 0; c < m; c++) {
        s128 out = {0, 0};
        for (uint32_t i = 0; i < bits; i++) {
            uint64_t b = (uint64_t)__builtin_parityll((row[i].lo & syn[c].lo) ^ (row[i].hi & syn[c].hi));
            if (i < 64U) out.lo |= b << i;
            else out.hi |= b << (i - 64U);
        }
        syn[c] = out;
    }
}

/* ------------------------------------------------------------------------------------ second stage: types */

#define LW 3       /* 64-bit words per factory syndrome */
#define LIFT_SLACK 3 /* largest slack weight s_P + 2 s_K enumerated */
enum { KIND_NONE = 0, KIND_P, KIND_PP, KIND_K, KIND_PPP, KIND_PK, KIND_COUNT };

typedef struct {
    int top, tampered;
    uint32_t np, nb, bits;
    uint64_t *p[LW];                     /* kept copy of each point of P, one array per syndrome word */
    uint64_t *c0[LW], *c1[LW], *cc[LW];  /* by base column: copy 0, copy 1, both copies */
    uint32_t *colp, *col0, *col1;
    const uint32_t *point; /* base column -> point */
    const uint64_t *G0, *G1;
    uint32_t checks, k;
    size_t words;
    uint32_t dimB, rank_points, rank_cols, rank_both;
} lift_t;

typedef struct {
    uint64_t words[WMAX + 1], lifts[WMAX + 1], acc[WMAX + 1], harm[WMAX + 1], kind[KIND_COUNT];
    int has_least;
    uint32_t least_w, least[WMAX];
    int has_word;
    uint32_t word_w, word[WMAX]; /* least canonical base word: smallest weight, then least sorted list of points */
} ltally_t;

/* ------------------------------------------------------------------------------------ search state */

typedef struct {
    uint32_t m, bits;
    const uint64_t *label;   /* per column; NULL when every codeword counts */
    size_t label_words;
    uint32_t *col_at;        /* mirrored position -> column */
    uint32_t n_anchor, *anchor;
    uint64_t *lo, *hi;       /* recombined syndromes by mirrored position */
    uint32_t *sf;            /* low 32 bits of lo */
    /* pair blocks */
    uint32_t B, NB;
    uint32_t *sblock, *s_start, *s_list;
    uint32_t *b_start, *pf;
    uint16_t *pa, *pb;       /* pair (pa < pb); inside a block pb increases */
    int t, q_min, q_max, tampered;
    int self_q;              /* t - 1 when weight 2t is searched, else -1 (see pair_duplicates) */
    uint8_t *is_anchor;      /* by mirrored position */
    uint32_t word_bits;      /* Bloom words = 2^word_bits */
    const uint64_t *raw;
    uint32_t raw_rows;
    size_t raw_words;
    const lift_t *lift;      /* NULL in direct mode */
} hunt_t;

typedef struct {
    uint64_t acc[WMAX + 1], harm[WMAX + 1];
    int has[WMAX + 1];
    uint32_t wit[WMAX + 1][WMAX];
    ltally_t lt;
} tally_t;

static uint32_t pass_of(const hunt_t *H, uint64_t lo, uint64_t hi) {
    uint32_t B = H->B, sh = H->bits > B ? H->bits - B : 0U;
    uint64_t v;
    if (sh >= 64U) v = hi >> (sh - 64U);
    else if (sh == 0U) v = lo;
    else v = (lo >> sh) | (hi << (64U - sh));
    return (uint32_t)(v & (uint64_t)(H->NB - 1U));
}

static void blocks_drop(hunt_t *H) {
    free(H->sblock);
    free(H->s_start);
    free(H->s_list);
    free(H->b_start);
    free(H->pf);
    free(H->pa);
    free(H->pb);
    H->sblock = H->s_start = H->s_list = H->b_start = H->pf = NULL;
    H->pa = H->pb = NULL;
}

static void blocks_make(hunt_t *H, uint32_t B) {
    uint32_t m = H->m;
    H->B = B;
    H->NB = 1U << B;
    H->sblock = zalloc(m, sizeof(uint32_t));
    for (uint32_t p = 0; p < m; p++) H->sblock[p] = pass_of(H, H->lo[p], H->hi[p]);
    H->s_start = zalloc((size_t)H->NB + 1U, sizeof(uint32_t));
    H->s_list = zalloc(m, sizeof(uint32_t));
    H->b_start = zalloc((size_t)H->NB + 1U, sizeof(uint32_t));
    uint64_t np = (uint64_t)m * (uint64_t)(m - 1U) / 2U;
    if (np >= 0xFFFFFFFFULL) fatal("too many column pairs");
    for (uint32_t p = 0; p < m; p++) H->s_start[H->sblock[p] + 1U]++;
    for (uint32_t b = 1; b < m; b++)
        for (uint32_t a = 0; a < b; a++) H->b_start[(H->sblock[a] ^ H->sblock[b]) + 1U]++;
    for (uint32_t x = 0; x < H->NB; x++) {
        H->s_start[x + 1U] += H->s_start[x];
        H->b_start[x + 1U] += H->b_start[x];
    }
    uint32_t *fill = zalloc(H->NB, sizeof(uint32_t));
    memcpy(fill, H->s_start, (size_t)H->NB * sizeof(uint32_t));
    for (uint32_t p = 0; p < m; p++) H->s_list[fill[H->sblock[p]]++] = p;
    memcpy(fill, H->b_start, (size_t)H->NB * sizeof(uint32_t));
    H->pf = zalloc((size_t)np, sizeof(uint32_t));
    H->pa = zalloc((size_t)np, sizeof(uint16_t));
    H->pb = zalloc((size_t)np, sizeof(uint16_t));
    for (uint32_t b = 1; b < m; b++)
        for (uint32_t a = 0; a < b; a++) {
            uint32_t at = fill[H->sblock[a] ^ H->sblock[b]]++;
            H->pf[at] = H->sf[a] ^ H->sf[b];
            H->pa[at] = (uint16_t)a;
            H->pb[at] = (uint16_t)b;
        }
    free(fill);
}

static int harmful_set(const hunt_t *H, const uint32_t *pos, int cnt) {
    if (!H->label) return 1;
    for (size_t w = 0; w < H->label_words; w++) {
        uint64_t x = 0;
        for (int a = 0; a < cnt; a++) x ^= H->label[(size_t)H->col_at[pos[a]] * H->label_words + w];
        if (x) return 1;
    }
    return 0;
}

static void note_set(const hunt_t *H, tally_t *T, int weight, const uint32_t *pos) {
    if (!H->tampered && H->raw)
        for (uint32_t r = 0; r < H->raw_rows; r++) {
            int par = 0;
            for (int a = 0; a < weight; a++) par ^= tbit(H->raw + (size_t)r * H->raw_words, H->col_at[pos[a]]);
            if (par) fatal("internal error: a zero-syndrome set fails the raw check rows");
        }
    T->acc[weight]++;
    if (harmful_set(H, pos, weight)) {
        T->harm[weight]++;
        if (!T->has[weight]) {
            T->has[weight] = 1;
            for (int a = 0; a < weight; a++) T->wit[weight][a] = H->col_at[pos[a]];
        }
    }
}

/* ------------------------------------------------------------------------------------ second stage: literal enumeration */

/* Factory syndromes of the columns used by the second stage, read column by column from G_0. */
static void lift_make(const spec_t *S, const fac_t *F, const basecode_t *Bc, int top, lift_t *Lf) {
    memset(Lf, 0, sizeof(*Lf));
    if (F->checks > 64U * (uint32_t)LW) fatal("%u factory checks exceed the %d-bit second-stage syndromes", F->checks, 64 * LW);
    Lf->top = top;
    Lf->np = S->np;
    Lf->nb = Bc->nb;
    Lf->bits = F->checks;
    Lf->G0 = F->G0;
    Lf->G1 = F->G1;
    Lf->checks = F->checks;
    Lf->k = F->k;
    Lf->words = F->words;
    Lf->point = Bc->pts;
    for (int q = 0; q < LW; q++) {
        Lf->p[q] = zalloc(S->np, sizeof(uint64_t));
        Lf->c0[q] = zalloc(Bc->nb, sizeof(uint64_t));
        Lf->c1[q] = zalloc(Bc->nb, sizeof(uint64_t));
        Lf->cc[q] = zalloc(Bc->nb, sizeof(uint64_t));
    }
    Lf->colp = zalloc(S->np, sizeof(uint32_t));
    Lf->col0 = zalloc(Bc->nb, sizeof(uint32_t));
    Lf->col1 = zalloc(Bc->nb, sizeof(uint32_t));
    for (uint32_t i = 0; i < S->np; i++) {
        int32_t c = F->col_of[(S->copy[i] ? 0U : F->N) + S->P[i]]; /* the copy that is not punctured */
        if (c < 0) fatal("a punctured point has no kept copy");
        Lf->colp[i] = (uint32_t)c;
        for (uint32_t r = 0; r < F->checks; r++)
            if (tbit(F->G0 + (size_t)r * F->words, (size_t)c)) Lf->p[r / 64U][i] |= 1ULL << (r % 64U);
    }
    for (uint32_t j = 0; j < Bc->nb; j++) {
        int32_t a = F->col_of[Bc->pts[j]], b = F->col_of[F->N + Bc->pts[j]];
        if (a < 0 || b < 0) fatal("a base point has a punctured copy");
        Lf->col0[j] = (uint32_t)a;
        Lf->col1[j] = (uint32_t)b;
        for (uint32_t r = 0; r < F->checks; r++) {
            const uint64_t *row = F->G0 + (size_t)r * F->words;
            if (tbit(row, (size_t)a)) Lf->c0[r / 64U][j] |= 1ULL << (r % 64U);
            if (tbit(row, (size_t)b)) Lf->c1[r / 64U][j] |= 1ULL << (r % 64U);
        }
        for (int q = 0; q < LW; q++) Lf->cc[q][j] = Lf->c0[q][j] ^ Lf->c1[q][j];
    }
}

static void lift_drop(lift_t *Lf) {
    for (int q = 0; q < LW; q++) {
        free(Lf->p[q]);
        free(Lf->c0[q]);
        free(Lf->c1[q]);
        free(Lf->cc[q]);
    }
    free(Lf->colp);
    free(Lf->col0);
    free(Lf->col1);
    memset(Lf, 0, sizeof(*Lf));
}

/* slack(x): the syndrome of the kept copy of x for x in P, of both copies of x otherwise.  Ranks of the
 * vectors quad_column(x), of the vectors slack(x), and of both side by side, over all points x.  Equal
 * ranks mean that slack is an injective linear image of the evaluation vector of RM(2, L). */
static void lift_check_slack(const spec_t *S, const basecode_t *Bc, lift_t *Lf) {
    uint32_t N = 1U << S->L;
    size_t vw = 2U + (size_t)LW;
    uint64_t *all = zalloc((size_t)N * vw, sizeof(uint64_t)), *v = zalloc(vw, sizeof(uint64_t));
    uint8_t *hit = zalloc(N, 1);
    for (uint32_t i = 0; i < S->np; i++) {
        uint64_t *row = all + (size_t)S->P[i] * vw;
        for (int q = 0; q < LW; q++) row[q] = Lf->p[q][i];
        hit[S->P[i]]++;
    }
    for (uint32_t j = 0; j < Bc->nb; j++) {
        uint64_t *row = all + (size_t)Bc->pts[j] * vw;
        for (int q = 0; q < LW; q++) row[q] = Lf->cc[q][j];
        hit[Bc->pts[j]]++;
    }
    for (uint32_t x = 0; x < N; x++) {
        if (hit[x] != 1U) fatal("slack column bookkeeping failed at point %u", x);
        s128 b = quad_column(S->L, x);
        all[(size_t)x * vw + (size_t)LW] = b.lo;
        all[(size_t)x * vw + (size_t)LW + 1U] = b.hi;
    }
    free(hit);
    uint32_t ranks[3];
    for (int part = 0; part < 3; part++) { /* 0: slack words only, 1: point words only, 2: both */
        rref_t R;
        rref_init(&R, (uint32_t)(64U * vw), vw);
        for (uint32_t x = N; x-- > 0U;) {
            memcpy(v, all + (size_t)x * vw, vw * sizeof(uint64_t));
            if (part == 0) v[LW] = v[LW + 1] = 0;
            if (part == 1)
                for (int q = 0; q < LW; q++) v[q] = 0;
            (void)rref_add(&R, v);
        }
        ranks[part] = R.rank;
        rref_drop(&R);
    }
    Lf->rank_cols = ranks[0];
    Lf->rank_points = ranks[1];
    Lf->rank_both = ranks[2];
    Lf->dimB = 1U + (uint32_t)S->L + (uint32_t)(S->L * (S->L - 1) / 2);
    free(all);
    free(v);
}

/* A lift whose syndrome is zero.  Outside the tamper runs it is confirmed on the rows of G_0 and its
 * G_1 label is computed; in a tamper run every such lift counts as harmful. */
static void lift_found(const lift_t *Lf, ltally_t *Y, int kind, const uint32_t *cols, int weight) {
    if (weight < 1 || weight > WMAX) fatal("internal error: lift weight out of range");
    int harmful = 1;
    if (!Lf->tampered) {
        for (uint32_t r = 0; r < Lf->checks; r++) {
            int par = 0;
            for (int a = 0; a < weight; a++) par ^= tbit(Lf->G0 + (size_t)r * Lf->words, cols[a]);
            if (par) fatal("internal error: an accepted lift fails the raw check rows");
        }
        uint32_t label = 0;
        for (uint32_t r = 0; r < Lf->k; r++) {
            int par = 0;
            for (int a = 0; a < weight; a++) par ^= tbit(Lf->G1 + (size_t)r * Lf->words, cols[a]);
            label += (uint32_t)par;
        }
        harmful = label != 0U;
    }
    Y->acc[weight]++;
    Y->harm[weight] += (uint64_t)harmful;
    Y->kind[kind]++;
    uint32_t sorted[WMAX];
    memcpy(sorted, cols, (size_t)weight * sizeof(uint32_t));
    for (int a = 0; a < weight; a++) /* selection sort */
        for (int b = a + 1; b < weight; b++)
            if (sorted[b] < sorted[a]) {
                uint32_t x = sorted[a];
                sorted[a] = sorted[b];
                sorted[b] = x;
            }
    int take = !Y->has_least || (uint32_t)weight < Y->least_w;
    if (!take && (uint32_t)weight == Y->least_w) {
        int c = 0;
        for (int a = 0; a < weight && !c; a++) c = sorted[a] < Y->least[a] ? -1 : (sorted[a] > Y->least[a] ? 1 : 0);
        take = c < 0;
    }
    if (take) {
        Y->has_least = 1;
        Y->least_w = (uint32_t)weight;
        memcpy(Y->least, sorted, (size_t)weight * sizeof(uint32_t));
    }
}

/* Positions from..to-1 of a three-word array that equal (t0, t1, t2); returns how many were compared. */
static inline uint64_t scan_equal(const uint64_t *const a[LW], uint32_t from, uint32_t to, const uint64_t t[LW], uint32_t *hits, uint32_t *nhits) {
    const uint64_t *a0 = a[0], *a1 = a[1], *a2 = a[2];
    uint64_t t0 = t[0], t1 = t[1], t2 = t[2];
    *nhits = 0;
    if (to <= from) return 0;
    for (uint32_t i = from; i < to; i++)
        if (a0[i] == t0 && a1[i] == t1 && a2[i] == t2) {
            if (*nhits < 16U) hits[*nhits] = i;
            (*nhits)++;
        }
    if (*nhits > 16U) fatal("more than 16 equal slack columns in one scan");
    return (uint64_t)(to - from);
}

/* Every lift of weight at most Lf->top of the base word with base columns bc[0..w-1]. */
static void lift_word(const lift_t *Lf, ltally_t *Y, int w, const uint32_t *bc) {
    int slack = Lf->top - w;
    if (w < 1 || slack < 0) fatal("internal error: base word weight %d outside [1, %d]", w, Lf->top);
    if (slack > LIFT_SLACK) fatal("the second stage does not enumerate slack weight %d (a base word of weight %d was found)", slack, w);
    const uint64_t *const P[LW] = {Lf->p[0], Lf->p[1], Lf->p[2]};
    const uint64_t *const CC[LW] = {Lf->cc[0], Lf->cc[1], Lf->cc[2]};
    uint32_t np = Lf->np, nb = Lf->nb, hits[16], nh = 0, cols[WMAX];
    uint64_t tested = 0;
    Y->words[w]++;
    uint32_t named[WMAX];
    for (int a = 0; a < w; a++) named[a] = Lf->point[bc[a]];
    for (int a = 0; a < w; a++) /* selection sort of the points of the word */
        for (int b = a + 1; b < w; b++)
            if (named[b] < named[a]) {
                uint32_t x = named[a];
                named[a] = named[b];
                named[b] = x;
            }
    int first_word = !Y->has_word || (uint32_t)w < Y->word_w;
    if (!first_word && (uint32_t)w == Y->word_w) {
        int c = 0;
        for (int a = 0; a < w && !c; a++) c = named[a] < Y->word[a] ? -1 : (named[a] > Y->word[a] ? 1 : 0);
        first_word = c < 0;
    }
    if (first_word) {
        Y->has_word = 1;
        Y->word_w = (uint32_t)w;
        memcpy(Y->word, named, (size_t)w * sizeof(uint32_t));
    }
    for (uint32_t mask = 0; mask < (1U << w); mask++) {
        uint64_t t[LW] = {0, 0, 0};
        for (int a = 0; a < w; a++) {
            int one = (int)((mask >> a) & 1U);
            for (int q = 0; q < LW; q++) t[q] ^= one ? Lf->c1[q][bc[a]] : Lf->c0[q][bc[a]];
            cols[a] = one ? Lf->col1[bc[a]] : Lf->col0[bc[a]];
        }
        tested++; /* no slack */
        if ((t[0] | t[1] | t[2]) == 0ULL) lift_found(Lf, Y, KIND_NONE, cols, w);
        if (slack < 1) continue;
        tested += scan_equal(P, 0, np, t, hits, &nh); /* one kept copy of P */
        for (uint32_t z = 0; z < nh; z++) {
            cols[w] = Lf->colp[hits[z]];
            lift_found(Lf, Y, KIND_P, cols, w + 1);
        }
        if (slack < 2) continue;
        for (uint32_t i = 0; i < np; i++) { /* two kept copies of P */
            uint64_t u[LW] = {t[0] ^ P[0][i], t[1] ^ P[1][i], t[2] ^ P[2][i]};
            tested += scan_equal(P, i + 1U, np, u, hits, &nh);
            for (uint32_t z = 0; z < nh; z++) {
                cols[w] = Lf->colp[i];
                cols[w + 1] = Lf->colp[hits[z]];
                lift_found(Lf, Y, KIND_PP, cols, w + 2);
            }
        }
        for (uint32_t x = 0; x < nb; x++) { /* one further base point on both copies */
            int used = 0;
            for (int a = 0; a < w; a++) used |= bc[a] == x;
            if (used) continue;
            tested++;
            if (CC[0][x] == t[0] && CC[1][x] == t[1] && CC[2][x] == t[2]) {
                cols[w] = Lf->col0[x];
                cols[w + 1] = Lf->col1[x];
                lift_found(Lf, Y, KIND_K, cols, w + 2);
            }
        }
        if (slack < 3) continue;
        for (uint32_t i = 0; i < np; i++) {
            uint64_t u[LW] = {t[0] ^ P[0][i], t[1] ^ P[1][i], t[2] ^ P[2][i]};
            for (uint32_t j = i + 1U; j < np; j++) { /* three kept copies of P */
                uint64_t v[LW] = {u[0] ^ P[0][j], u[1] ^ P[1][j], u[2] ^ P[2][j]};
                tested += scan_equal(P, j + 1U, np, v, hits, &nh);
                for (uint32_t z = 0; z < nh; z++) {
                    cols[w] = Lf->colp[i];
                    cols[w + 1] = Lf->colp[j];
                    cols[w + 2] = Lf->colp[hits[z]];
                    lift_found(Lf, Y, KIND_PPP, cols, w + 3);
                }
            }
            for (uint32_t x = 0; x < nb; x++) { /* one kept copy of P and one further base point on both copies */
                int used = 0;
                for (int a = 0; a < w; a++) used |= bc[a] == x;
                if (used) continue;
                tested++;
                if (CC[0][x] == u[0] && CC[1][x] == u[1] && CC[2][x] == u[2]) {
                    cols[w] = Lf->colp[i];
                    cols[w + 1] = Lf->col0[x];
                    cols[w + 2] = Lf->col1[x];
                    lift_found(Lf, Y, KIND_PK, cols, w + 3);
                }
            }
        }
    }
    Y->lifts[w] += tested;
}

/* Second stage on a zero-syndrome set of the base code given by mirrored positions.  A set is lifted
 * when it is canonical, that is when its last mirrored position (its first column in the canonical
 * order) is the first column of an orbit. */
static void lift_positions(const hunt_t *H, tally_t *T, int weight, const uint32_t *pos) {
    if (!H->lift) return;
    uint32_t last = pos[0], bc[WMAX];
    for (int a = 1; a < weight; a++)
        if (pos[a] > last) last = pos[a];
    if (!H->is_anchor[last]) {
        if (weight >= 5) fatal("internal error: the anchored search returned a non-canonical set");
        return;
    }
    for (int a = 0; a < weight; a++) bc[a] = H->col_at[pos[a]];
    lift_word(H->lift, &T->lt, weight, bc);
}

static void ltally_add(ltally_t *sum, const ltally_t *part) {
    for (int w = 0; w <= WMAX; w++) {
        sum->words[w] += part->words[w];
        sum->lifts[w] += part->lifts[w];
        sum->acc[w] += part->acc[w];
        sum->harm[w] += part->harm[w];
    }
    for (int q = 0; q < KIND_COUNT; q++) sum->kind[q] += part->kind[q];
    if (part->has_word) {
        int c = !sum->has_word ? -1 : (part->word_w < sum->word_w ? -1 : (part->word_w > sum->word_w ? 1 : 0));
        for (uint32_t a = 0; a < part->word_w && !c; a++) c = part->word[a] < sum->word[a] ? -1 : (part->word[a] > sum->word[a] ? 1 : 0);
        if (c < 0) {
            sum->has_word = 1;
            sum->word_w = part->word_w;
            memcpy(sum->word, part->word, sizeof(sum->word));
        }
    }
    if (!part->has_least) return;
    int take = !sum->has_least || part->least_w < sum->least_w;
    if (!take && part->least_w == sum->least_w) {
        int c = 0;
        for (uint32_t a = 0; a < part->least_w && !c; a++) c = part->least[a] < sum->least[a] ? -1 : (part->least[a] > sum->least[a] ? 1 : 0);
        take = c < 0;
    }
    if (take) {
        sum->has_least = 1;
        sum->least_w = part->least_w;
        memcpy(sum->least, part->least, sizeof(sum->least));
    }
}

/* ------------------------------------------------------------------------------------ weights 1..4 (hash tables) */

typedef struct {
    uint64_t lo, hi;
    uint32_t item, next;
} cell_t;

/* Exact totals of zero-syndrome sets of weight 1..maxw (maxw <= 4) over all columns. */
static void small_weights(const hunt_t *H, int maxw, tally_t *T) {
    uint32_t m = H->m, pos[4];
    for (uint32_t p = 0; p < m; p++)
        if ((H->lo[p] | H->hi[p]) == 0ULL) {
            pos[0] = p;
            note_set(H, T, 1, pos);
            lift_positions(H, T, 1, pos);
        }
    if (maxw < 2) return;
    /* singles: open addressing, equal syndromes chained */
    uint32_t smask = (1U << (bits_for(m) + 1U)) - 1U;
    uint32_t *shead = zalloc((size_t)smask + 1U, sizeof(uint32_t));
    uint32_t *snext = zalloc(m, sizeof(uint32_t));
    for (uint32_t h = 0; h <= smask; h++) shead[h] = NOIDX;
    for (uint32_t p = 0; p < m; p++) {
        uint32_t h = (uint32_t)hash128(H->lo[p], H->hi[p]) & smask;
        while (shead[h] != NOIDX && (H->lo[shead[h]] != H->lo[p] || H->hi[shead[h]] != H->hi[p])) h = (h + 1U) & smask;
        for (uint32_t e = shead[h]; e != NOIDX; e = snext[e]) {
            pos[0] = e;
            pos[1] = p;
            note_set(H, T, 2, pos);
            lift_positions(H, T, 2, pos);
        }
        snext[p] = shead[h];
        shead[h] = p;
    }
    if (maxw >= 3) {
        tally_t raw;
        memset(&raw, 0, sizeof(raw));
        for (uint32_t b = 1; b < m; b++)
            for (uint32_t a = 0; a < b; a++) {
                uint64_t lo = H->lo[a] ^ H->lo[b], hi = H->hi[a] ^ H->hi[b];
                uint32_t h = (uint32_t)hash128(lo, hi) & smask;
                while (shead[h] != NOIDX && (H->lo[shead[h]] != lo || H->hi[shead[h]] != hi)) h = (h + 1U) & smask;
                for (uint32_t e = shead[h]; e != NOIDX; e = snext[e]) {
                    if (e == a || e == b) continue;
                    pos[0] = a;
                    pos[1] = b;
                    pos[2] = e;
                    note_set(H, &raw, 3, pos);
                    if (e > b) lift_positions(H, T, 3, pos); /* met three times; lifted when the single position is the last */
                }
            }
        if (raw.acc[3] % 3U || raw.harm[3] % 3U) fatal("weight-3 split counts are not divisible by 3");
        T->acc[3] = raw.acc[3] / 3U;
        T->harm[3] = raw.harm[3] / 3U;
        T->has[3] = raw.has[3];
        memcpy(T->wit[3], raw.wit[3], sizeof(raw.wit[3]));
    }
    free(shead);
    free(snext);
    if (maxw < 4) return;
    /* pairs: one small table per block (equal sums share a block) */
    uint32_t widest = 0;
    for (uint32_t x = 0; x < H->NB; x++)
        if (H->b_start[x + 1U] - H->b_start[x] > widest) widest = H->b_start[x + 1U] - H->b_start[x];
    uint32_t pmask = (1U << (bits_for((uint64_t)widest + 1U) + 1U)) - 1U;
    uint32_t *head = zalloc((size_t)pmask + 1U, sizeof(uint32_t));
    cell_t *cell = zalloc((size_t)widest + 1U, sizeof(cell_t));
    tally_t raw;
    memset(&raw, 0, sizeof(raw));
    for (uint32_t x = 0; x < H->NB; x++) {
        uint32_t from = H->b_start[x], len = H->b_start[x + 1U] - from;
        if (len < 2U) continue;
        for (uint32_t h = 0; h <= pmask; h++) head[h] = NOIDX;
        for (uint32_t u = 0; u < len; u++) {
            uint32_t a = H->pa[from + u], b = H->pb[from + u];
            uint64_t lo = H->lo[a] ^ H->lo[b], hi = H->hi[a] ^ H->hi[b];
            uint32_t h = (uint32_t)hash128(lo, hi) & pmask;
            while (head[h] != NOIDX && (cell[head[h]].lo != lo || cell[head[h]].hi != hi)) h = (h + 1U) & pmask;
            for (uint32_t e = head[h]; e != NOIDX; e = cell[e].next) {
                uint32_t c = H->pa[cell[e].item], d = H->pb[cell[e].item];
                if (c == a || c == b || d == a || d == b) continue;
                pos[0] = a;
                pos[1] = b;
                pos[2] = c;
                pos[3] = d;
                note_set(H, &raw, 4, pos);
                if (b < c || d < a) lift_positions(H, T, 4, pos); /* of the three pairings, the one with one pair below the other */
            }
            cell[u] = (cell_t){lo, hi, from + u, head[h]};
            head[h] = u;
        }
    }
    free(head);
    free(cell);
    if (raw.acc[4] % 3U || raw.harm[4] % 3U) fatal("weight-4 split counts are not divisible by 3");
    T->acc[4] = raw.acc[4] / 3U;
    T->harm[4] = raw.harm[4] / 3U;
    T->has[4] = raw.has[4];
    memcpy(T->wit[4], raw.wit[4], sizeof(raw.wit[4]));
}

/* ------------------------------------------------------------------------------------ anchored search (Bloom + candidates) */

typedef struct {
    uint64_t lo, hi;
    uint32_t f, anchor, single, pair, qmin, next;
    int weight;
} cand_t;

typedef struct {
    uint64_t lo, hi, ids; /* ids: the t positions, increasing, 16 bits each */
    uint32_t next;
} dup_t;

typedef struct {
    const hunt_t *H;
    atomic_uint *cursor;
    uint8_t *seen;
    uint64_t *bloom, *twice, *cbloom;
    cand_t *cand;
    dup_t *dup;
    uint32_t ncand, cand_cap, ndup, dup_cap, slots_cap, *slot;
    tally_t tally;
    uint64_t table_first, table_second, queries[4], candidates;
    uint32_t passes;
    int failed, finished;
    atomic_uint *tick; /* passes finished by all workers, for --progress */
    int progress;
    double t0;
} hw_t;

#define CBLOOM_MAX_BITS 24U

static inline uint64_t bloom_mask(uint32_t f) { return (1ULL << (f & 63U)) | (1ULL << ((f >> 6) & 63U)); }
static inline uint32_t bloom_word(uint32_t f, uint32_t word_bits) { return f >> (32U - word_bits); }

static void push_candidate(const hunt_t *H, hw_t *W, uint32_t f, int weight, uint32_t anchor, uint32_t single, uint32_t pair) {
    if (W->ncand == W->cand_cap) {
        uint32_t ncap = W->cand_cap ? W->cand_cap * 2U : 4096U;
        cand_t *nc = realloc(W->cand, (size_t)ncap * sizeof(cand_t));
        if (!nc) {
            W->failed = 1;
            return;
        }
        W->cand = nc;
        W->cand_cap = ncap;
    }
    cand_t *c = &W->cand[W->ncand++];
    c->lo = H->lo[anchor];
    c->hi = H->hi[anchor];
    c->qmin = anchor;
    if (single != NOIDX) {
        c->lo ^= H->lo[single];
        c->hi ^= H->hi[single];
        c->qmin = single;
    }
    if (pair != NOIDX) {
        c->lo ^= H->lo[H->pa[pair]] ^ H->lo[H->pb[pair]];
        c->hi ^= H->hi[H->pa[pair]] ^ H->hi[H->pb[pair]];
        c->qmin = H->pa[pair];
    }
    c->f = f;
    c->anchor = anchor;
    c->single = single;
    c->pair = pair;
    c->weight = weight;
    c->next = NOIDX;
}

/* Queries {anchor} (+ single) + pair of block blk with larger position below `below`. */
static inline uint64_t probe_pairs(const hunt_t *H, hw_t *W, uint32_t blk, uint32_t below, uint32_t fbase, int weight, uint32_t anchor, uint32_t single) {
    const uint16_t *pb = H->pb;
    const uint32_t *pf = H->pf;
    const uint64_t *bloom = W->bloom;
    uint32_t from = H->b_start[blk], to = H->b_start[blk + 1U], at = from, wb = H->word_bits;
    for (; at < to && pb[at] < below; at++) {
        uint32_t f = fbase ^ pf[at];
        uint64_t mk = bloom_mask(f);
        if ((bloom[bloom_word(f, wb)] & mk) == mk) push_candidate(H, W, f, weight, anchor, single, at);
    }
    return (uint64_t)(at - from);
}

/* One table set seen in the second enumeration: positions tp[0..t-1], largest position tmax. */
static void match_table_set(const hunt_t *H, hw_t *W, uint32_t slot_mask, const uint32_t *tp, uint32_t tmax) {
    uint64_t lo = 0, hi = 0;
    for (int u = 0; u < H->t; u++) {
        lo ^= H->lo[tp[u]];
        hi ^= H->hi[tp[u]];
    }
    uint32_t h = (uint32_t)hash128(lo, hi) & slot_mask;
    while (W->slot[h] != NOIDX && (W->cand[W->slot[h]].lo != lo || W->cand[W->slot[h]].hi != hi)) h = (h + 1U) & slot_mask;
    for (uint32_t e = W->slot[h]; e != NOIDX; e = W->cand[e].next) {
        const cand_t *c = &W->cand[e];
        if (tmax >= c->qmin) continue; /* not the canonical split */
        uint32_t pos[WMAX];
        int n = 0;
        pos[n++] = c->anchor;
        if (c->single != NOIDX) pos[n++] = c->single;
        if (c->pair != NOIDX) {
            pos[n++] = H->pa[c->pair];
            pos[n++] = H->pb[c->pair];
        }
        for (int u = 0; u < H->t; u++) pos[n++] = tp[u];
        if (n != c->weight) fatal("internal error: weight bookkeeping");
        note_set(H, &W->tally, c->weight, pos);
        lift_positions(H, &W->tally, c->weight, pos);
    }
}

/* A table set whose Bloom bits were all hit at least twice: it may share its syndrome with another
 * table set.  Kept with its full syndrome for the grouping in pair_duplicates. */
static void push_duplicate(const hunt_t *H, hw_t *W, const uint32_t *tp) {
    if (W->ndup == W->dup_cap) {
        uint32_t ncap = W->dup_cap ? W->dup_cap * 2U : 4096U;
        dup_t *nd = realloc(W->dup, (size_t)ncap * sizeof(dup_t));
        if (!nd) {
            W->failed = 1;
            return;
        }
        W->dup = nd;
        W->dup_cap = ncap;
    }
    dup_t *d = &W->dup[W->ndup++];
    d->lo = d->hi = d->ids = 0;
    for (int u = 0; u < H->t; u++) {
        d->lo ^= H->lo[tp[u]];
        d->hi ^= H->hi[tp[u]];
        d->ids |= (uint64_t)tp[u] << (16 * u);
    }
    d->next = NOIDX;
}

static inline void table_item(const hunt_t *H, hw_t *W, int phase, uint32_t f, const uint32_t *tp, uint32_t tmax, uint32_t cbits, uint32_t slot_mask) {
    uint32_t w = bloom_word(f, H->word_bits);
    uint64_t mk = bloom_mask(f);
    if (phase == 0) {
        if (H->self_q >= 0) W->twice[w] |= W->bloom[w] & mk;
        W->bloom[w] |= mk;
        return;
    }
    if (W->ncand) {
        uint32_t ci = (uint32_t)(f * 0x9E3779B1U) >> (32U - cbits);
        if ((W->cbloom[ci >> 6] >> (ci & 63U)) & 1ULL) match_table_set(H, W, slot_mask, tp, tmax);
    }
    if (H->self_q >= 0 && (W->twice[w] & mk) == mk) push_duplicate(H, W, tp);
}

/* Enumerates every t-set of the pass.  phase 0 marks the filters (and counts the sets whose largest
 * position is an anchor); phase 1 looks candidates up and collects possible duplicates. */
static uint64_t sweep_table(const hunt_t *H, hw_t *W, uint32_t pass, int phase, uint32_t cbits, uint32_t slot_mask) {
    const uint16_t *pa = H->pa, *pb = H->pb;
    const uint32_t *pf = H->pf;
    uint32_t m = H->m, tp[4];
    uint64_t count = 0, anchored = 0;
    if (H->t == 2) {
        for (uint32_t at = H->b_start[pass]; at < H->b_start[pass + 1U]; at++) {
            tp[0] = pa[at];
            tp[1] = pb[at];
            table_item(H, W, phase, pf[at], tp, pb[at], cbits, slot_mask);
            anchored += H->is_anchor[pb[at]];
            count++;
        }
    } else if (H->t == 3) {
        for (uint32_t c = 0; c < m; c++) {
            uint32_t blk = pass ^ H->sblock[c], from = H->b_start[blk], to = H->b_start[blk + 1U], at = from, fc = H->sf[c];
            if (c + 2U < m) {
                uint32_t nx = H->b_start[pass ^ H->sblock[c + 2U]];
                __builtin_prefetch(pb + nx);
                __builtin_prefetch(pf + nx);
            }
            tp[2] = c;
            for (; at < to && pb[at] < c; at++) {
                tp[0] = pa[at];
                tp[1] = pb[at];
                table_item(H, W, phase, fc ^ pf[at], tp, c, cbits, slot_mask);
            }
            count += (uint64_t)(at - from);
            if (H->is_anchor[c]) anchored += (uint64_t)(at - from);
        }
    } else {
        for (uint32_t qb = 0; qb < H->NB; qb++) {
            uint32_t blk = pass ^ qb, from = H->b_start[blk], to = H->b_start[blk + 1U];
            if (from == to) continue;
            for (uint32_t up = H->b_start[qb]; up < H->b_start[qb + 1U]; up++) {
                uint32_t c = pa[up], at = from, fu = pf[up];
                tp[2] = c;
                tp[3] = pb[up];
                for (; at < to && pb[at] < c; at++) {
                    tp[0] = pa[at];
                    tp[1] = pb[at];
                    table_item(H, W, phase, fu ^ pf[at], tp, pb[up], cbits, slot_mask);
                }
                count += (uint64_t)(at - from);
                if (H->is_anchor[pb[up]]) anchored += (uint64_t)(at - from);
            }
        }
    }
    if (phase == 0 && H->self_q >= 0) W->queries[H->self_q] += anchored;
    return count;
}

static int grow_slots(hw_t *W, uint32_t sbits) {
    if ((1U << sbits) <= W->slots_cap) return 1;
    uint32_t *ns = realloc(W->slot, ((size_t)1 << sbits) * sizeof(uint32_t));
    if (!ns) return 0;
    W->slot = ns;
    W->slots_cap = 1U << sbits;
    return 1;
}

/* Weight 2t.  In the mirrored order a canonical set of weight 2t is X < Y with |X| = |Y| = t and the
 * largest position of Y an anchor; X and Y are both table sets with the same syndrome.  The possible
 * duplicates collected in the second sweep are grouped by their full syndrome. */
static void pair_duplicates(const hunt_t *H, hw_t *W) {
    if (W->ndup < 2U) return;
    uint32_t sbits = bits_for((uint64_t)W->ndup) + 1U;
    if (sbits < 4U) sbits = 4U;
    if (!grow_slots(W, sbits)) {
        W->failed = 1;
        return;
    }
    uint32_t mask = (1U << sbits) - 1U, sh = 16U * (uint32_t)(H->t - 1);
    for (uint32_t h = 0; h <= mask; h++) W->slot[h] = NOIDX;
    for (uint32_t e = 0; e < W->ndup; e++) {
        dup_t *d = &W->dup[e];
        uint32_t h = (uint32_t)hash128(d->lo, d->hi) & mask;
        while (W->slot[h] != NOIDX && (W->dup[W->slot[h]].lo != d->lo || W->dup[W->slot[h]].hi != d->hi)) h = (h + 1U) & mask;
        for (uint32_t o = W->slot[h]; o != NOIDX; o = W->dup[o].next) {
            for (int turn = 0; turn < 2; turn++) {
                uint64_t x = turn ? d->ids : W->dup[o].ids, y = turn ? W->dup[o].ids : d->ids;
                uint32_t xmax = (uint32_t)((x >> sh) & 0xFFFFU), ymin = (uint32_t)(y & 0xFFFFU), ymax = (uint32_t)((y >> sh) & 0xFFFFU);
                if (xmax >= ymin || !H->is_anchor[ymax]) continue;
                uint32_t pos[WMAX];
                for (int u = 0; u < H->t; u++) {
                    pos[u] = (uint32_t)((y >> (16 * u)) & 0xFFFFU);
                    pos[H->t + u] = (uint32_t)((x >> (16 * u)) & 0xFFFFU);
                }
                note_set(H, &W->tally, 2 * H->t, pos);
                lift_positions(H, &W->tally, 2 * H->t, pos);
            }
        }
        d->next = W->slot[h];
        W->slot[h] = e;
    }
}

static void run_pass(const hunt_t *H, hw_t *W, uint32_t pass) {
    uint32_t wb = H->word_bits;
    int t = H->t, self = H->self_q >= 0;
    memset(W->bloom, 0, ((size_t)1 << wb) * sizeof(uint64_t));
    if (self) memset(W->twice, 0, ((size_t)1 << wb) * sizeof(uint64_t));
    uint64_t first = sweep_table(H, W, pass, 0, 0U, 0U);
    W->table_first += first;

    /* Queries with |Q| < t - 1 (|Q| = t - 1 is the duplicate search). */
    W->ncand = 0;
    for (uint32_t ai = 0; ai < H->n_anchor && !W->failed; ai++) {
        uint32_t an = H->anchor[ai], tgt = pass ^ H->sblock[an], fa = H->sf[an];
        if (H->q_min <= 0 && H->q_max >= 0 && tgt == 0U) {
            W->queries[0]++;
            uint64_t mk = bloom_mask(fa);
            if ((W->bloom[bloom_word(fa, wb)] & mk) == mk) push_candidate(H, W, fa, 1 + t, an, NOIDX, NOIDX);
        }
        if (H->q_min <= 1 && H->q_max >= 1 && H->self_q != 1)
            for (uint32_t u = H->s_start[tgt]; u < H->s_start[tgt + 1U]; u++) {
                uint32_t k = H->s_list[u];
                if (k >= an) continue;
                W->queries[1]++;
                uint32_t f = fa ^ H->sf[k];
                uint64_t mk = bloom_mask(f);
                if ((W->bloom[bloom_word(f, wb)] & mk) == mk) push_candidate(H, W, f, 2 + t, an, k, NOIDX);
            }
        if (H->q_min <= 2 && H->q_max >= 2 && H->self_q != 2) W->queries[2] += probe_pairs(H, W, tgt, an, fa, 3 + t, an, NOIDX);
        if (H->q_min <= 3 && H->q_max >= 3 && H->self_q != 3)
            for (uint32_t c = 0; c < an; c++) {
                if (c + 3U < an) {
                    uint32_t nx = H->b_start[tgt ^ H->sblock[c + 3U]];
                    __builtin_prefetch(H->pb + nx);
                    __builtin_prefetch(H->pf + nx);
                }
                W->queries[3] += probe_pairs(H, W, tgt ^ H->sblock[c], c, fa ^ H->sf[c], 4 + t, an, c);
            }
    }
    if (W->failed) return;
    W->candidates += (uint64_t)W->ncand;
    if (W->ncand == 0U && !self) {
        W->table_second += first; /* nothing to match: the second sweep is vacuous */
        return;
    }
    uint32_t slot_mask = 0, cbits = 10U;
    if (W->ncand) {
        uint32_t sbits = bits_for((uint64_t)W->ncand) + 1U;
        if (sbits < 4U) sbits = 4U;
        if (!grow_slots(W, sbits)) {
            W->failed = 1;
            return;
        }
        slot_mask = (1U << sbits) - 1U;
        for (uint32_t h = 0; h <= slot_mask; h++) W->slot[h] = NOIDX;
        cbits = bits_for((uint64_t)W->ncand) + 7U;
        if (cbits < 10U) cbits = 10U;
        if (cbits > CBLOOM_MAX_BITS) cbits = CBLOOM_MAX_BITS;
        memset(W->cbloom, 0, ((size_t)1 << (cbits - 6U)) * sizeof(uint64_t));
        for (uint32_t e = 0; e < W->ncand; e++) {
            cand_t *c = &W->cand[e];
            uint32_t h = (uint32_t)hash128(c->lo, c->hi) & slot_mask;
            while (W->slot[h] != NOIDX && (W->cand[W->slot[h]].lo != c->lo || W->cand[W->slot[h]].hi != c->hi)) h = (h + 1U) & slot_mask;
            c->next = W->slot[h];
            W->slot[h] = e;
            uint32_t ci = (uint32_t)(c->f * 0x9E3779B1U) >> (32U - cbits);
            W->cbloom[ci >> 6] |= 1ULL << (ci & 63U);
        }
    }
    W->ndup = 0;
    uint64_t second = sweep_table(H, W, pass, 1, cbits, slot_mask);
    if (second != first || W->failed) {
        W->failed = 1;
        return;
    }
    W->table_second += second;
    if (self) pair_duplicates(H, W);
}

static void *hash_pass_worker(void *arg) {
    hw_t *W = (hw_t *)arg;
    const hunt_t *H = W->H;
    W->bloom = malloc(((size_t)1 << H->word_bits) * sizeof(uint64_t));
    W->twice = malloc(((size_t)1 << H->word_bits) * sizeof(uint64_t));
    W->cbloom = malloc(((size_t)1 << (CBLOOM_MAX_BITS - 6U)) * sizeof(uint64_t));
    if (!W->bloom || !W->twice || !W->cbloom) W->failed = 1;
    while (!W->failed) {
        uint32_t pass = atomic_fetch_add(W->cursor, 1U);
        if (pass >= H->NB) break;
        run_pass(H, W, pass);
        if (W->failed) break;
        W->seen[pass]++;
        W->passes++;
        uint32_t d = atomic_fetch_add(W->tick, 1U) + 1U, step = H->NB >= 20U ? H->NB / 20U : 1U;
        if (W->progress && (d % step == 0U || d == H->NB)) fprintf(stderr, "progress: %u of %u passes after %.0f s\n", d, H->NB, wall() - W->t0);
    }
    free(W->bloom);
    free(W->twice);
    free(W->cbloom);
    free(W->cand);
    free(W->dup);
    free(W->slot);
    if (!W->failed) W->finished = 1;
    return NULL;
}

typedef struct {
    int ran, t;
    uint32_t pass_bits, filter_bits;
    uint64_t table_items, table_expected, queries[4], queries_expected[4], candidates;
    double sec;
} hunt_stats_t;

static void anchored_hunt(hunt_t *H, int maxw, int nt, uint32_t pass_bits_opt, uint32_t filter_bits_opt, int progress, tally_t *T, hunt_stats_t *St) {
    double t0 = wall();
    memset(St, 0, sizeof(*St));
    uint32_t m = H->m;
    int t = maxw >= 8 ? 4 : (maxw >= 6 ? 3 : 2);
    if (m < (uint32_t)t + 2U) fatal("too few columns for the anchored search");
    H->t = t;
    H->q_min = 4 - t;
    H->q_max = maxw - 1 - t;
    H->self_q = (H->q_min <= t - 1 && t - 1 <= H->q_max) ? t - 1 : -1;
    uint64_t total = choose_u64(m, (unsigned)t), pairs = (uint64_t)m * (uint64_t)(m - 1U) / 2U;
    unsigned tb = bits_for(total), pbits = bits_for(pairs + 1U);
    uint32_t B = tb > 19U ? tb - 19U : 1U, cap = pbits > 6U ? pbits - 6U : 1U;
    if (B > cap) B = cap;
    if (B > 20U) B = 20U;
    if (pass_bits_opt) B = pass_bits_opt;
    if (B < 1U || B > 24U) fatal("pass bits out of range");
    uint32_t fbits = bits_for((total >> B) + 1U) + 5U;
    if (fbits < 12U) fbits = 12U;
    if (fbits > 26U) fbits = 26U;
    if (filter_bits_opt) fbits = filter_bits_opt;
    if (fbits < 7U || fbits > 26U) fatal("filter bits out of range");
    H->word_bits = fbits - 6U;
    blocks_drop(H);
    blocks_make(H, B);

    uint8_t *seen = zalloc(H->NB, 1);
    atomic_uint cursor, tick;
    atomic_init(&cursor, 0U);
    atomic_init(&tick, 0U);
    hw_t *work = zalloc((size_t)nt, sizeof(hw_t));
    for (int i = 0; i < nt; i++) {
        work[i].H = H;
        work[i].cursor = &cursor;
        work[i].seen = seen;
        work[i].tick = &tick;
        work[i].progress = progress;
        work[i].t0 = t0;
    }
    if (spawn_join(hash_pass_worker, work, sizeof(hw_t), nt, "hash_pass_worker")) fatal("search workers failed");
    uint32_t passes = 0;
    uint64_t second = 0;
    for (int i = 0; i < nt; i++) {
        if (work[i].failed || !work[i].finished) fatal("hash_pass_worker[%d] did not complete", i);
        passes += work[i].passes;
        St->table_items += work[i].table_first;
        second += work[i].table_second;
        St->candidates += work[i].candidates;
        for (int q = 0; q < 4; q++) St->queries[q] += work[i].queries[q];
        for (int w = 5; w <= maxw; w++) {
            T->acc[w] += work[i].tally.acc[w];
            T->harm[w] += work[i].tally.harm[w];
            if (!T->has[w] && work[i].tally.has[w]) {
                T->has[w] = 1;
                memcpy(T->wit[w], work[i].tally.wit[w], sizeof(T->wit[w]));
            }
        }
        ltally_add(&T->lt, &work[i].tally.lt);
    }
    for (uint32_t p = 0; p < H->NB; p++)
        if (seen[p] != 1U) fatal("pass %u was processed %u times", p, (unsigned)seen[p]);
    if (passes != H->NB) fatal("pass accounting failed (%u of %u)", passes, H->NB);
    St->table_expected = total;
    for (uint32_t ai = 0; ai < H->n_anchor; ai++)
        for (int q = 0; q < 4; q++)
            if (q >= H->q_min && q <= H->q_max) St->queries_expected[q] += choose_u64(H->anchor[ai], (unsigned)q);
    if (St->table_items != total || second != total)
        fatal("table enumeration incomplete (%" PRIu64 " and %" PRIu64 " of %" PRIu64 ")", St->table_items, second, total);
    for (int q = 0; q < 4; q++)
        if (St->queries[q] != St->queries_expected[q])
            fatal("query enumeration incomplete for |Q|=%d (%" PRIu64 " of %" PRIu64 ")", q, St->queries[q], St->queries_expected[q]);
    St->ran = 1;
    St->t = t;
    St->pass_bits = B;
    St->filter_bits = fbits;
    St->sec = wall() - t0;
    free(work);
    free(seen);
}

/* ------------------------------------------------------------------------------------ explicit witness */

typedef struct {
    int ok;
    uint32_t weight, label_weight, cols[64];
} wit_t;

static void check_witness(const spec_t *S, const fac_t *F, wit_t *Wt) {
    memset(Wt, 0, sizeof(*Wt));
    uint32_t cnt = 0;
    for (uint32_t i = 0; i < S->nf; i++) {
        uint32_t x = S->F[i], where = NOIDX;
        int twice = 0;
        for (uint32_t p = 0; p < S->np; p++)
            if (S->P[p] == x) where = p;
        for (uint32_t q = 0; q < S->nq; q++) twice |= S->Q[q] == x;
        int32_t c;
        if (S->family == FAMILY_UUV) {
            if (twice) continue;
            if (where == NOIDX) return;
            c = F->col_of[(S->copy[where] ? 0U : F->N) + x];
        } else {
            if (where != NOIDX) continue;
            c = F->col_of[x];
        }
        if (c < 0) return;
        Wt->cols[cnt++] = (uint32_t)c;
    }
    if (cnt == 0U) return;
    uint64_t *e = zalloc(F->words, sizeof(uint64_t));
    for (uint32_t a = 0; a < cnt; a++) sbit(e, Wt->cols[a]);
    int clean = 1;
    for (uint32_t r = 0; r < F->checks && clean; r++) {
        uint64_t par = 0;
        for (size_t w = 0; w < F->words; w++) par ^= e[w] & F->G0[(size_t)r * F->words + w];
        if (__builtin_parityll(par)) clean = 0;
    }
    uint32_t lw = 0;
    for (uint32_t r = 0; r < F->k; r++) {
        uint64_t par = 0;
        for (size_t w = 0; w < F->words; w++) par ^= e[w] & F->G1[(size_t)r * F->words + w];
        lw += (uint32_t)__builtin_parityll(par);
    }
    free(e);
    if (!clean || lw == 0U) return;
    Wt->ok = 1;
    Wt->weight = cnt;
    Wt->label_weight = lw;
}

/* ------------------------------------------------------------------------------------ main */

static void put_list(FILE *out, const uint32_t *a, uint32_t n) {
    fputc('[', out);
    for (uint32_t i = 0; i < n; i++) fprintf(out, i ? ", %u" : "%u", a[i]);
    fputc(']', out);
}

static void put_list64(FILE *out, const uint64_t *a, uint32_t n) {
    fputc('[', out);
    for (uint32_t i = 0; i < n; i++) fprintf(out, "%s%" PRIu64, i ? ", " : "", a[i]);
    fputc(']', out);
}

static const char *tf(int v) { return v ? "true" : "false"; }

int main(int argc, char **argv) {
    const char *path = NULL, *out_path = NULL, *mode = "direct";
    int maxw = 4, nt = 3, want_moments = 0, count_all = 0, progress = 0, tw4 = 0, tw7 = 0, tw8 = 0;
    const char *slack_kind = "none";
    uint32_t pass_bits_opt = 0, filter_bits_opt = 0;
    for (int i = 1; i < argc; i++) {
        const char *a = argv[i];
        int more = i + 1 < argc;
        if (!strcmp(a, "--design") && more) path = argv[++i];
        else if (!strcmp(a, "--json-out") && more) out_path = argv[++i];
        else if (!strcmp(a, "--mode") && more) mode = argv[++i];
        else if (!strcmp(a, "--max-weight") && more) maxw = atoi(argv[++i]);
        else if (!strcmp(a, "--threads") && more) nt = atoi(argv[++i]);
        else if (!strcmp(a, "--pass-bits") && more) pass_bits_opt = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (!strcmp(a, "--filter-bits") && more) filter_bits_opt = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (!strcmp(a, "--check-moments")) want_moments = 1;
        else if (!strcmp(a, "--count-all")) count_all = 1;
        else if (!strcmp(a, "--progress")) progress = 1;
        else if (!strcmp(a, "--tamper-w4")) tw4 = 1;
        else if (!strcmp(a, "--tamper-w7")) tw7 = 1;
        else if (!strcmp(a, "--tamper-w8")) tw8 = 1;
        else if (!strcmp(a, "--tamper-slack") && more) slack_kind = argv[++i];
        else fatal("unknown argument %s", a);
    }
    int base = !strcmp(mode, "two-stage");
    if (!path || (!base && strcmp(mode, "direct"))) fatal("usage: --design FILE [--mode direct|two-stage] [--max-weight W] [--threads T]");
    if (nt < 1 || nt > THREADS_MAX) fatal("threads must be in [1, %d]", THREADS_MAX);
    if (maxw < 1 || maxw > (base ? 7 : 8)) fatal("max-weight must be in [1, %d] in %s mode", base ? 7 : 8, mode);
    if (tw4 + tw7 + tw8 > 1) fatal("at most one tamper option");
    if (base && tw8) fatal("--tamper-w8 is a direct-mode option");
    /* Slack part of an injected fault: kept copies of the first points of points_P, and one base point on both copies. */
    static const struct {
        const char *name;
        int from_p, from_k;
    } kinds[] = {{"none", 0, 0}, {"P", 1, 0}, {"PP", 2, 0}, {"K", 0, 1}, {"PPP", 3, 0}, {"PK", 1, 1}};
    int add_p = -1, add_k = 0;
    for (size_t q = 0; q < sizeof(kinds) / sizeof(kinds[0]); q++)
        if (!strcmp(slack_kind, kinds[q].name)) {
            add_p = kinds[q].from_p;
            add_k = kinds[q].from_k;
        }
    if (add_p < 0) fatal("--tamper-slack must be one of none, P, PP, K, PPP, PK");
    if ((add_p || add_k) && !(base && (tw4 || tw7))) fatal("--tamper-slack needs two-stage mode and --tamper-w4 or --tamper-w7");

    double t_start = wall();
    spec_t S;
    read_spec(path, &S);
    if (base && (S.family != FAMILY_UUV || S.s != 0)) fatal("two-stage mode needs the uuv_rm2 family with s = 0");

    double tb = wall();
    fac_t F;
    make_factory(&S, &F);
    basecode_t Bc;
    memset(&Bc, 0, sizeof(Bc));
    if (base) make_base(&S, &Bc);
    double build_sec = wall() - tb;

    double ta = wall();
    uint32_t allrows = F.k + F.checks;
    uint64_t *stack = zalloc((size_t)allrows * F.words, sizeof(uint64_t));
    memcpy(stack, F.G1, (size_t)F.k * F.words * sizeof(uint64_t));
    memcpy(stack + (size_t)F.k * F.words, F.G0, (size_t)F.checks * F.words * sizeof(uint64_t));
    sym_t YF, YB;
    memset(&YB, 0, sizeof(YB));
    {
        const uint64_t *mats[2] = {F.G0, stack};
        uint32_t mrows[2] = {F.checks, allrows};
        sym_verify(&S, F.N, F.kept, F.n, F.col_of, mats, mrows, 2, F.words, &YF);
    }
    if (base) {
        const uint64_t *mats[1] = {Bc.H};
        uint32_t mrows[1] = {Bc.delta};
        sym_verify(&S, F.N, Bc.pts, Bc.nb, Bc.col_of_pt, mats, mrows, 1, Bc.words, &YB);
    }
    free(stack);
    double aut_sec = wall() - ta;

    mom_t Mo;
    memset(&Mo, 0, sizeof(Mo));
    if (want_moments) check_moments_all(&F, nt, &Mo);

    dual_t Dd;
    memset(&Dd, 0, sizeof(Dd));
    uint32_t folded = 0;
    if (base) {
        check_dual_distance(&S, &Dd);
        rref_t R0;
        rref_init(&R0, F.checks, F.words);
        uint64_t *v = zalloc(F.words, sizeof(uint64_t)), *scratch = zalloc(F.words, sizeof(uint64_t));
        for (uint32_t r = 0; r < F.checks; r++) {
            memcpy(v, F.G0 + (size_t)r * F.words, F.words * sizeof(uint64_t));
            if (!rref_add(&R0, v)) fatal("G0 is rank deficient");
        }
        for (uint32_t t = 0; t < Bc.delta; t++) {
            memset(v, 0, F.words * sizeof(uint64_t));
            for (uint32_t j = 0; j < Bc.nb; j++) {
                if (!tbit(Bc.H + (size_t)t * Bc.words, j)) continue;
                int32_t c0 = F.col_of[Bc.pts[j]], c1 = F.col_of[F.N + Bc.pts[j]];
                if (c0 < 0 || c1 < 0) fatal("a base point has a punctured copy");
                sbit(v, (size_t)c0);
                sbit(v, (size_t)c1);
            }
            if (!rref_has(&R0, v, scratch)) fatal("a folded base check (h | h) is not in the row space of G0");
            folded++;
        }
        free(v);
        free(scratch);
        rref_drop(&R0);
    }

    const sym_t *YS = base ? &YB : &YF;
    uint32_t m = base ? Bc.nb : F.n, bits = base ? Bc.delta : F.checks;
    if (bits > 128U) fatal("%u check bits exceed the 128-bit syndrome of %s mode", bits, mode);
    if (m > 65535U) fatal("too many search columns");
    const uint64_t *checkrows = base ? Bc.H : F.G0;
    size_t cwords = base ? Bc.words : F.words;
    s128 *syn = zalloc(m, sizeof(s128));
    for (uint32_t j = 0; j < m; j++)
        for (uint32_t c = 0; c < bits; c++)
            if (tbit(checkrows + (size_t)c * cwords, j)) {
                if (c < 64U) syn[j].lo |= 1ULL << c;
                else syn[j].hi |= 1ULL << (c - 64U);
            }
    recombine(syn, m, bits, 0x68617368706173ULL);
    size_t lw = ((size_t)F.k + 63U) / 64U;
    uint64_t *label = NULL;
    if (!base) {
        label = zalloc((size_t)m * lw, sizeof(uint64_t));
        for (uint32_t j = 0; j < m; j++)
            for (uint32_t i = 0; i < F.k; i++)
                if (tbit(F.G1 + (size_t)i * F.words, j)) sbit(label + (size_t)j * lw, i);
    }
    int tw = tw4 ? 4 : (tw7 ? 7 : (tw8 ? 8 : 0));
    if (tw > maxw) fatal("the tamper weight exceeds --max-weight");
    /* Tamper runs.  Direct mode and stage 1: the syndrome of the column at position word - 1 of the canonical
     * order becomes the sum of the syndromes at positions 0 to word - 2 (word = tw in direct mode).
     * Two-stage mode: the injected fault of weight tw is a base word of weight word = tw - (slack weight) on
     * positions 0 to word - 1 plus the slack columns named by --tamper-slack: the kept copies of the first
     * points of points_P and both copies of the base point at position word.  Both factory columns over the
     * base point at position word - 1 get the sum of the corresponding syndromes over positions 0 to word - 2
     * plus the syndromes of those slack columns, so that the word with every point on copy 0, and with every
     * point on copy 1, has zero syndrome exactly with those slack columns. */
    int word = tw - add_p - 2 * add_k;
    if (tw && word < 1) fatal("the tamper weight is too small for the selected slack");
    lift_t Lf;
    memset(&Lf, 0, sizeof(Lf));
    double tl2 = wall();
    if (base) {
        lift_make(&S, &F, &Bc, maxw, &Lf);
        lift_check_slack(&S, &Bc, &Lf);
        if (tw) {
            if (m < (uint32_t)word + 1U || Lf.np < 3U) fatal("too few columns to tamper");
            uint32_t last = YS->order_col[word - 1], extra = YS->order_col[word];
            for (int q = 0; q < LW; q++) {
                uint64_t s0 = 0, s1 = 0, slack = 0;
                for (int a = 0; a + 1 < word; a++) {
                    s0 ^= Lf.c0[q][YS->order_col[a]];
                    s1 ^= Lf.c1[q][YS->order_col[a]];
                }
                for (int i = 0; i < add_p; i++) slack ^= Lf.p[q][i];
                if (add_k) slack ^= Lf.cc[q][extra];
                Lf.c0[q][last] = s0 ^ slack;
                Lf.c1[q][last] = s1 ^ slack;
                Lf.cc[q][last] = s0 ^ s1;
            }
            Lf.tampered = 1;
        }
    }
    double lift_sec = wall() - tl2;
    if (tw) {
        if (m < (uint32_t)word) fatal("too few columns to tamper");
        uint32_t last = YS->order_col[word - 1];
        s128 x = {0, 0};
        for (int a = 0; a + 1 < word; a++) {
            x.lo ^= syn[YS->order_col[a]].lo;
            x.hi ^= syn[YS->order_col[a]].hi;
        }
        syn[last] = x;
        if (label) {
            uint64_t any = 0;
            for (size_t w = 0; w < lw; w++) {
                uint64_t y = 0;
                for (int a = 0; a < tw; a++) y ^= label[(size_t)YS->order_col[a] * lw + w];
                any |= y;
            }
            if (!any) label[(size_t)last * lw] ^= 1ULL;
        }
    }

    hunt_t H;
    memset(&H, 0, sizeof(H));
    H.m = m;
    H.bits = bits;
    H.label = label;
    H.label_words = lw;
    H.tampered = tw != 0;
    H.raw = checkrows;
    H.raw_rows = bits;
    H.raw_words = cwords;
    H.lift = base ? &Lf : NULL;
    H.col_at = zalloc(m, sizeof(uint32_t));
    H.lo = zalloc(m, sizeof(uint64_t));
    H.hi = zalloc(m, sizeof(uint64_t));
    H.sf = zalloc(m, sizeof(uint32_t));
    for (uint32_t p = 0; p < m; p++) { /* mirrored position p holds the column at canonical position m - 1 - p */
        uint32_t c = YS->order_col[m - 1U - p];
        H.col_at[p] = c;
        H.lo[p] = syn[c].lo;
        H.hi[p] = syn[c].hi;
        H.sf[p] = (uint32_t)syn[c].lo;
    }
    free(syn);
    H.n_anchor = YS->orbits;
    H.anchor = zalloc(YS->orbits, sizeof(uint32_t));
    H.is_anchor = zalloc(m, 1);
    H.self_q = -1;
    for (uint32_t o = 0; o < YS->orbits; o++) {
        H.anchor[o] = m - 1U - YS->first_pos[o];
        H.is_anchor[H.anchor[o]] = 1;
    }

    tally_t T;
    memset(&T, 0, sizeof(T));
    double tl = wall();
    {
        unsigned pbits = bits_for((uint64_t)m * (uint64_t)(m - 1U) / 2U + 1U);
        uint32_t blow = pbits > 8U ? pbits - 8U : 1U;
        if (blow > 20U) blow = 20U;
        blocks_make(&H, blow);
        small_weights(&H, maxw < 4 ? maxw : 4, &T);
    }
    double low_sec = wall() - tl;
    int searched = maxw < 4 ? maxw : 4;
    hunt_stats_t St;
    memset(&St, 0, sizeof(St));
    /* Two-stage mode always searches every weight: a light base word decides nothing by itself. */
    if (maxw >= 5 && (count_all || base || !(T.harm[1] || T.harm[2] || T.harm[3] || T.harm[4]))) {
        anchored_hunt(&H, maxw, nt, pass_bits_opt, filter_bits_opt, progress, &T, &St);
        searched = maxw;
    }
    blocks_drop(&H);

    wit_t Wt;
    memset(&Wt, 0, sizeof(Wt));
    if (!tw) check_witness(&S, &F, &Wt);

    int slack_same = base && Lf.rank_points == Lf.dimB && Lf.rank_cols == Lf.dimB && Lf.rank_both == Lf.dimB;
    int hyp = base ? (Bc.rank == S.np && S.nq == 0U && Dd.distance == 8U && folded == Bc.delta && slack_same) : 1;
    const ltally_t *Y = &T.lt;
    int lift_clean[WMAX + 3]; /* lift_clean[j]: no accepted lift of weight below j among the weights examined */
    lift_clean[1] = 1;
    for (int w = 1; w <= WMAX + 1; w++) lift_clean[w + 1] = lift_clean[w] && w <= searched && w <= WMAX && Y->acc[w] == 0;
    if (base) {
        if (searched != maxw) fatal("internal error: stage 1 stopped below the requested weight");
        for (int w = 1; w <= maxw; w++) { /* comparisons made against the number of lifts that exist */
            int slack = maxw - w;
            uint64_t np = S.np, rest = (uint64_t)Bc.nb - (uint64_t)w, each = 1;
            if (slack >= 1) each += np;
            if (slack >= 2) each += choose_u64(np, 2) + rest;
            if (slack >= 3) each += choose_u64(np, 3) + np * rest;
            if (Y->words[w] && slack > LIFT_SLACK) fatal("internal error: a base word beyond the slack limit was lifted");
            if (Y->lifts[w] != (Y->words[w] * each) << w) fatal("second-stage enumeration incomplete at base weight %d", w);
            if (w >= 5 && Y->words[w] != T.acc[w]) fatal("the second stage did not lift every canonical base word of weight %d", w);
            if (w <= 4 && (Y->words[w] > T.acc[w] || (T.acc[w] && !Y->words[w]))) fatal("second-stage word accounting failed at base weight %d", w);
        }
    }
    int clean[WMAX + 3];
    clean[1] = 1;
    for (int w = 1; w <= WMAX + 1; w++) clean[w + 1] = clean[w] && w <= searched && w <= WMAX && T.harm[w] == 0;

    double total_sec = wall() - t_start;
    FILE *out = out_path ? fopen(out_path, "wb") : stdout;
    if (!out) fatal("cannot open %s for writing", out_path);
    fprintf(out, "{\n  \"schema\": \"msd_phase9_engine_result_v1\",\n  \"engine\": \"%s\",\n  \"algorithm\": \"%s\",\n", ENGINE_NAME, ENGINE_ALGO);
    fprintf(out, "  \"family\": \"%s\",\n  \"mode\": \"%s\",\n", S.family == FAMILY_UUV ? "uuv_rm2" : "punctured_rm", mode);
    fprintf(out, "  \"L\": %d,\n  \"r\": %d,\n  \"s\": %d,\n  \"n\": %u,\n  \"k\": %u,\n  \"r_chk\": %u,\n  \"n_parent\": %u,\n", S.L, S.r, S.s, F.n, F.k, F.checks, F.coords);
    fprintf(out, "  \"dim_A\": %u,\n  \"dim_B\": %u,\n  \"G1_identity_and_G0_zero_on_punctures\": true,\n", F.dimA, F.dimB);
    fprintf(out, "  \"aut_declared\": %s,\n  \"aut_group_verified\": %s,\n  \"aut_field_bits\": %d,\n", tf(S.has_aut), tf(YF.verified), S.has_aut ? S.field_bits : 0);
    fprintf(out, "  \"aut_group_order\": %u,\n  \"max_kept_orbit_size\": %u,\n  \"aut_kept_orbits\": %u,\n", YF.order, YF.largest, YF.orbits);
    if (base) {
        fprintf(out, "  \"base\": {\n    \"n_base\": %u,\n    \"delta\": %u,\n    \"n_P\": %u,\n    \"rank_A_on_P\": %u,\n", Bc.nb, Bc.delta, S.np, Bc.rank);
        fprintf(out, "    \"hyp_rank_A_on_P_full\": %s,\n    \"double_punctures\": %u,\n    \"hyp_no_double_punctures\": %s,\n", tf(Bc.rank == S.np), S.nq, tf(S.nq == 0U));
        fprintf(out, "    \"fold_rows_checked\": %u,\n    \"fold_rows_in_G0_rowspace\": %s,\n", folded, tf(folded == Bc.delta));
        fprintf(out, "    \"bperp_dim_B\": %u,\n    \"bperp_points\": %u,\n    \"bperp_generators_verified\": %u,\n", Dd.dimB, Dd.points, Dd.gens);
        fprintf(out, "    \"bperp_orbit_chain\": [%u, %u, %u, %u],\n", Dd.chain[0], Dd.chain[1], Dd.chain[2], Dd.chain[3]);
        fprintf(out, "    \"bperp_lookups\": %" PRIu64 ",\n    \"bperp_zero_sum_sets_weight_le_7\": %" PRIu64 ",\n", Dd.lookups, Dd.found);
        fprintf(out, "    \"bperp_weight8_flat_verified\": %s,\n    \"bperp_distance\": %u,\n", tf(Dd.flat8), Dd.distance);
        fprintf(out, "    \"aut_group_verified\": %s,\n    \"aut_group_order\": %u,\n    \"max_orbit_size\": %u,\n    \"orbits\": %u,\n", tf(YB.verified), YB.order,
                YB.largest, YB.orbits);
        fprintf(out, "    \"slack_rank_RM2_points\": %u,\n    \"slack_rank_columns\": %u,\n    \"slack_rank_joint\": %u,\n", Lf.rank_points, Lf.rank_cols, Lf.rank_both);
        fprintf(out, "    \"slack_columns_equivalent_to_RM2_points\": %s,\n", tf(slack_same));
        fprintf(out, "    \"hypotheses_verified\": %s\n  },\n", tf(hyp));
    } else {
        fprintf(out, "  \"base\": null,\n");
    }
    fprintf(out, "  \"search\": {\n    \"code\": \"%s\",\n    \"columns\": %u,\n    \"syndrome_bits\": %u,\n", base ? "base_code_D" : "factory", m, bits);
    fprintf(out, "    \"orbit_reduced\": %s,\n    \"anchors\": %u,\n    \"max_weight_requested\": %d,\n    \"weights_searched_max\": %d,\n", tf(YS->verified), YS->orbits,
            maxw, searched);
    fprintf(out, "    \"counts_w1_to_w4\": \"all zero-syndrome sets\",\n    \"counts_w5_up\": \"canonical zero-syndrome sets\",\n");
    fprintf(out, "    \"anchored_ran\": %s,\n    \"table_set_size\": %d,\n    \"pass_bits\": %u,\n    \"filter_bits\": %u,\n", tf(St.ran), St.t, St.pass_bits, St.filter_bits);
    fprintf(out, "    \"table_items\": %" PRIu64 ",\n    \"table_items_expected\": %" PRIu64 ",\n", St.table_items, St.table_expected);
    fprintf(out, "    \"queries\": [%" PRIu64 ", %" PRIu64 ", %" PRIu64 ", %" PRIu64 "],\n", St.queries[0], St.queries[1], St.queries[2], St.queries[3]);
    fprintf(out, "    \"queries_expected\": [%" PRIu64 ", %" PRIu64 ", %" PRIu64 ", %" PRIu64 "]\n  },\n", St.queries_expected[0], St.queries_expected[1],
            St.queries_expected[2], St.queries_expected[3]);
    fprintf(out, "  \"tamper_w4\": %s,\n  \"tamper_w7\": %s,\n  \"tamper_w8\": %s,\n", tf(tw4), tf(tw7), tf(tw8));
    fprintf(out, "  \"tamper_slack\": \"%s\",\n  \"tamper_base_weight\": %d,\n", slack_kind, tw ? word : 0);
    if (base) {
        fprintf(out, "  \"base_words\": [");
        for (int w = 1; w <= 7; w++) fprintf(out, "%s%" PRIu64, w > 1 ? ", " : "", w <= searched ? T.acc[w] : 0);
        fprintf(out, "],\n  \"stage2\": {\n    \"max_total_weight\": %d,\n    \"max_slack_weight\": %d,\n    \"syndrome_bits\": %u,\n", maxw, LIFT_SLACK, Lf.bits);
        fprintf(out, "    \"kept_copies_of_P\": %u,\n    \"base_points\": %u,\n", Lf.np, Lf.nb);
        fprintf(out, "    \"lift_accounting\": \"comparisons made in the enumeration loops\",\n");
        fprintf(out, "    \"canonical_words\": ");
        put_list64(out, Y->words + 1, 7);
        fprintf(out, ",\n    \"lifts\": ");
        put_list64(out, Y->lifts + 1, 7);
        fprintf(out, ",\n    \"accepted\": ");
        put_list64(out, Y->acc + 1, 7);
        fprintf(out, ",\n    \"harmful\": ");
        put_list64(out, Y->harm + 1, 7);
        fprintf(out, ",\n    \"accepted_by_slack\": {\"none\": %" PRIu64 ", \"one_P\": %" PRIu64 ", \"two_P\": %" PRIu64 ", \"pair_K\": %" PRIu64 ", \"three_P\": %" PRIu64
                     ", \"one_P_and_pair_K\": %" PRIu64 "},\n",
                Y->kind[KIND_NONE], Y->kind[KIND_P], Y->kind[KIND_PP], Y->kind[KIND_K], Y->kind[KIND_PPP], Y->kind[KIND_PK]);
        fprintf(out, "    \"least_accepted_weight\": %u,\n    \"least_accepted_cols\": ", Y->has_least ? Y->least_w : 0U);
        put_list(out, Y->least, Y->has_least ? Y->least_w : 0U);
        fprintf(out, ",\n    \"least_base_word_weight\": %u,\n    \"least_base_word_points\": ", Y->has_word ? Y->word_w : 0U);
        put_list(out, Y->word, Y->has_word ? Y->word_w : 0U);
        fprintf(out, "\n  },\n");
        for (int j = 5; j <= 9; j++) fprintf(out, "  \"d_ge_%d\": %s,\n", j, tf(lift_clean[j] && hyp && j <= 8));
    } else {
        for (int w = 1; w <= WMAX; w++)
            fprintf(out, "  \"w%d_accepted\": %" PRIu64 ",\n  \"w%d_harmful\": %" PRIu64 ",\n", w, w <= searched ? T.acc[w] : 0, w, w <= searched ? T.harm[w] : 0);
        for (int j = 5; j <= 9; j++) fprintf(out, "  \"d_ge_%d\": %s,\n", j, tf(clean[j] && hyp));
    }
    if (!base) {
        int fw = 0;
        for (int w = 1; w <= searched && !fw; w++)
            if (T.has[w]) fw = w;
        fprintf(out, "  \"first_harmful_weight\": %d,\n  \"first_harmful_cols\": ", fw);
        put_list(out, fw ? T.wit[fw] : NULL, (uint32_t)fw);
        fprintf(out, ",\n");
    }
    fprintf(out, "  \"explicit_witness_verified\": %s,\n  \"explicit_witness_weight\": %u,\n  \"explicit_witness_label_weight\": %u,\n", tf(Wt.ok),
            Wt.ok ? Wt.weight : 0U, Wt.ok ? Wt.label_weight : 0U);
    fprintf(out, "  \"explicit_witness_cols\": ");
    put_list(out, Wt.cols, Wt.ok ? Wt.weight : 0U);
    fprintf(out, ",\n");
    if (want_moments) {
        fprintf(out, "  \"moments\": {\n    \"passed\": %s,\n    \"rows\": %u,\n", tf(Mo.ok), allrows);
        fprintf(out, "    \"singles_checked\": %" PRIu64 ",\n    \"singles_bad\": %" PRIu64 ",\n", Mo.singles, Mo.singles_bad);
        fprintf(out, "    \"pairs_checked\": %" PRIu64 ",\n    \"pairs_bad\": %" PRIu64 ",\n", Mo.pairs, Mo.pairs_bad);
        fprintf(out, "    \"triples_checked\": %" PRIu64 ",\n    \"triples_bad\": %" PRIu64 ",\n", Mo.triples, Mo.triples_bad);
        fprintf(out, "    \"triples_exhaustive\": true,\n    \"elapsed_sec\": %.3f\n  },\n", Mo.sec);
    } else {
        fprintf(out, "  \"moments\": null,\n");
    }
    fprintf(out, "  \"timings_sec\": {\n    \"build\": %.3f,\n    \"automorphisms\": %.3f,\n    \"bperp\": %.3f,\n    \"weights_1_to_4\": %.3f,\n", build_sec, aut_sec,
            Dd.sec, low_sec);
    fprintf(out, "    \"stage2_tables\": %.3f,\n    \"anchored\": %.3f,\n    \"total\": %.3f\n  }\n}\n", lift_sec, St.sec, total_sec);
    if (out_path && fclose(out) != 0) fatal("cannot close %s", out_path);
    lift_drop(&Lf);
    return (want_moments && !Mo.ok) ? 1 : 0;
}
