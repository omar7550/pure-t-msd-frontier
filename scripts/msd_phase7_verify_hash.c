/*
 * msd_phase7_verify_hash.c — Engine 2 (Algebraic Lagrange/B_Q or Reversed-Monomial Builder +
 * Open-Addressing Hash & Reversed-Candidate Multi-Bitmap MITM)
 *
 * Algorithmically independent exact C11 verifier for Phase 7 weighted Reed-Muller (u | u+v)
 * magic-state factories with quadratic B = RM(2, L), 2r + 2 < L, up to d_Z = 8 (supporting
 * full-field and hyperplane GF(2^M) matrix-verified automorphism groups up to 128 orbits).
 *
 * Differences from Engine 1 (msd_phase6_verify_mitm.c):
 *   1. Matrix builder: algebraic Lagrange basis of RM(r,L) on P + B_Q kernel when |P| == dim RM(r,L);
 *      reversed-monomial-order, reverse-puncture-order RREF (yielding a completely different check
 *      basis G_0') when |P| < dim RM(r,L), with independent verification G_1|_Pi = I_k, G_0|_Pi = 0.
 *   2. Partitioning homomorphism: 16-bit XOR-folded pass_of_syn(lo, hi, mask) across all 128 bits.
 *   3. Core MITM data structures (ZERO sorting anywhere!):
 *      - w1..w4: partitioned linear-probing open-addressing hash tables.
 *      - w5: dual multiplicative-hash Bloom bitmaps + open-addressing hash table per bucket.
 *      - w6 (unreduced): partitioned open-addressing linear-probing hash table of triples.
 *      - w6..w7 (matrix-verified automorphism-reduced): 4-bitmap L3 filter + reversed-candidate
 *        open-addressing hash table + L2 candidate Bloom filter.
 */

#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct {
    uint64_t lo;
    uint64_t hi;
} syn128_t;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static inline uint64_t mix64(uint64_t x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static inline uint64_t hash_syn(uint64_t lo, uint64_t hi) {
    return mix64(lo ^ mix64(hi + 0x9e3779b97f4a7c15ULL));
}

/* Engine 2 linear XOR-fold homomorphism across all 128 syndrome bits */
static inline uint32_t pass_of_syn(uint64_t lo, uint64_t hi, uint32_t mask) {
    uint64_t x = lo ^ (lo >> 16) ^ (lo >> 32) ^ (lo >> 48) ^
                 hi ^ (hi >> 16) ^ (hi >> 32) ^ (hi >> 48);
    return (uint32_t)(x & (uint64_t)mask);
}

static inline int get_bit(const uint64_t *w, uint32_t idx) {
    return (int)((w[idx >> 6] >> (idx & 63U)) & 1ULL);
}
static inline void set_bit(uint64_t *w, uint32_t idx) {
    w[idx >> 6] |= (1ULL << (idx & 63U));
}
static inline void xor_words(uint64_t *dst, const uint64_t *src, size_t nw) {
    for (size_t i = 0; i < nw; i++) dst[i] ^= src[i];
}

static uint32_t gf_mul_L(uint32_t a, uint32_t b, int L, uint32_t poly) {
    uint32_t res = 0, top = 1U << (uint32_t)L;
    for (int i = 0; i < L; i++) {
        if (b & 1U) res ^= a;
        a <<= 1;
        if (a & top) a ^= poly;
        b >>= 1;
    }
    return res;
}

/* ------------------------------------------------------------------------- Checked JSON parser */

typedef struct {
    int L, r, s;
    uint32_t n_P, n_Q, n_F;
    uint32_t *P_pts;
    uint8_t *h_bits;
    uint32_t *Q_pts;
    uint32_t *F_pts;
    int aut_field_bits;
    uint32_t gf_poly;
    uint32_t aut_mul_g;
    int aut_frobenius;
} design_t;

static void free_design(design_t *D) {
    free(D->P_pts); free(D->h_bits); free(D->Q_pts); free(D->F_pts);
    memset(D, 0, sizeof(*D));
}

static char *read_file_all(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) { fprintf(stderr, "ERROR: cannot open %s: %s\n", path, strerror(errno)); return NULL; }
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return NULL; }
    long sz = ftell(fp);
    if (sz <= 0 || sz > 64L * 1024L * 1024L) { fclose(fp); return NULL; }
    rewind(fp);
    char *buf = malloc((size_t)sz + 1U);
    if (!buf) { fclose(fp); return NULL; }
    if (fread(buf, 1, (size_t)sz, fp) != (size_t)sz) { free(buf); fclose(fp); return NULL; }
    buf[sz] = '\0';
    fclose(fp);
    return buf;
}

static const char *json_val(const char *s, const char *key) {
    char pat[128];
    int n = snprintf(pat, sizeof(pat), "\"%s\"", key);
    if (n <= 0 || (size_t)n >= sizeof(pat)) return NULL;
    const char *p = strstr(s, pat);
    if (!p) return NULL;
    p += (size_t)n;
    while (*p && isspace((unsigned char)*p)) p++;
    if (*p != ':') return NULL;
    p++;
    while (*p && isspace((unsigned char)*p)) p++;
    return p;
}

static int json_int(const char *s, const char *key, int *out) {
    const char *p = json_val(s, key);
    if (!p) return -1;
    char *end = NULL;
    errno = 0;
    long v = strtol(p, &end, 10);
    if (errno != 0 || end == p || v < -1000000L || v > 1000000000L) return -1;
    *out = (int)v;
    return 0;
}

static int json_u32_list(const char *s, const char *key, uint32_t **out_a, uint32_t *out_n) {
    const char *p = json_val(s, key);
    if (!p || *p != '[') return -1;
    p++;
    size_t cap = 64, len = 0;
    uint32_t *a = malloc(cap * sizeof(uint32_t));
    if (!a) return -1;
    while (*p) {
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == ']') { *out_a = a; *out_n = (uint32_t)len; return 0; }
        char *end = NULL;
        errno = 0;
        unsigned long v = strtoul(p, &end, 10);
        if (errno != 0 || end == p || v > 0xFFFFFFFFUL) { free(a); return -1; }
        if (len == cap) {
            cap *= 2U;
            uint32_t *na = realloc(a, cap * sizeof(uint32_t));
            if (!na) { free(a); return -1; }
            a = na;
        }
        a[len++] = (uint32_t)v;
        p = end;
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == ',') p++;
        else if (*p != ']') { free(a); return -1; }
    }
    free(a);
    return -1;
}

static int json_bits(const char *s, const char *key, uint8_t **out_b, uint32_t exp_len) {
    const char *p = json_val(s, key);
    if (!p || *p != '"') return -1;
    p++;
    uint8_t *b = malloc((size_t)(exp_len > 0 ? exp_len : 1U));
    if (!b) return -1;
    for (uint32_t i = 0; i < exp_len; i++) {
        if (p[i] != '0' && p[i] != '1') { free(b); return -1; }
        b[i] = (uint8_t)(p[i] - '0');
    }
    if (p[exp_len] != '"') { free(b); return -1; }
    *out_b = b;
    return 0;
}

static int load_design(const char *path, design_t *D) {
    memset(D, 0, sizeof(*D));
    char *s = read_file_all(path);
    if (!s) return -1;
    if (json_int(s, "L", &D->L) != 0 || json_int(s, "r", &D->r) != 0 || json_int(s, "s", &D->s) != 0) {
        free(s); return -1;
    }
    if (D->L < 5 || D->L > 18 || D->r < 2 || 2 * D->r + 2 >= D->L || D->s < 0 || D->s > 64) {
        free(s); return -1;
    }
    if (json_u32_list(s, "points_P", &D->P_pts, &D->n_P) != 0 ||
        json_u32_list(s, "double_puncture_Q", &D->Q_pts, &D->n_Q) != 0 ||
        json_bits(s, "copies_h_bits", &D->h_bits, D->n_P) != 0 ||
        D->n_P == 0 || (int)D->n_Q != D->s) {
        free(s); free_design(D); return -1;
    }
    if (json_val(s, "witness_3flat_F")) {
        if (json_u32_list(s, "witness_3flat_F", &D->F_pts, &D->n_F) != 0) {
            free(s); free_design(D); return -1;
        }
    }
    int tv = 0;
    D->aut_field_bits = D->L;
    if (json_val(s, "aut_field_bits") && json_int(s, "aut_field_bits", &tv) == 0 && tv >= 1 && tv <= D->L) {
        D->aut_field_bits = tv;
    }
    if (json_val(s, "gf_poly") && json_int(s, "gf_poly", &tv) == 0 && tv > 0) D->gf_poly = (uint32_t)tv;
    if (json_val(s, "aut_mul_g") && json_int(s, "aut_mul_g", &tv) == 0 && tv > 0) D->aut_mul_g = (uint32_t)tv;
    if (json_val(s, "aut_frobenius") && json_int(s, "aut_frobenius", &tv) == 0) D->aut_frobenius = tv ? 1 : 0;
    free(s);
    return 0;
}

/* ------------------------------------------------------------------------- Code structure & independent builders */

typedef struct {
    uint32_t n;
    uint32_t k;
    uint32_t r_chk;
    uint32_t *kept_coords;
    syn128_t *syns;
    size_t nw_kept;
    uint64_t *G1_kept;
    uint64_t *G0_kept;
    size_t nw_lbl;
    uint64_t *col_labels;
    int aut_verified;
    uint32_t aut_order;
    uint32_t max_kept_orbit_size;
    uint32_t n_orbits;
    uint32_t *orb_order;
    uint32_t *orb_start;
} code_t;

static void free_code(code_t *C) {
    free(C->kept_coords); free(C->syns); free(C->G1_kept); free(C->G0_kept);
    free(C->col_labels); free(C->orb_order); free(C->orb_start);
    memset(C, 0, sizeof(*C));
}

static int lbl_xor_nz_arr(const code_t *C, const uint32_t *cols, uint32_t cnt) {
    for (size_t w = 0; w < C->nw_lbl; w++) {
        uint64_t x = 0ULL;
        for (uint32_t a = 0; a < cnt; a++) x ^= C->col_labels[(size_t)cols[a] * C->nw_lbl + w];
        if (x) return 1;
    }
    return 0;
}

/* Builder A: Algebraic Lagrange + B_Q (when |P| == dim RM(r, L)) */
static int build_code_lagrange(const design_t *D, code_t *C) {
    memset(C, 0, sizeof(*C));
    uint32_t size = 1U << (uint32_t)D->L;
    uint32_t N_parent = 2U * size;
    size_t nw_sz = ((size_t)size + 63U) / 64U;

    uint32_t *monsA = malloc((size_t)size * sizeof(uint32_t));
    uint32_t *monsB = malloc((size_t)size * sizeof(uint32_t));
    if (!monsA || !monsB) { free(monsA); free(monsB); return -1; }
    uint32_t dimA = 0, dimB = 0;
    for (uint32_t m = 0; m < size; m++) {
        int pc = __builtin_popcount(m);
        if (pc <= D->r) monsA[dimA++] = m;
        if (pc <= 2) monsB[dimB++] = m;
    }
    if (D->n_P != dimA) { free(monsA); free(monsB); return -1; }

    uint8_t *in_P = calloc((size_t)size, 1);
    uint8_t *in_Q = calloc((size_t)size, 1);
    int32_t *p_pos = malloc((size_t)size * sizeof(int32_t));
    if (!in_P || !in_Q || !p_pos) { free(in_P); free(in_Q); free(p_pos); free(monsA); free(monsB); return -1; }
    for (uint32_t x = 0; x < size; x++) p_pos[x] = -1;
    for (uint32_t i = 0; i < dimA; i++) {
        uint32_t x = D->P_pts[i];
        if (x >= size || in_P[x]) { free(in_P); free(in_Q); free(p_pos); free(monsA); free(monsB); return -1; }
        in_P[x] = 1; p_pos[x] = (int32_t)i;
    }
    for (uint32_t i = 0; i < D->n_Q; i++) {
        uint32_t q = D->Q_pts[i];
        if (q >= size || !in_P[q] || in_Q[q]) { free(in_P); free(in_Q); free(p_pos); free(monsA); free(monsB); return -1; }
        in_Q[q] = 1;
    }

    uint32_t s = D->n_Q, k = dimA + s, r_chk = dimB - s;
    if (r_chk == 0 || r_chk > 128U) { free(in_P); free(in_Q); free(p_pos); free(monsA); free(monsB); return -1; }

    uint64_t *evalA = calloc((size_t)dimA * nw_sz, sizeof(uint64_t));
    uint64_t *evalB = calloc((size_t)dimB * nw_sz, sizeof(uint64_t));
    uint64_t *cmask = calloc((size_t)D->L * nw_sz, sizeof(uint64_t));
    if (!evalA || !evalB || !cmask) {
        free(evalA); free(evalB); free(cmask); free(in_P); free(in_Q); free(p_pos); free(monsA); free(monsB); return -1;
    }
    for (int t = 0; t < D->L; t++) {
        uint64_t *cm = cmask + (size_t)t * nw_sz;
        for (uint32_t x = 0; x < size; x++) if ((x >> (uint32_t)t) & 1U) set_bit(cm, x);
    }
    for (uint32_t i = 0; i < dimA; i++) {
        uint64_t *row = evalA + (size_t)i * nw_sz;
        memset(row, 0xFF, nw_sz * sizeof(uint64_t));
        for (int t = 0; t < D->L; t++) if ((monsA[i] >> (uint32_t)t) & 1U) {
            const uint64_t *cm = cmask + (size_t)t * nw_sz;
            for (size_t w = 0; w < nw_sz; w++) row[w] &= cm[w];
        }
    }
    for (uint32_t i = 0; i < dimB; i++) {
        uint64_t *row = evalB + (size_t)i * nw_sz;
        memset(row, 0xFF, nw_sz * sizeof(uint64_t));
        for (int t = 0; t < D->L; t++) if ((monsB[i] >> (uint32_t)t) & 1U) {
            const uint64_t *cm = cmask + (size_t)t * nw_sz;
            for (size_t w = 0; w < nw_sz; w++) row[w] &= cm[w];
        }
    }
    free(cmask); free(monsA); free(monsB);

    size_t nwA = ((size_t)dimA + 63U) / 64U;
    uint64_t *A_on_P = calloc((size_t)dimA * nwA, sizeof(uint64_t));
    if (!A_on_P) { free(evalA); free(evalB); free(in_P); free(in_Q); free(p_pos); return -1; }
    for (uint32_t i = 0; i < dimA; i++) {
        const uint64_t *rf = evalA + (size_t)i * nw_sz;
        uint64_t *rp = A_on_P + (size_t)i * nwA;
        for (uint32_t j = 0; j < dimA; j++) if (get_bit(rf, D->P_pts[j])) set_bit(rp, j);
    }
    for (uint32_t col = 0; col < dimA; col++) {
        uint32_t found = dimA;
        for (uint32_t r = col; r < dimA; r++) if (get_bit(A_on_P + (size_t)r * nwA, col)) { found = r; break; }
        if (found == dimA) { free(A_on_P); free(evalA); free(evalB); free(in_P); free(in_Q); free(p_pos); return -1; }
        if (found != col) {
            for (size_t w = 0; w < nwA; w++) { uint64_t t = A_on_P[(size_t)col * nwA + w]; A_on_P[(size_t)col * nwA + w] = A_on_P[(size_t)found * nwA + w]; A_on_P[(size_t)found * nwA + w] = t; }
            for (size_t w = 0; w < nw_sz; w++) { uint64_t t = evalA[(size_t)col * nw_sz + w]; evalA[(size_t)col * nw_sz + w] = evalA[(size_t)found * nw_sz + w]; evalA[(size_t)found * nw_sz + w] = t; }
        }
        for (uint32_t r = 0; r < dimA; r++) {
            if (r != col && get_bit(A_on_P + (size_t)r * nwA, col)) {
                xor_words(A_on_P + (size_t)r * nwA, A_on_P + (size_t)col * nwA, nwA);
                xor_words(evalA + (size_t)r * nw_sz, evalA + (size_t)col * nw_sz, nw_sz);
            }
        }
    }
    free(A_on_P);

    uint64_t *B_on_Q = calloc((size_t)dimB, sizeof(uint64_t));
    if (!B_on_Q) { free(evalA); free(evalB); free(in_P); free(in_Q); free(p_pos); return -1; }
    for (uint32_t i = 0; i < dimB; i++) {
        uint64_t v = 0;
        const uint64_t *rb = evalB + (size_t)i * nw_sz;
        for (uint32_t q = 0; q < s; q++) if (get_bit(rb, D->Q_pts[q])) v |= (1ULL << q);
        B_on_Q[i] = v;
    }
    for (uint32_t col = 0; col < s; col++) {
        uint32_t found = dimB;
        for (uint32_t r = col; r < dimB; r++) if ((B_on_Q[r] >> col) & 1ULL) { found = r; break; }
        if (found == dimB) { free(B_on_Q); free(evalA); free(evalB); free(in_P); free(in_Q); free(p_pos); return -1; }
        if (found != col) {
            uint64_t tv = B_on_Q[col]; B_on_Q[col] = B_on_Q[found]; B_on_Q[found] = tv;
            for (size_t w = 0; w < nw_sz; w++) { uint64_t t = evalB[(size_t)col * nw_sz + w]; evalB[(size_t)col * nw_sz + w] = evalB[(size_t)found * nw_sz + w]; evalB[(size_t)found * nw_sz + w] = t; }
        }
        for (uint32_t r = 0; r < dimB; r++) {
            if (r != col && ((B_on_Q[r] >> col) & 1ULL)) {
                B_on_Q[r] ^= B_on_Q[col];
                xor_words(evalB + (size_t)r * nw_sz, evalB + (size_t)col * nw_sz, nw_sz);
            }
        }
    }
    free(B_on_Q);

    uint64_t *G0_c0 = calloc((size_t)r_chk * nw_sz, sizeof(uint64_t));
    uint64_t *G0_c1 = calloc((size_t)r_chk * nw_sz, sizeof(uint64_t));
    uint64_t *G1_c0 = calloc((size_t)k * nw_sz, sizeof(uint64_t));
    uint64_t *G1_c1 = calloc((size_t)k * nw_sz, sizeof(uint64_t));
    uint32_t *Pi = malloc((size_t)k * sizeof(uint32_t));
    uint8_t *is_punc = calloc((size_t)N_parent, 1);
    if (!G0_c0 || !G0_c1 || !G1_c0 || !G1_c1 || !Pi || !is_punc) {
        free(G0_c0); free(G0_c1); free(G1_c0); free(G1_c1); free(Pi); free(is_punc);
        free(evalA); free(evalB); free(in_P); free(in_Q); free(p_pos); return -1;
    }

    for (uint32_t c = 0; c < r_chk; c++) {
        const uint64_t *b = evalB + (size_t)(s + c) * nw_sz;
        uint64_t *g0 = G0_c0 + (size_t)c * nw_sz, *g1 = G0_c1 + (size_t)c * nw_sz;
        for (uint32_t j = 0; j < dimA; j++) if (D->h_bits[j] && get_bit(b, D->P_pts[j])) xor_words(g0, evalA + (size_t)j * nw_sz, nw_sz);
        for (size_t w = 0; w < nw_sz; w++) g1[w] = g0[w] ^ b[w];
    }
    for (uint32_t q = 0; q < s; q++) {
        const uint64_t *bq = evalB + (size_t)q * nw_sz;
        uint64_t *g0 = G1_c0 + (size_t)(dimA + q) * nw_sz, *g1 = G1_c1 + (size_t)(dimA + q) * nw_sz;
        for (uint32_t j = 0; j < dimA; j++) if (D->h_bits[j] && get_bit(bq, D->P_pts[j])) xor_words(g0, evalA + (size_t)j * nw_sz, nw_sz);
        for (size_t w = 0; w < nw_sz; w++) g1[w] = g0[w] ^ bq[w];
    }
    for (uint32_t j = 0; j < dimA; j++) {
        uint64_t *g0 = G1_c0 + (size_t)j * nw_sz, *g1 = G1_c1 + (size_t)j * nw_sz;
        memcpy(g0, evalA + (size_t)j * nw_sz, nw_sz * sizeof(uint64_t));
        memcpy(g1, evalA + (size_t)j * nw_sz, nw_sz * sizeof(uint64_t));
        if (in_Q[D->P_pts[j]]) {
            for (uint32_t q = 0; q < s; q++) if (D->Q_pts[q] == D->P_pts[j]) {
                xor_words(g0, G1_c0 + (size_t)(dimA + q) * nw_sz, nw_sz);
                xor_words(g1, G1_c1 + (size_t)(dimA + q) * nw_sz, nw_sz);
                break;
            }
        }
    }

    for (uint32_t j = 0; j < dimA; j++) { Pi[j] = (uint32_t)D->h_bits[j] * size + D->P_pts[j]; is_punc[Pi[j]] = 1; }
    for (uint32_t q = 0; q < s; q++) {
        uint32_t j = (uint32_t)p_pos[D->Q_pts[q]];
        Pi[dimA + q] = (uint32_t)(1U - D->h_bits[j]) * size + D->Q_pts[q];
        is_punc[Pi[dimA + q]] = 1;
    }
    for (uint32_t c = 0; c < r_chk; c++) {
        const uint64_t *g0 = G0_c0 + (size_t)c * nw_sz, *g1 = G0_c1 + (size_t)c * nw_sz;
        for (uint32_t j = 0; j < k; j++) {
            uint32_t y = Pi[j] >= size ? 1U : 0U, x = y ? Pi[j] - size : Pi[j];
            if (get_bit(y ? g1 : g0, x) != 0) {
                free(Pi); free(is_punc); free(G0_c0); free(G0_c1); free(G1_c0); free(G1_c1);
                free(evalA); free(evalB); free(in_P); free(in_Q); free(p_pos); return -1;
            }
        }
    }
    for (uint32_t i = 0; i < k; i++) {
        const uint64_t *g0 = G1_c0 + (size_t)i * nw_sz, *g1 = G1_c1 + (size_t)i * nw_sz;
        for (uint32_t j = 0; j < k; j++) {
            uint32_t y = Pi[j] >= size ? 1U : 0U, x = y ? Pi[j] - size : Pi[j];
            if (get_bit(y ? g1 : g0, x) != (i == j ? 1 : 0)) {
                free(Pi); free(is_punc); free(G0_c0); free(G0_c1); free(G1_c0); free(G1_c1);
                free(evalA); free(evalB); free(in_P); free(in_Q); free(p_pos); return -1;
            }
        }
    }

    uint32_t n = N_parent - k;
    C->n = n; C->k = k; C->r_chk = r_chk;
    C->kept_coords = malloc((size_t)n * sizeof(uint32_t));
    C->nw_kept = ((size_t)n + 63U) / 64U;
    C->G0_kept = calloc((size_t)r_chk * C->nw_kept, sizeof(uint64_t));
    C->G1_kept = calloc((size_t)k * C->nw_kept, sizeof(uint64_t));
    C->syns = calloc((size_t)n, sizeof(syn128_t));
    C->nw_lbl = ((size_t)k + 63U) / 64U;
    C->col_labels = calloc((size_t)n * C->nw_lbl, sizeof(uint64_t));
    if (!C->kept_coords || !C->G0_kept || !C->G1_kept || !C->syns || !C->col_labels) {
        free(Pi); free(is_punc); free(G0_c0); free(G0_c1); free(G1_c0); free(G1_c1);
        free(evalA); free(evalB); free(in_P); free(in_Q); free(p_pos); free_code(C); return -1;
    }
    uint32_t nk = 0;
    for (uint32_t coord = 0; coord < N_parent; coord++) if (!is_punc[coord]) C->kept_coords[nk++] = coord;
    for (uint32_t c = 0; c < r_chk; c++) {
        const uint64_t *g0 = G0_c0 + (size_t)c * nw_sz, *g1 = G0_c1 + (size_t)c * nw_sz;
        uint64_t *dst = C->G0_kept + (size_t)c * C->nw_kept;
        for (uint32_t j = 0; j < n; j++) {
            uint32_t coord = C->kept_coords[j], y = coord >= size ? 1U : 0U, x = y ? coord - size : coord;
            if (get_bit(y ? g1 : g0, x)) {
                set_bit(dst, j);
                if (c < 64U) C->syns[j].lo |= (1ULL << c); else C->syns[j].hi |= (1ULL << (c - 64U));
            }
        }
    }
    for (uint32_t i = 0; i < k; i++) {
        const uint64_t *g0 = G1_c0 + (size_t)i * nw_sz, *g1 = G1_c1 + (size_t)i * nw_sz;
        uint64_t *dst = C->G1_kept + (size_t)i * C->nw_kept;
        for (uint32_t j = 0; j < n; j++) {
            uint32_t coord = C->kept_coords[j], y = coord >= size ? 1U : 0U, x = y ? coord - size : coord;
            if (get_bit(y ? g1 : g0, x)) {
                set_bit(dst, j);
                set_bit(C->col_labels + (size_t)j * C->nw_lbl, i);
            }
        }
    }
    free(Pi); free(is_punc); free(G0_c0); free(G0_c1); free(G1_c0); free(G1_c1);
    free(evalA); free(evalB); free(in_P); free(in_Q); free(p_pos);
    return 0;
}

/* Builder B: Reversed-monomial, reverse-puncture-order RREF (when |P| < dim RM(r, L)) */
static int build_code_rev_rref(const design_t *D, code_t *C) {
    memset(C, 0, sizeof(*C));
    uint32_t size = 1U << (uint32_t)D->L;
    uint32_t N_parent = 2U * size;
    uint32_t *monsA = malloc((size_t)size * sizeof(uint32_t));
    uint32_t *monsB = malloc((size_t)size * sizeof(uint32_t));
    if (!monsA || !monsB) { free(monsA); free(monsB); return -1; }
    uint32_t dimA = 0, dimB = 0;
    /* Reversed monomial order (high to low) -> distinct basis for G_0! */
    for (uint32_t m = size; m-- > 0; ) {
        int pc = __builtin_popcount(m);
        if (pc <= D->r) monsA[dimA++] = m;
        if (pc <= 2) monsB[dimB++] = m;
    }
    uint8_t *in_P = calloc((size_t)size, 1);
    uint8_t *in_Q = calloc((size_t)size, 1);
    if (!in_P || !in_Q) { free(in_P); free(in_Q); free(monsA); free(monsB); return -1; }
    for (uint32_t i = 0; i < D->n_P; i++) {
        if (D->P_pts[i] >= size || in_P[D->P_pts[i]]) { free(in_P); free(in_Q); free(monsA); free(monsB); return -1; }
        in_P[D->P_pts[i]] = 1;
    }
    for (uint32_t i = 0; i < D->n_Q; i++) {
        if (D->Q_pts[i] >= size || !in_P[D->Q_pts[i]] || in_Q[D->Q_pts[i]]) { free(in_P); free(in_Q); free(monsA); free(monsB); return -1; }
        in_Q[D->Q_pts[i]] = 1;
    }
    uint32_t k = D->n_P + D->n_Q, n_rows = dimA + dimB;
    if (k >= n_rows || n_rows - k > 128U) { free(in_P); free(in_Q); free(monsA); free(monsB); return -1; }
    uint32_t r_chk = n_rows - k;
    uint32_t *Pi = malloc((size_t)k * sizeof(uint32_t));
    uint8_t *is_punc = calloc((size_t)N_parent, 1);
    if (!Pi || !is_punc) { free(Pi); free(is_punc); free(in_P); free(in_Q); free(monsA); free(monsB); return -1; }
    /* Put Q punctures FIRST, then P in reverse order (completely different pivot sequence from Engine 1!) */
    uint32_t pk = 0;
    for (uint32_t i = D->n_P; i-- > 0; ) {
        if (in_Q[D->P_pts[i]]) {
            uint32_t c = (uint32_t)(1U - D->h_bits[i]) * size + D->P_pts[i];
            Pi[pk++] = c; is_punc[c] = 1;
        }
    }
    for (uint32_t i = D->n_P; i-- > 0; ) {
        uint32_t c = (uint32_t)D->h_bits[i] * size + D->P_pts[i];
        Pi[pk++] = c; is_punc[c] = 1;
    }
    free(in_P); free(in_Q);

    size_t nw_sz = ((size_t)size + 63U) / 64U;
    size_t nw_full = ((size_t)N_parent + 63U) / 64U;
    uint64_t *W = calloc((size_t)n_rows * nw_full, sizeof(uint64_t));
    if (!W) { free(Pi); free(is_punc); free(monsA); free(monsB); return -1; }
    /* Put B rows FIRST, then A rows (reversed block order vs Engine 1!) */
    for (uint32_t i = 0; i < dimB; i++) {
        uint64_t *dst = W + (size_t)i * nw_full;
        for (uint32_t x = 0; x < size; x++) if ((x & monsB[i]) == monsB[i]) set_bit(dst, size + x);
    }
    for (uint32_t i = 0; i < dimA; i++) {
        uint64_t *dst = W + (size_t)(dimB + i) * nw_full;
        for (uint32_t x = 0; x < size; x++) if ((x & monsA[i]) == monsA[i]) { set_bit(dst, x); set_bit(dst, size + x); }
    }
    free(monsA); free(monsB); (void)nw_sz;

    uint32_t *piv_row = malloc((size_t)k * sizeof(uint32_t));
    uint8_t *used = calloc((size_t)n_rows, 1);
    if (!piv_row || !used) { free(piv_row); free(used); free(W); free(Pi); free(is_punc); return -1; }
    for (uint32_t col = 0; col < k; col++) {
        uint32_t pcol = Pi[col], found = n_rows;
        for (uint32_t r = n_rows; r-- > 0; ) {
            if (!used[r] && get_bit(W + (size_t)r * nw_full, pcol)) { found = r; break; }
        }
        if (found == n_rows) { free(piv_row); free(used); free(W); free(Pi); free(is_punc); return -1; }
        used[found] = 1; piv_row[col] = found;
        const uint64_t *pr = W + (size_t)found * nw_full;
        for (uint32_t r = 0; r < n_rows; r++) {
            if (r != found && get_bit(W + (size_t)r * nw_full, pcol)) xor_words(W + (size_t)r * nw_full, pr, nw_full);
        }
    }
    /* Verify G1|_Pi == I_k and G0|_Pi == 0 */
    for (uint32_t i = 0; i < k; i++) {
        const uint64_t *rf = W + (size_t)piv_row[i] * nw_full;
        for (uint32_t j = 0; j < k; j++) if (get_bit(rf, Pi[j]) != (i == j ? 1 : 0)) {
            free(piv_row); free(used); free(W); free(Pi); free(is_punc); return -1;
        }
    }
    uint32_t *g0_rows = malloc((size_t)r_chk * sizeof(uint32_t));
    if (!g0_rows) { free(piv_row); free(used); free(W); free(Pi); free(is_punc); return -1; }
    uint32_t g0_cnt = 0;
    for (uint32_t r = 0; r < n_rows; r++) if (!used[r]) {
        const uint64_t *rf = W + (size_t)r * nw_full;
        for (uint32_t j = 0; j < k; j++) if (get_bit(rf, Pi[j]) != 0) {
            free(g0_rows); free(piv_row); free(used); free(W); free(Pi); free(is_punc); return -1;
        }
        g0_rows[g0_cnt++] = r;
    }

    uint32_t n = N_parent - k;
    C->n = n; C->k = k; C->r_chk = r_chk;
    C->kept_coords = malloc((size_t)n * sizeof(uint32_t));
    C->nw_kept = ((size_t)n + 63U) / 64U;
    C->G0_kept = calloc((size_t)r_chk * C->nw_kept, sizeof(uint64_t));
    C->G1_kept = calloc((size_t)k * C->nw_kept, sizeof(uint64_t));
    C->syns = calloc((size_t)n, sizeof(syn128_t));
    C->nw_lbl = ((size_t)k + 63U) / 64U;
    C->col_labels = calloc((size_t)n * C->nw_lbl, sizeof(uint64_t));
    if (!C->kept_coords || !C->G0_kept || !C->G1_kept || !C->syns || !C->col_labels) {
        free(g0_rows); free(piv_row); free(used); free(W); free(Pi); free(is_punc); free_code(C); return -1;
    }
    uint32_t nk = 0;
    for (uint32_t coord = 0; coord < N_parent; coord++) if (!is_punc[coord]) C->kept_coords[nk++] = coord;
    for (uint32_t c = 0; c < r_chk; c++) {
        const uint64_t *rf = W + (size_t)g0_rows[c] * nw_full;
        uint64_t *dst = C->G0_kept + (size_t)c * C->nw_kept;
        for (uint32_t j = 0; j < n; j++) if (get_bit(rf, C->kept_coords[j])) {
            set_bit(dst, j);
            if (c < 64U) C->syns[j].lo |= (1ULL << c); else C->syns[j].hi |= (1ULL << (c - 64U));
        }
    }
    for (uint32_t i = 0; i < k; i++) {
        const uint64_t *rf = W + (size_t)piv_row[i] * nw_full;
        uint64_t *dst = C->G1_kept + (size_t)i * C->nw_kept;
        for (uint32_t j = 0; j < n; j++) if (get_bit(rf, C->kept_coords[j])) {
            set_bit(dst, j);
            set_bit(C->col_labels + (size_t)j * C->nw_lbl, i);
        }
    }
    free(g0_rows); free(piv_row); free(used); free(W); free(Pi); free(is_punc);
    return 0;
}

static int build_code_engine2(const design_t *D, code_t *C) {
    uint32_t size = 1U << (uint32_t)D->L, dimA = 0;
    for (uint32_t m = 0; m < size; m++) if (__builtin_popcount(m) <= D->r) dimA++;
    if (D->n_P == dimA) return build_code_lagrange(D, C);
    return build_code_rev_rref(D, C);
}

/* ------------------------------------------------------------------------- Independent automorphism verification */

static int check_rowspace_inv_e2(const uint64_t *M, uint32_t n_rows, uint32_t n_cols, size_t nw, const uint32_t *perm) {
    uint64_t *basis = calloc((size_t)n_rows * nw, sizeof(uint64_t));
    int32_t *piv_col = malloc((size_t)n_rows * sizeof(int32_t));
    uint64_t *tmp = malloc(nw * sizeof(uint64_t));
    if (!basis || !piv_col || !tmp) { free(basis); free(piv_col); free(tmp); return -1; }
    uint32_t rank = 0;
    for (uint32_t r = 0; r < n_rows; r++) {
        memcpy(tmp, M + (size_t)r * nw, nw * sizeof(uint64_t));
        for (uint32_t b = 0; b < rank; b++) if (get_bit(tmp, (uint32_t)piv_col[b])) xor_words(tmp, basis + (size_t)b * nw, nw);
        int32_t lead = -1;
        for (size_t w = nw; w-- > 0; ) {
            if (tmp[w]) { lead = (int32_t)((w << 6) + (size_t)(63 - __builtin_clzll(tmp[w]))); break; }
        }
        if (lead >= 0) { memcpy(basis + (size_t)rank * nw, tmp, nw * sizeof(uint64_t)); piv_col[rank++] = lead; }
    }
    if (rank != n_rows) { free(basis); free(piv_col); free(tmp); return -1; }
    int ok = 1;
    for (uint32_t r = 0; r < n_rows && ok; r++) {
        const uint64_t *src = M + (size_t)r * nw;
        memset(tmp, 0, nw * sizeof(uint64_t));
        for (uint32_t j = 0; j < n_cols; j++) if (get_bit(src, j)) set_bit(tmp, perm[j]);
        for (uint32_t b = 0; b < rank; b++) if (get_bit(tmp, (uint32_t)piv_col[b])) xor_words(tmp, basis + (size_t)b * nw, nw);
        for (size_t w = 0; w < nw; w++) if (tmp[w]) { ok = 0; break; }
    }
    free(basis); free(piv_col); free(tmp);
    return ok ? 0 : -1;
}

static uint64_t hash_perm_u32_e2(const uint32_t *p, uint32_t n) {
    uint64_t h = 0xcbf29ce484222325ULL;
    for (uint32_t i = 0; i < n; i++) {
        h ^= (uint64_t)p[i] + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    return mix64(h);
}

static int compute_perm_group_order_e2(uint32_t n, uint32_t *const *gens, int n_gen, uint32_t *out_order) {
    const uint32_t MAX_ORD = 4096U;
    const uint32_t HT_SZ = 16384U;
    const uint32_t HT_MASK = HT_SZ - 1U;
    uint32_t **elems = calloc((size_t)MAX_ORD, sizeof(uint32_t *));
    uint32_t *ht = calloc((size_t)HT_SZ, sizeof(uint32_t));
    uint32_t *cand = malloc((size_t)n * sizeof(uint32_t));
    uint32_t *id = malloc((size_t)n * sizeof(uint32_t));
    if (!elems || !ht || !cand || !id) {
        free(elems); free(ht); free(cand); free(id);
        return -1;
    }
    for (uint32_t j = 0; j < n; j++) id[j] = j;
    elems[0] = id;
    ht[hash_perm_u32_e2(id, n) & HT_MASK] = 1U;
    uint32_t qhead = 0, count = 1U;
    int err = 0;
    while (qhead < count && !err) {
        const uint32_t *cur = elems[qhead++];
        for (int g = 0; g < n_gen; g++) {
            const uint32_t *gen = gens[g];
            for (uint32_t j = 0; j < n; j++) cand[j] = gen[cur[j]];
            uint32_t slot = (uint32_t)(hash_perm_u32_e2(cand, n) & HT_MASK);
            int found = 0;
            while (ht[slot] != 0U) {
                uint32_t idx = ht[slot] - 1U;
                if (memcmp(elems[idx], cand, (size_t)n * sizeof(uint32_t)) == 0) {
                    found = 1;
                    break;
                }
                slot = (slot + 1U) & HT_MASK;
            }
            if (!found) {
                if (count >= MAX_ORD) {
                    fprintf(stderr, "ERROR: automorphism group order exceeds %u\n", MAX_ORD);
                    err = 1;
                    break;
                }
                uint32_t *copy = malloc((size_t)n * sizeof(uint32_t));
                if (!copy) { err = 1; break; }
                memcpy(copy, cand, (size_t)n * sizeof(uint32_t));
                elems[count] = copy;
                ht[slot] = count + 1U;
                count++;
            }
        }
    }
    for (uint32_t i = 0; i < count; i++) free(elems[i]);
    free(elems); free(ht); free(cand);
    if (err) return -1;
    *out_order = count;
    return 0;
}

static int verify_aut_e2(const design_t *D, code_t *C) {
    if (D->gf_poly == 0U || D->aut_mul_g == 0U) return 0;
    uint32_t size = 1U << (uint32_t)D->L, N_parent = 2U * size;
    int32_t *c2k = malloc((size_t)N_parent * sizeof(int32_t));
    if (!c2k) return -1;
    for (uint32_t c = 0; c < N_parent; c++) c2k[c] = -1;
    for (uint32_t j = 0; j < C->n; j++) c2k[C->kept_coords[j]] = (int32_t)j;

    int M = (D->aut_field_bits >= 1 && D->aut_field_bits <= D->L) ? D->aut_field_bits : D->L;
    uint32_t lo_mask = (1U << (uint32_t)M) - 1U;
    int n_gen = D->aut_frobenius ? 2 : 1;
    uint32_t *gens[2] = { NULL, NULL };
    for (int g = 0; g < n_gen; g++) {
        gens[g] = malloc((size_t)C->n * sizeof(uint32_t));
        uint8_t *seen = calloc((size_t)C->n, 1);
        if (!gens[g] || !seen) { free(gens[0]); free(gens[1]); free(seen); free(c2k); return -1; }
        for (uint32_t j = 0; j < C->n; j++) {
            uint32_t coord = C->kept_coords[j], y = coord >= size ? 1U : 0U, x = y ? coord - size : coord;
            uint32_t x_lo = x & lo_mask, x_hi = x & ~lo_mask;
            uint32_t nx_lo = (g == 0) ? gf_mul_L(x_lo, D->aut_mul_g, M, D->gf_poly)
                                      : gf_mul_L(x_lo, x_lo, M, D->gf_poly);
            uint32_t nx = x_hi | nx_lo;
            int32_t nj = c2k[y * size + nx];
            if (nj < 0 || seen[nj]) { free(gens[0]); free(gens[1]); free(seen); free(c2k); return -1; }
            seen[nj] = 1; gens[g][j] = (uint32_t)nj;
        }
        free(seen);
    }
    free(c2k);

    uint32_t N_tot = C->k + C->r_chk;
    uint64_t *G_all = malloc((size_t)N_tot * C->nw_kept * sizeof(uint64_t));
    if (!G_all) { free(gens[0]); free(gens[1]); return -1; }
    memcpy(G_all, C->G1_kept, (size_t)C->k * C->nw_kept * sizeof(uint64_t));
    memcpy(G_all + (size_t)C->k * C->nw_kept, C->G0_kept, (size_t)C->r_chk * C->nw_kept * sizeof(uint64_t));
    for (int g = 0; g < n_gen; g++) {
        if (check_rowspace_inv_e2(C->G0_kept, C->r_chk, C->n, C->nw_kept, gens[g]) != 0 ||
            check_rowspace_inv_e2(G_all, N_tot, C->n, C->nw_kept, gens[g]) != 0) {
            free(G_all); free(gens[0]); free(gens[1]); return -1;
        }
    }
    free(G_all);

    uint32_t group_order = 0;
    if (compute_perm_group_order_e2(C->n, gens, n_gen, &group_order) != 0 || group_order == 0U) {
        fprintf(stderr, "ERROR: failed to compute generated automorphism group order\n");
        free(gens[0]); free(gens[1]); return -1;
    }

    uint8_t *vis = calloc((size_t)C->n, 1);
    uint32_t *q = malloc((size_t)C->n * sizeof(uint32_t));
    uint32_t *elems = malloc((size_t)C->n * sizeof(uint32_t));
    uint32_t *os = malloc(((size_t)C->n + 1U) * sizeof(uint32_t));
    uint32_t *ol = malloc((size_t)C->n * sizeof(uint32_t));
    if (!vis || !q || !elems || !os || !ol) {
        free(vis); free(q); free(elems); free(os); free(ol); free(gens[0]); free(gens[1]); return -1;
    }
    uint32_t n_orbs = 0, total = 0;
    for (uint32_t j = 0; j < C->n; j++) {
        if (vis[j]) continue;
        os[n_orbs] = total;
        uint32_t qs = 0, qe = 0;
        q[qe++] = j; vis[j] = 1;
        while (qs < qe) {
            uint32_t u = q[qs++];
            elems[total++] = u;
            for (int g = 0; g < n_gen; g++) if (!vis[gens[g][u]]) { vis[gens[g][u]] = 1; q[qe++] = gens[g][u]; }
        }
        ol[n_orbs] = total - os[n_orbs];
        n_orbs++;
    }
    free(vis); free(q); free(gens[0]); free(gens[1]);
    if (total != C->n) { free(elems); free(os); free(ol); return -1; }
    for (uint32_t o = 0; o < n_orbs; o++) {
        if (ol[o] == 0U || (group_order % ol[o]) != 0U) {
            fprintf(stderr, "ERROR: orbit %u size %u does not divide group order %u\n", o, ol[o], group_order);
            free(elems); free(os); free(ol); return -1;
        }
    }
    uint32_t *oidx = malloc((size_t)n_orbs * sizeof(uint32_t));
    if (!oidx) { free(elems); free(os); free(ol); return -1; }
    for (uint32_t o = 0; o < n_orbs; o++) oidx[o] = o;
    for (uint32_t a = 0; a < n_orbs; a++)
        for (uint32_t b = a + 1U; b < n_orbs; b++)
            if (ol[oidx[b]] > ol[oidx[a]]) { uint32_t t = oidx[a]; oidx[a] = oidx[b]; oidx[b] = t; }
    C->orb_order = malloc((size_t)C->n * sizeof(uint32_t));
    C->orb_start = malloc(((size_t)n_orbs + 1U) * sizeof(uint32_t));
    if (!C->orb_order || !C->orb_start) { free(oidx); free(elems); free(os); free(ol); return -1; }
    uint32_t pos = 0, max_ol = 0;
    for (uint32_t a = 0; a < n_orbs; a++) {
        uint32_t o = oidx[a];
        C->orb_start[a] = pos;
        if (ol[o] > max_ol) max_ol = ol[o];
        for (uint32_t t = 0; t < ol[o]; t++) C->orb_order[pos++] = elems[os[o] + t];
    }
    C->orb_start[n_orbs] = pos;
    C->n_orbits = n_orbs;
    C->aut_order = group_order;
    C->max_kept_orbit_size = max_ol;
    C->aut_verified = 1;
    free(oidx); free(elems); free(os); free(ol);
    return 0;
}

/* ------------------------------------------------------------------------- Results struct */

typedef struct {
    uint64_t w1_acc, w1_harm;
    uint64_t w2_acc, w2_harm;
    uint64_t w3_acc, w3_harm;
    uint64_t w4_acc, w4_harm;
    uint64_t w5_acc, w5_harm;
    uint64_t w6_acc, w6_harm;
    uint64_t w7_acc, w7_harm;
    int has_w4_wit; uint32_t w4_wit[4];
    int has_w5_wit; uint32_t w5_wit[5];
    int has_w6_wit; uint32_t w6_wit[6];
    int has_w7_wit; uint32_t w7_wit[7];
    int w6_sym_reduced, w7_sym_reduced;
    double w1_4_sec, w5_sec, w6_sec, w7_sec;
} dist_res_t;

/* ------------------------------------------------------------------------- w1..w4 Open-Addressing Hash MITM */

typedef struct { uint64_t lo, hi; uint32_t head; } ht_slot_t;
typedef struct { uint32_t i, j, next; } pair_node_t;
typedef struct { uint64_t lo, hi; uint32_t idx; uint8_t used; } s1_slot_t;

typedef struct {
    const code_t *C;
    const s1_slot_t *s1_ht;
    uint32_t s1_mask, n_passes, p_start, p_end;
    uint64_t w3_acc_raw, w3_harm_raw, w4_acc_raw, w4_harm_raw;
    int has_w4_wit; uint32_t w4_wit[4];
    int oom;
    uint32_t completed_passes;
    int completed;
} hash_w4_job_t;

static void *hash_w4_worker(void *arg) {
    hash_w4_job_t *J = (hash_w4_job_t *)arg;
    const code_t *C = J->C;
    uint32_t n = C->n, P = J->n_passes, pmask = P - 1U;
    const syn128_t *syns = C->syns;
    uint32_t *bcnt = calloc((size_t)P, sizeof(uint32_t));
    uint32_t *bstart = malloc((size_t)P * sizeof(uint32_t));
    uint32_t *bend = malloc((size_t)P * sizeof(uint32_t));
    uint32_t *bcur = malloc((size_t)P * sizeof(uint32_t));
    uint32_t *bidx = malloc((size_t)n * sizeof(uint32_t));
    syn128_t *bsyn = malloc((size_t)n * sizeof(syn128_t));
    if (!bcnt || !bstart || !bend || !bcur || !bidx || !bsyn) {
        free(bcnt); free(bstart); free(bend); free(bcur); free(bidx); free(bsyn); J->oom = 1; return NULL;
    }
    for (uint32_t i = 0; i < n; i++) bcnt[pass_of_syn(syns[i].lo, syns[i].hi, pmask)]++;
    uint32_t acc = 0;
    for (uint32_t p = 0; p < P; p++) { bstart[p] = acc; bcur[p] = acc; acc += bcnt[p]; bend[p] = acc; }
    for (uint32_t i = 0; i < n; i++) {
        uint32_t pos = bcur[pass_of_syn(syns[i].lo, syns[i].hi, pmask)]++;
        bidx[pos] = i; bsyn[pos] = syns[i];
    }
    free(bcnt); free(bcur);

    uint64_t approx = ((uint64_t)n * (uint64_t)(n - 1U) / 2ULL) / (uint64_t)P + 4096ULL;
    size_t ht_sz = 1024U;
    while (ht_sz < (size_t)(approx * 3ULL + 1024ULL)) ht_sz <<= 1;
    uint32_t ht_mask = (uint32_t)(ht_sz - 1U);
    size_t pool_cap = (size_t)(approx * 3ULL / 2ULL + 65536ULL);
    ht_slot_t *ht = malloc(ht_sz * sizeof(ht_slot_t));
    pair_node_t *pool = malloc((pool_cap + 1U) * sizeof(pair_node_t));
    if (!ht || !pool) { free(ht); free(pool); free(bstart); free(bend); free(bidx); free(bsyn); J->oom = 1; return NULL; }

    for (uint32_t pass = J->p_start; pass < J->p_end; pass++) {
        memset(ht, 0, ht_sz * sizeof(ht_slot_t));
        uint32_t pool_used = 0, unique_keys = 0;
        for (uint32_t p = 0; p < P; p++) {
            uint32_t q = p ^ pass;
            if (q < p) continue;
            uint32_t ps = bstart[p], pe = bend[p], qs = bstart[q], qe = bend[q];
            for (uint32_t u = ps; u < pe; u++) {
                uint32_t v0 = (p == q) ? (u + 1U) : qs;
                uint64_t ulo = bsyn[u].lo, uhi = bsyn[u].hi;
                uint32_t ui = bidx[u];
                for (uint32_t v = v0; v < qe; v++) {
                    uint64_t xlo = ulo ^ bsyn[v].lo, xhi = uhi ^ bsyn[v].hi;
                    uint32_t vi = bidx[v];
                    uint64_t h = hash_syn(xlo, xhi);
                    uint32_t sslot = (uint32_t)h & J->s1_mask;
                    while (J->s1_ht[sslot].used) {
                        if (J->s1_ht[sslot].lo == xlo && J->s1_ht[sslot].hi == xhi) {
                            uint32_t c0 = J->s1_ht[sslot].idx;
                            if (c0 != ui && c0 != vi) {
                                J->w3_acc_raw++;
                                uint32_t cols[3] = { c0, ui, vi };
                                if (lbl_xor_nz_arr(C, cols, 3U)) J->w3_harm_raw++;
                            }
                        }
                        sslot = (sslot + 1U) & J->s1_mask;
                    }
                    if ((size_t)pool_used + 2U >= pool_cap) {
                        pool_cap = pool_cap * 3U / 2U + 65536U;
                        pair_node_t *np = realloc(pool, (pool_cap + 1U) * sizeof(pair_node_t));
                        if (!np) { free(pool); free(ht); free(bstart); free(bend); free(bidx); free(bsyn); J->oom = 1; return NULL; }
                        pool = np;
                    }
                    uint32_t slot = (uint32_t)h & ht_mask;
                    while (ht[slot].head != 0U) {
                        if (ht[slot].lo == xlo && ht[slot].hi == xhi) break;
                        slot = (slot + 1U) & ht_mask;
                    }
                    uint32_t nid = ++pool_used;
                    pool[nid] = (pair_node_t){ ui, vi, ht[slot].head };
                    if (ht[slot].head == 0U) {
                        ht[slot].lo = xlo; ht[slot].hi = xhi; unique_keys++;
                        if ((size_t)unique_keys * 4U >= ht_sz * 3U) {
                            free(pool); free(ht); free(bstart); free(bend); free(bidx); free(bsyn); J->oom = 1; return NULL;
                        }
                    }
                    ht[slot].head = nid;
                }
            }
        }
        for (size_t s = 0; s < ht_sz; s++) {
            uint32_t h0 = ht[s].head;
            if (h0 == 0U || pool[h0].next == 0U) continue;
            for (uint32_t a = h0; a != 0U; a = pool[a].next) {
                uint32_t ai = pool[a].i, aj = pool[a].j;
                for (uint32_t b = pool[a].next; b != 0U; b = pool[b].next) {
                    uint32_t bi = pool[b].i, bj = pool[b].j;
                    if (ai != bi && ai != bj && aj != bi && aj != bj) {
                        J->w4_acc_raw++;
                        uint32_t cols[4] = { ai, aj, bi, bj };
                        if (lbl_xor_nz_arr(C, cols, 4U)) {
                            J->w4_harm_raw++;
                            if (!J->has_w4_wit) { J->has_w4_wit = 1; memcpy(J->w4_wit, cols, sizeof(cols)); }
                        }
                    }
                }
            }
        }
        J->completed_passes++;
    }
    free(ht); free(pool); free(bstart); free(bend); free(bidx); free(bsyn);
    J->completed = 1;
    return NULL;
}

static int run_w1_to_w4_hash(const code_t *C, uint32_t n_passes, int n_threads, dist_res_t *R) {
    double t0 = now_sec();
    uint32_t n = C->n, s1_sz = 1024U;
    while (s1_sz < n * 4U) s1_sz <<= 1;
    uint32_t s1_mask = s1_sz - 1U;
    s1_slot_t *s1_ht = calloc((size_t)s1_sz, sizeof(s1_slot_t));
    if (!s1_ht) return -1;
    for (uint32_t i = 0; i < n; i++) {
        uint64_t lo = C->syns[i].lo, hi = C->syns[i].hi;
        if ((lo | hi) == 0ULL) {
            R->w1_acc++;
            uint32_t c1[1] = { i };
            if (lbl_xor_nz_arr(C, c1, 1U)) R->w1_harm++;
        }
        uint32_t slot = (uint32_t)hash_syn(lo, hi) & s1_mask;
        while (s1_ht[slot].used) {
            if (s1_ht[slot].lo == lo && s1_ht[slot].hi == hi) {
                R->w2_acc++;
                uint32_t c2[2] = { i, s1_ht[slot].idx };
                if (lbl_xor_nz_arr(C, c2, 2U)) R->w2_harm++;
            }
            slot = (slot + 1U) & s1_mask;
        }
        s1_ht[slot] = (s1_slot_t){ lo, hi, i, 1U };
    }
    int nt = n_threads > 1 ? n_threads : 1;
    if (nt > 8) nt = 8;
    if ((uint32_t)nt > n_passes) nt = (int)n_passes;
    pthread_t th[8];
    hash_w4_job_t jobs[8];
    int created = 0, err = 0;
    for (int t = 0; t < nt; t++) {
        memset(&jobs[t], 0, sizeof(jobs[t]));
        jobs[t].C = C; jobs[t].s1_ht = s1_ht; jobs[t].s1_mask = s1_mask; jobs[t].n_passes = n_passes;
        jobs[t].p_start = (n_passes * (uint32_t)t) / (uint32_t)nt;
        jobs[t].p_end = (n_passes * (uint32_t)(t + 1)) / (uint32_t)nt;
        int rc = pthread_create(&th[t], NULL, hash_w4_worker, &jobs[t]);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_create failed for hash_w4_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
            err = 1;
            break;
        }
        created++;
    }
    uint64_t w3a = 0, w3h = 0, w4a = 0, w4h = 0;
    uint32_t total_completed_passes = 0;
    for (int t = 0; t < created; t++) {
        int rc = pthread_join(th[t], NULL);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_join failed for hash_w4_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
            err = 1;
            continue;
        }
        if (jobs[t].oom) {
            fprintf(stderr, "ERROR: OOM/load failure in hash_w4_worker[%d]\n", t);
            err = 1;
        }
        uint32_t exp_passes = jobs[t].p_end - jobs[t].p_start;
        if (!jobs[t].completed || jobs[t].completed_passes != exp_passes) {
            fprintf(stderr, "ERROR: hash_w4_worker[%d] incomplete (completed=%d, passes=%u/%u)\n",
                    t, jobs[t].completed, jobs[t].completed_passes, exp_passes);
            err = 1;
        }
        total_completed_passes += jobs[t].completed_passes;
        w3a += jobs[t].w3_acc_raw; w3h += jobs[t].w3_harm_raw;
        w4a += jobs[t].w4_acc_raw; w4h += jobs[t].w4_harm_raw;
        if (!R->has_w4_wit && jobs[t].has_w4_wit) { R->has_w4_wit = 1; memcpy(R->w4_wit, jobs[t].w4_wit, sizeof(R->w4_wit)); }
    }
    free(s1_ht);
    if (err || created != nt || total_completed_passes != n_passes) {
        fprintf(stderr, "ERROR: hash_w4_worker execution failed (created=%d/%d, passes=%u/%u)\n",
                created, nt, total_completed_passes, n_passes);
        return -1;
    }
    if ((w3a % 3ULL) || (w3h % 3ULL) || (w4a % 3ULL) || (w4h % 3ULL)) return -1;
    R->w3_acc = w3a / 3ULL; R->w3_harm = w3h / 3ULL;
    R->w4_acc = w4a / 3ULL; R->w4_harm = w4h / 3ULL;
    R->w1_4_sec = now_sec() - t0;
    return 0;
}

/* ------------------------------------------------------------------------- w5 Dual-Bitmap Hash MITM */

typedef struct { uint64_t lo, hi; uint32_t u, v; } w5_slot_t;
typedef struct {
    const code_t *C;
    uint32_t n_buckets;
    const uint64_t *slo, *shi;
    const uint32_t *orig_idx, *blk_start, *blk_end;
    uint32_t b_start, b_end;
    uint64_t w5_acc_raw, w5_harm_raw;
    int has_w5_wit; uint32_t w5_wit[5];
    int oom;
    uint32_t completed_buckets;
    int completed;
} hash_w5_job_t;

static void *hash_w5_worker(void *arg) {
    hash_w5_job_t *J = (hash_w5_job_t *)arg;
    const code_t *C = J->C;
    uint32_t n = C->n, NB = J->n_buckets, bmask = NB - 1U;
    const uint64_t *slo = J->slo, *shi = J->shi;
    const uint32_t *orig_idx = J->orig_idx, *blk_start = J->blk_start, *blk_end = J->blk_end;

    const uint32_t BM_BITS = 21U;
    const uint64_t BM_MASK = (1ULL << BM_BITS) - 1ULL;
    uint64_t *bm1 = malloc((1ULL << (BM_BITS - 6U)) * sizeof(uint64_t));
    uint64_t *bm2 = malloc((1ULL << (BM_BITS - 6U)) * sizeof(uint64_t));
    uint64_t approx = ((uint64_t)n * (uint64_t)(n - 1U) / 2ULL) / (uint64_t)NB + 1024ULL;
    uint32_t ht_sz = 1024U;
    while (ht_sz < approx * 3ULL) ht_sz <<= 1;
    uint32_t ht_mask = ht_sz - 1U;
    w5_slot_t *ht = malloc((size_t)ht_sz * sizeof(w5_slot_t));
    uint8_t *ht_used = malloc((size_t)ht_sz);
    if (!bm1 || !bm2 || !ht || !ht_used) { free(bm1); free(bm2); free(ht); free(ht_used); J->oom = 1; return NULL; }

    for (uint32_t b = J->b_start; b < J->b_end; b++) {
        memset(bm1, 0, (1ULL << (BM_BITS - 6U)) * sizeof(uint64_t));
        memset(bm2, 0, (1ULL << (BM_BITS - 6U)) * sizeof(uint64_t));
        memset(ht_used, 0, (size_t)ht_sz);
        for (uint32_t p = 0; p < NB; p++) {
            uint32_t q = p ^ b;
            if (q < p) continue;
            uint32_t ps = blk_start[p], pe = blk_end[p], qs = blk_start[q], qe = blk_end[q];
            for (uint32_t u = ps; u < pe; u++) {
                uint32_t v0 = (p == q) ? (u + 1U) : qs;
                uint64_t ulo = slo[u], uhi = shi[u];
                for (uint32_t v = v0; v < qe; v++) {
                    uint64_t xlo = ulo ^ slo[v], xhi = uhi ^ shi[v];
                    uint64_t h = hash_syn(xlo, xhi);
                    uint32_t h1 = (uint32_t)(h & BM_MASK), h2 = (uint32_t)((h >> 21) & BM_MASK);
                    bm1[h1 >> 6] |= (1ULL << (h1 & 63U));
                    bm2[h2 >> 6] |= (1ULL << (h2 & 63U));
                    uint32_t slot = (uint32_t)(h >> 32) & ht_mask;
                    while (ht_used[slot]) slot = (slot + 1U) & ht_mask;
                    ht_used[slot] = 1U;
                    ht[slot] = (w5_slot_t){ xlo, xhi, u, v };
                }
            }
        }
        for (uint32_t i = 0; i < n; i++) {
            uint64_t ilo = slo[i], ihi = shi[i];
            for (uint32_t j = i + 1U; j < n; j++) {
                uint64_t ijlo = ilo ^ slo[j], ijhi = ihi ^ shi[j];
                uint32_t q = pass_of_syn(ijlo, ijhi, bmask) ^ b;
                uint32_t ke = blk_end[q];
                if (ke <= j + 1U) continue;
                uint32_t ks = blk_start[q];
                if (ks <= j) ks = j + 1U;
                for (uint32_t k = ks; k < ke; k++) {
                    uint64_t xlo = ijlo ^ slo[k], xhi = ijhi ^ shi[k];
                    uint64_t h = hash_syn(xlo, xhi);
                    uint32_t h1 = (uint32_t)(h & BM_MASK);
                    if (!((bm1[h1 >> 6] >> (h1 & 63U)) & 1ULL)) continue;
                    uint32_t h2 = (uint32_t)((h >> 21) & BM_MASK);
                    if (!((bm2[h2 >> 6] >> (h2 & 63U)) & 1ULL)) continue;
                    uint32_t slot = (uint32_t)(h >> 32) & ht_mask;
                    while (ht_used[slot]) {
                        if (ht[slot].lo == xlo && ht[slot].hi == xhi) {
                            uint32_t u = ht[slot].u, v = ht[slot].v;
                            if (u != i && u != j && u != k && v != i && v != j && v != k) {
                                J->w5_acc_raw++;
                                uint32_t cols[5] = { orig_idx[i], orig_idx[j], orig_idx[k], orig_idx[u], orig_idx[v] };
                                if (lbl_xor_nz_arr(C, cols, 5U)) {
                                    J->w5_harm_raw++;
                                    if (!J->has_w5_wit) { J->has_w5_wit = 1; memcpy(J->w5_wit, cols, sizeof(cols)); }
                                }
                            }
                        }
                        slot = (slot + 1U) & ht_mask;
                    }
                }
            }
        }
        J->completed_buckets++;
    }
    free(bm1); free(bm2); free(ht); free(ht_used);
    J->completed = 1;
    return NULL;
}

static int run_w5_hash(const code_t *C, uint32_t B_BITS, int n_threads, dist_res_t *R) {
    double t0 = now_sec();
    uint32_t n = C->n, NB = 1U << B_BITS, bmask = NB - 1U;
    uint32_t *cnt = calloc((size_t)NB, sizeof(uint32_t));
    uint32_t *blk_start = malloc((size_t)NB * sizeof(uint32_t));
    uint32_t *blk_end = malloc((size_t)NB * sizeof(uint32_t));
    uint32_t *cur = malloc((size_t)NB * sizeof(uint32_t));
    uint64_t *slo = malloc((size_t)n * sizeof(uint64_t));
    uint64_t *shi = malloc((size_t)n * sizeof(uint64_t));
    uint32_t *orig_idx = malloc((size_t)n * sizeof(uint32_t));
    if (!cnt || !blk_start || !blk_end || !cur || !slo || !shi || !orig_idx) {
        free(cnt); free(blk_start); free(blk_end); free(cur); free(slo); free(shi); free(orig_idx); return -1;
    }
    for (uint32_t i = 0; i < n; i++) cnt[pass_of_syn(C->syns[i].lo, C->syns[i].hi, bmask)]++;
    uint32_t acc = 0;
    for (uint32_t b = 0; b < NB; b++) { blk_start[b] = acc; cur[b] = acc; acc += cnt[b]; blk_end[b] = acc; }
    for (uint32_t i = 0; i < n; i++) {
        uint32_t pos = cur[pass_of_syn(C->syns[i].lo, C->syns[i].hi, bmask)]++;
        slo[pos] = C->syns[i].lo; shi[pos] = C->syns[i].hi; orig_idx[pos] = i;
    }
    free(cnt); free(cur);

    int nt = n_threads > 1 ? n_threads : 1;
    if (nt > 8) nt = 8;
    pthread_t th[8];
    hash_w5_job_t jobs[8];
    int created = 0, err = 0;
    for (int t = 0; t < nt; t++) {
        memset(&jobs[t], 0, sizeof(jobs[t]));
        jobs[t].C = C; jobs[t].n_buckets = NB;
        jobs[t].slo = slo; jobs[t].shi = shi; jobs[t].orig_idx = orig_idx;
        jobs[t].blk_start = blk_start; jobs[t].blk_end = blk_end;
        jobs[t].b_start = (NB * (uint32_t)t) / (uint32_t)nt;
        jobs[t].b_end = (NB * (uint32_t)(t + 1)) / (uint32_t)nt;
        int rc = pthread_create(&th[t], NULL, hash_w5_worker, &jobs[t]);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_create failed for hash_w5_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
            err = 1;
            break;
        }
        created++;
    }
    uint64_t a5 = 0, h5 = 0;
    uint32_t total_completed_buckets = 0;
    for (int t = 0; t < created; t++) {
        int rc = pthread_join(th[t], NULL);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_join failed for hash_w5_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
            err = 1;
            continue;
        }
        if (jobs[t].oom) {
            fprintf(stderr, "ERROR: OOM in hash_w5_worker[%d]\n", t);
            err = 1;
        }
        uint32_t exp_buckets = jobs[t].b_end - jobs[t].b_start;
        if (!jobs[t].completed || jobs[t].completed_buckets != exp_buckets) {
            fprintf(stderr, "ERROR: hash_w5_worker[%d] incomplete (completed=%d, buckets=%u/%u)\n",
                    t, jobs[t].completed, jobs[t].completed_buckets, exp_buckets);
            err = 1;
        }
        total_completed_buckets += jobs[t].completed_buckets;
        a5 += jobs[t].w5_acc_raw; h5 += jobs[t].w5_harm_raw;
        if (!R->has_w5_wit && jobs[t].has_w5_wit) { R->has_w5_wit = 1; memcpy(R->w5_wit, jobs[t].w5_wit, sizeof(R->w5_wit)); }
    }
    free(slo); free(shi); free(orig_idx); free(blk_start); free(blk_end);
    if (err || created != nt || total_completed_buckets != NB) {
        fprintf(stderr, "ERROR: hash_w5_worker execution failed (created=%d/%d, buckets=%u/%u)\n",
                created, nt, total_completed_buckets, NB);
        return -1;
    }
    if ((a5 % 10ULL) || (h5 % 10ULL)) return -1;
    R->w5_acc = a5 / 10ULL; R->w5_harm = h5 / 10ULL;
    R->w5_sec = now_sec() - t0;
    return 0;
}

/* ------------------------------------------------------------------------- w6 Unreduced Open-Addressing Hash Table */

typedef struct {
    uint64_t lo, hi;
    uint64_t ijk; /* 0 = empty; store (i+1) | (j<<20) | (k<<40) */
} w6_ht_slot_t;

typedef struct {
    const code_t *C;
    uint32_t NB;
    const uint64_t *slo, *shi;
    const uint32_t *orig, *bs, *be;
    uint32_t p_start, p_end;
    uint64_t w6_acc_raw, w6_harm_raw;
    int has_w6_wit; uint32_t w6_wit[6];
    int oom;
    uint32_t completed_passes;
    int completed;
} hash_w6_job_t;

static void *hash_w6_worker(void *arg) {
    hash_w6_job_t *J = (hash_w6_job_t *)arg;
    const code_t *C = J->C;
    uint32_t n = C->n, NB = J->NB, bmask = NB - 1U;
    const uint64_t *slo = J->slo, *shi = J->shi;
    const uint32_t *orig = J->orig, *bs = J->bs, *be = J->be;

    uint64_t tot_trips = ((uint64_t)n * (uint64_t)(n - 1U) / 2ULL) * (uint64_t)(n - 2U) / 3ULL;
    uint64_t approx = tot_trips / (uint64_t)NB + 4096ULL;
    size_t ht_sz = 1024U;
    while (ht_sz < (size_t)(approx * 2ULL + 1024ULL)) ht_sz <<= 1;
    uint64_t ht_mask = (uint64_t)(ht_sz - 1U);
    w6_ht_slot_t *ht = malloc(ht_sz * sizeof(w6_ht_slot_t));
    if (!ht) { J->oom = 1; return NULL; }

    for (uint32_t pass = J->p_start; pass < J->p_end; pass++) {
        memset(ht, 0, ht_sz * sizeof(w6_ht_slot_t));
        size_t inserted = 0;
        for (uint32_t i = 0; i < n; i++) {
            uint64_t ilo = slo[i], ihi = shi[i];
            for (uint32_t j = i + 1U; j < n; j++) {
                uint64_t ijlo = ilo ^ slo[j], ijhi = ihi ^ shi[j];
                uint32_t q = pass_of_syn(ijlo, ijhi, bmask) ^ pass;
                uint32_t ke = be[q];
                if (ke <= j + 1U) continue;
                uint32_t ks = bs[q];
                if (ks <= j) ks = j + 1U;
                uint64_t ij_pack = (uint64_t)(i + 1U) | ((uint64_t)j << 20);
                for (uint32_t k = ks; k < ke; k++) {
                    uint64_t xlo = ijlo ^ slo[k], xhi = ijhi ^ shi[k];
                    uint64_t slot = hash_syn(xlo, xhi) & ht_mask;
                    while (ht[slot].ijk != 0ULL) {
                        if (ht[slot].lo == xlo && ht[slot].hi == xhi) {
                            uint32_t ui = (uint32_t)((ht[slot].ijk & 0xFFFFFU) - 1U);
                            uint32_t uj = (uint32_t)((ht[slot].ijk >> 20) & 0xFFFFFU);
                            uint32_t uk = (uint32_t)((ht[slot].ijk >> 40) & 0xFFFFFU);
                            if (ui!=i && ui!=j && ui!=k && uj!=i && uj!=j && uj!=k && uk!=i && uk!=j && uk!=k) {
                                J->w6_acc_raw++;
                                uint32_t cols[6] = { orig[ui], orig[uj], orig[uk], orig[i], orig[j], orig[k] };
                                if (lbl_xor_nz_arr(C, cols, 6U)) {
                                    J->w6_harm_raw++;
                                    if (!J->has_w6_wit) { J->has_w6_wit = 1; memcpy(J->w6_wit, cols, sizeof(cols)); }
                                }
                            }
                        }
                        slot = (slot + 1ULL) & ht_mask;
                    }
                    if (++inserted * 4U >= ht_sz * 3U) {
                        fprintf(stderr, "ERROR: w6 hash table load > 0.75; increase --w6-bits\n");
                        free(ht); J->oom = 1; return NULL;
                    }
                    ht[slot] = (w6_ht_slot_t){ xlo, xhi, ij_pack | ((uint64_t)k << 40) };
                }
            }
        }
        J->completed_passes++;
    }
    free(ht);
    J->completed = 1;
    return NULL;
}

static int run_w6_unreduced_hash(const code_t *C, uint32_t B_BITS, int n_threads, dist_res_t *R) {
    double t0 = now_sec();
    uint32_t n = C->n, NB = 1U << B_BITS, bmask = NB - 1U;
    uint32_t *cnt = calloc((size_t)NB, sizeof(uint32_t));
    uint32_t *bs = malloc((size_t)NB * sizeof(uint32_t));
    uint32_t *be = malloc((size_t)NB * sizeof(uint32_t));
    uint32_t *cur = malloc((size_t)NB * sizeof(uint32_t));
    uint64_t *slo = malloc((size_t)n * sizeof(uint64_t));
    uint64_t *shi = malloc((size_t)n * sizeof(uint64_t));
    uint32_t *orig = malloc((size_t)n * sizeof(uint32_t));
    if (!cnt || !bs || !be || !cur || !slo || !shi || !orig) {
        free(cnt); free(bs); free(be); free(cur); free(slo); free(shi); free(orig); return -1;
    }
    for (uint32_t i = 0; i < n; i++) cnt[pass_of_syn(C->syns[i].lo, C->syns[i].hi, bmask)]++;
    uint32_t acc = 0;
    for (uint32_t b = 0; b < NB; b++) { bs[b] = acc; cur[b] = acc; acc += cnt[b]; be[b] = acc; }
    for (uint32_t i = 0; i < n; i++) {
        uint32_t pos = cur[pass_of_syn(C->syns[i].lo, C->syns[i].hi, bmask)]++;
        slo[pos] = C->syns[i].lo; shi[pos] = C->syns[i].hi; orig[pos] = i;
    }
    free(cnt); free(cur);

    int nt = n_threads > 1 ? n_threads : 1;
    if (nt > 8) nt = 8;
    pthread_t th[8];
    hash_w6_job_t jobs[8];
    int created = 0, err = 0;
    for (int t = 0; t < nt; t++) {
        memset(&jobs[t], 0, sizeof(jobs[t]));
        jobs[t].C = C; jobs[t].NB = NB;
        jobs[t].slo = slo; jobs[t].shi = shi; jobs[t].orig = orig; jobs[t].bs = bs; jobs[t].be = be;
        jobs[t].p_start = (NB * (uint32_t)t) / (uint32_t)nt;
        jobs[t].p_end = (NB * (uint32_t)(t + 1)) / (uint32_t)nt;
        int rc = pthread_create(&th[t], NULL, hash_w6_worker, &jobs[t]);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_create failed for hash_w6_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
            err = 1;
            break;
        }
        created++;
    }
    uint64_t a6 = 0, h6 = 0;
    uint32_t total_completed_passes = 0;
    for (int t = 0; t < created; t++) {
        int rc = pthread_join(th[t], NULL);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_join failed for hash_w6_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
            err = 1;
            continue;
        }
        if (jobs[t].oom) {
            fprintf(stderr, "ERROR: OOM/load failure in hash_w6_worker[%d]\n", t);
            err = 1;
        }
        uint32_t exp_passes = jobs[t].p_end - jobs[t].p_start;
        if (!jobs[t].completed || jobs[t].completed_passes != exp_passes) {
            fprintf(stderr, "ERROR: hash_w6_worker[%d] incomplete (completed=%d, passes=%u/%u)\n",
                    t, jobs[t].completed, jobs[t].completed_passes, exp_passes);
            err = 1;
        }
        total_completed_passes += jobs[t].completed_passes;
        a6 += jobs[t].w6_acc_raw; h6 += jobs[t].w6_harm_raw;
        if (!R->has_w6_wit && jobs[t].has_w6_wit) { R->has_w6_wit = 1; memcpy(R->w6_wit, jobs[t].w6_wit, sizeof(R->w6_wit)); }
    }
    free(slo); free(shi); free(orig); free(bs); free(be);
    if (err || created != nt || total_completed_passes != NB) {
        fprintf(stderr, "ERROR: hash_w6_worker execution failed (created=%d/%d, passes=%u/%u)\n",
                created, nt, total_completed_passes, NB);
        return -1;
    }
    if ((a6 % 10ULL) || (h6 % 10ULL)) return -1;
    R->w6_acc = a6 / 10ULL; R->w6_harm = h6 / 10ULL;
    R->w6_sec = now_sec() - t0;
    return 0;
}

/* ------------------------------------------------------------------------- w6..w7 Symmetry-Reduced Reversed-Candidate Hash MITM */

typedef struct { uint64_t lo, hi; uint32_t a, b, c, d, next; } cand_node_t;
typedef struct { uint64_t lo, hi; uint32_t head; } cand_slot_t;

#define MAX_SYM_ORBITS 128U

typedef struct {
    const code_t *C;
    uint32_t n_ko, NB, bmask;
    uint32_t rep_col[MAX_SYM_ORBITS];
    syn128_t rep_syn[MAX_SYM_ORBITS];
    uint64_t *slo[MAX_SYM_ORBITS], *shi[MAX_SYM_ORBITS];
    uint32_t *col[MAX_SYM_ORBITS], *bs[MAX_SYM_ORBITS], *be[MAX_SYM_ORBITS];
    uint32_t ns[MAX_SYM_ORBITS];
    uint32_t p_start, p_end;
    int check_w6;
    uint64_t w6_acc_hits, w6_harm_hits;
    uint64_t w7_acc_hits, w7_harm_hits;
    int has_w6_wit; uint32_t w6_wit[6];
    int has_w7_wit; uint32_t w7_wit[7];
    int oom;
    uint32_t completed_passes;
    uint64_t completed_orbits;
    int completed;
} hash_w7_job_t;

static inline void hash4_e2(uint64_t lo, uint64_t hi, uint32_t *h1, uint32_t *h2, uint32_t *h3, uint32_t *h4) {
    const uint64_t M = (1ULL << 25) - 1ULL;
    uint64_t m1 = mix64(lo ^ (hi * 0x9e3779b97f4a7c15ULL));
    uint64_t m2 = mix64(hi ^ (lo * 0xbf58476d1ce4e5b9ULL));
    *h1 = (uint32_t)(m1 & M);
    *h2 = (uint32_t)((m1 >> 25) & M);
    *h3 = (uint32_t)(m2 & M);
    *h4 = (uint32_t)((m2 >> 25) & M);
}

static void *hash_w7_worker(void *arg) {
    hash_w7_job_t *J = (hash_w7_job_t *)arg;
    const code_t *C = J->C;
    uint32_t bmask = J->bmask, n0 = J->ns[0];
    const uint64_t *slo0 = J->slo[0], *shi0 = J->shi[0];
    const uint32_t *col0 = J->col[0], *bs0 = J->bs[0], *be0 = J->be[0];

    const size_t BM_WORDS = 1ULL << (25 - 6);
    uint64_t *bm1 = malloc(BM_WORDS * sizeof(uint64_t));
    uint64_t *bm2 = malloc(BM_WORDS * sizeof(uint64_t));
    uint64_t *bm3 = malloc(BM_WORDS * sizeof(uint64_t));
    uint64_t *bm4 = malloc(BM_WORDS * sizeof(uint64_t));
    const uint32_t CBM_BITS = 22U;
    const uint64_t CBM_MASK = (1ULL << CBM_BITS) - 1ULL;
    uint64_t *cbm = malloc((1ULL << (CBM_BITS - 6U)) * sizeof(uint64_t));

    size_t ht_sz = 1U << 20;
    uint64_t ht_mask = (uint64_t)(ht_sz - 1U);
    cand_slot_t *ht = calloc(ht_sz, sizeof(cand_slot_t));
    size_t pool_cap = 262144U;
    cand_node_t *pool = malloc((pool_cap + 1U) * sizeof(cand_node_t));
    uint32_t *touched = malloc(ht_sz * sizeof(uint32_t));
    if (!bm1 || !bm2 || !bm3 || !bm4 || !cbm || !ht || !pool || !touched) {
        free(bm1); free(bm2); free(bm3); free(bm4); free(cbm); free(ht); free(pool); free(touched);
        J->oom = 1; return NULL;
    }

    for (uint32_t pass = J->p_start; pass < J->p_end; pass++) {
        memset(bm1, 0, BM_WORDS * sizeof(uint64_t));
        memset(bm2, 0, BM_WORDS * sizeof(uint64_t));
        memset(bm3, 0, BM_WORDS * sizeof(uint64_t));
        memset(bm4, 0, BM_WORDS * sizeof(uint64_t));

        for (uint32_t i = 0; i < n0; i++) {
            uint64_t ilo = slo0[i], ihi = shi0[i];
            for (uint32_t j = i + 1U; j < n0; j++) {
                uint64_t ijlo = ilo ^ slo0[j], ijhi = ihi ^ shi0[j];
                uint32_t q = pass_of_syn(ijlo, ijhi, bmask) ^ pass;
                uint32_t ke = be0[q];
                if (ke <= j + 1U) continue;
                uint32_t ks = bs0[q];
                if (ks <= j) ks = j + 1U;
                for (uint32_t k = ks; k < ke; k++) {
                    uint32_t h1, h2, h3, h4;
                    hash4_e2(ijlo ^ slo0[k], ijhi ^ shi0[k], &h1, &h2, &h3, &h4);
                    bm1[h1 >> 6] |= (1ULL << (h1 & 63U));
                    bm2[h2 >> 6] |= (1ULL << (h2 & 63U));
                    bm3[h3 >> 6] |= (1ULL << (h3 & 63U));
                    bm4[h4 >> 6] |= (1ULL << (h4 & 63U));
                }
            }
        }

        uint32_t n_cands = 0, n_touched = 0;
        memset(cbm, 0, (1ULL << (CBM_BITS - 6U)) * sizeof(uint64_t));
        for (uint32_t o = 0; o < J->n_ko; o++) {
            uint32_t ns = J->ns[o];
            if (ns < 5U) { J->completed_orbits++; continue; }
            const uint64_t *slo = J->slo[o], *shi = J->shi[o];
            const uint32_t *col = J->col[o], *bs = J->bs[o], *be = J->be[o];
            uint64_t rlo = J->rep_syn[o].lo, rhi = J->rep_syn[o].hi;
            uint32_t rcol = J->rep_col[o];

            if (J->check_w6) {
                for (uint32_t b = 0; b < ns; b++) {
                    if (col[b] == rcol) continue;
                    uint64_t rblo = rlo ^ slo[b], rbhi = rhi ^ shi[b];
                    uint32_t q = pass_of_syn(rblo, rbhi, bmask) ^ pass;
                    uint32_t ce = be[q];
                    if (ce <= b + 1U) continue;
                    uint32_t cs = bs[q];
                    if (cs <= b) cs = b + 1U;
                    for (uint32_t c = cs; c < ce; c++) {
                        if (col[c] == rcol) continue;
                        uint64_t xlo = rblo ^ slo[c], xhi = rbhi ^ shi[c];
                        uint32_t h1, h2, h3, h4;
                        hash4_e2(xlo, xhi, &h1, &h2, &h3, &h4);
                        if (!((bm1[h1 >> 6] >> (h1 & 63U)) & 1ULL)) continue;
                        if (!((bm2[h2 >> 6] >> (h2 & 63U)) & 1ULL)) continue;
                        if (!((bm3[h3 >> 6] >> (h3 & 63U)) & 1ULL)) continue;
                        if (!((bm4[h4 >> 6] >> (h4 & 63U)) & 1ULL)) continue;
                        if ((size_t)n_cands + 2U >= pool_cap) {
                            pool_cap *= 2U;
                            cand_node_t *np = realloc(pool, (pool_cap + 1U) * sizeof(cand_node_t));
                            if (!np) { free(bm1); free(bm2); free(bm3); free(bm4); free(cbm); free(ht); free(pool); free(touched); J->oom = 1; return NULL; }
                            pool = np;
                        }
                        uint64_t ch = hash_syn(xlo, xhi);
                        uint64_t cb = ch & CBM_MASK;
                        cbm[cb >> 6] |= (1ULL << (cb & 63U));
                        uint32_t slot = (uint32_t)(ch & ht_mask);
                        while (ht[slot].head != 0U && !(ht[slot].lo == xlo && ht[slot].hi == xhi)) slot = (slot + 1U) & (uint32_t)ht_mask;
                        uint32_t nid = ++n_cands;
                        pool[nid] = (cand_node_t){ xlo, xhi, rcol, col[b], col[c], 0xFFFFFFFFU, ht[slot].head };
                        if (ht[slot].head == 0U) {
                            if ((size_t)n_touched * 4U >= ht_sz * 3U) {
                                free(bm1); free(bm2); free(bm3); free(bm4); free(cbm); free(ht); free(pool); free(touched); J->oom = 1; return NULL;
                            }
                            ht[slot].lo = xlo; ht[slot].hi = xhi; touched[n_touched++] = slot;
                        }
                        ht[slot].head = nid;
                    }
                }
            }

            for (uint32_t b = 0; b < ns; b++) {
                if (col[b] == rcol) continue;
                uint64_t rblo = rlo ^ slo[b], rbhi = rhi ^ shi[b];
                for (uint32_t c = b + 1U; c < ns; c++) {
                    if (col[c] == rcol) continue;
                    uint64_t rbclo = rblo ^ slo[c], rbchi = rbhi ^ shi[c];
                    uint32_t q = pass_of_syn(rbclo, rbchi, bmask) ^ pass;
                    uint32_t de = be[q];
                    if (de <= c + 1U) continue;
                    uint32_t ds = bs[q];
                    if (ds <= c) ds = c + 1U;
                    for (uint32_t d = ds; d < de; d++) {
                        if (col[d] == rcol) continue;
                        uint64_t xlo = rbclo ^ slo[d], xhi = rbchi ^ shi[d];
                        uint32_t h1, h2, h3, h4;
                        hash4_e2(xlo, xhi, &h1, &h2, &h3, &h4);
                        if (!((bm1[h1 >> 6] >> (h1 & 63U)) & 1ULL)) continue;
                        if (!((bm2[h2 >> 6] >> (h2 & 63U)) & 1ULL)) continue;
                        if (!((bm3[h3 >> 6] >> (h3 & 63U)) & 1ULL)) continue;
                        if (!((bm4[h4 >> 6] >> (h4 & 63U)) & 1ULL)) continue;
                        if ((size_t)n_cands + 2U >= pool_cap) {
                            pool_cap *= 2U;
                            cand_node_t *np = realloc(pool, (pool_cap + 1U) * sizeof(cand_node_t));
                            if (!np) { free(bm1); free(bm2); free(bm3); free(bm4); free(cbm); free(ht); free(pool); free(touched); J->oom = 1; return NULL; }
                            pool = np;
                        }
                        uint64_t ch = hash_syn(xlo, xhi);
                        uint64_t cb = ch & CBM_MASK;
                        cbm[cb >> 6] |= (1ULL << (cb & 63U));
                        uint32_t slot = (uint32_t)(ch & ht_mask);
                        while (ht[slot].head != 0U && !(ht[slot].lo == xlo && ht[slot].hi == xhi)) slot = (slot + 1U) & (uint32_t)ht_mask;
                        uint32_t nid = ++n_cands;
                        pool[nid] = (cand_node_t){ xlo, xhi, rcol, col[b], col[c], col[d], ht[slot].head };
                        if (ht[slot].head == 0U) {
                            if ((size_t)n_touched * 4U >= ht_sz * 3U) {
                                free(bm1); free(bm2); free(bm3); free(bm4); free(cbm); free(ht); free(pool); free(touched); J->oom = 1; return NULL;
                            }
                            ht[slot].lo = xlo; ht[slot].hi = xhi; touched[n_touched++] = slot;
                        }
                        ht[slot].head = nid;
                    }
                }
            }
            J->completed_orbits++;
        }

        if (n_cands > 0) {
            for (uint32_t i = 0; i < n0; i++) {
                uint64_t ilo = slo0[i], ihi = shi0[i];
                for (uint32_t j = i + 1U; j < n0; j++) {
                    uint64_t ijlo = ilo ^ slo0[j], ijhi = ihi ^ shi0[j];
                    uint32_t q = pass_of_syn(ijlo, ijhi, bmask) ^ pass;
                    uint32_t ke = be0[q];
                    if (ke <= j + 1U) continue;
                    uint32_t ks = bs0[q];
                    if (ks <= j) ks = j + 1U;
                    for (uint32_t k = ks; k < ke; k++) {
                        uint64_t xlo = ijlo ^ slo0[k], xhi = ijhi ^ shi0[k];
                        uint64_t ch = hash_syn(xlo, xhi);
                        uint64_t cb = ch & CBM_MASK;
                        if (!((cbm[cb >> 6] >> (cb & 63U)) & 1ULL)) continue;
                        uint32_t slot = (uint32_t)(ch & ht_mask);
                        while (ht[slot].head != 0U) {
                            if (ht[slot].lo == xlo && ht[slot].hi == xhi) {
                                uint32_t oi = col0[i], oj = col0[j], ok = col0[k];
                                for (uint32_t cid = ht[slot].head; cid != 0U; cid = pool[cid].next) {
                                    uint32_t ca = pool[cid].a, cbb = pool[cid].b, cc = pool[cid].c, cd = pool[cid].d;
                                    if (cd == 0xFFFFFFFFU) {
                                        if (oi!=ca && oj!=ca && ok!=ca && oi!=cbb && oj!=cbb && ok!=cbb && oi!=cc && oj!=cc && ok!=cc) {
                                            J->w6_acc_hits++;
                                            uint32_t cols[6] = { ca, cbb, cc, oi, oj, ok };
                                            if (lbl_xor_nz_arr(C, cols, 6U)) {
                                                J->w6_harm_hits++;
                                                if (!J->has_w6_wit) { J->has_w6_wit = 1; memcpy(J->w6_wit, cols, sizeof(cols)); }
                                            }
                                        }
                                    } else {
                                        if (oi!=ca && oj!=ca && ok!=ca && oi!=cbb && oj!=cbb && ok!=cbb &&
                                            oi!=cc && oj!=cc && ok!=cc && oi!=cd && oj!=cd && ok!=cd) {
                                            J->w7_acc_hits++;
                                            uint32_t cols[7] = { ca, cbb, cc, cd, oi, oj, ok };
                                            if (lbl_xor_nz_arr(C, cols, 7U)) {
                                                J->w7_harm_hits++;
                                                if (!J->has_w7_wit) { J->has_w7_wit = 1; memcpy(J->w7_wit, cols, sizeof(cols)); }
                                            }
                                        }
                                    }
                                }
                                break;
                            }
                            slot = (slot + 1U) & (uint32_t)ht_mask;
                        }
                    }
                }
            }
            for (uint32_t t = 0; t < n_touched; t++) ht[touched[t]].head = 0U;
        }
        J->completed_passes++;
    }
    free(bm1); free(bm2); free(bm3); free(bm4); free(cbm); free(ht); free(pool); free(touched);
    J->completed = 1;
    return NULL;
}

static int run_w67_sym_hash(const code_t *C, uint32_t B_BITS, int check_w6, int n_threads, dist_res_t *R) {
    if (!C->aut_verified || C->n_orbits == 0 || C->n_orbits > MAX_SYM_ORBITS) return -1;
    double t0 = now_sec();
    uint32_t NB = 1U << B_BITS, bmask = NB - 1U;
    hash_w7_job_t proto;
    memset(&proto, 0, sizeof(proto));
    proto.C = C; proto.n_ko = C->n_orbits; proto.NB = NB; proto.bmask = bmask; proto.check_w6 = check_w6;
    for (uint32_t o = 0; o < C->n_orbits; o++) {
        uint32_t base = C->orb_start[o], ns = C->n - base;
        proto.ns[o] = ns;
        proto.rep_col[o] = C->orb_order[base];
        proto.rep_syn[o] = C->syns[proto.rep_col[o]];
        uint32_t *cnt = calloc((size_t)NB, sizeof(uint32_t));
        uint32_t *cur = malloc((size_t)NB * sizeof(uint32_t));
        proto.bs[o] = malloc((size_t)NB * sizeof(uint32_t));
        proto.be[o] = malloc((size_t)NB * sizeof(uint32_t));
        proto.slo[o] = malloc((size_t)ns * sizeof(uint64_t));
        proto.shi[o] = malloc((size_t)ns * sizeof(uint64_t));
        proto.col[o] = malloc((size_t)ns * sizeof(uint32_t));
        if (!cnt || !cur || !proto.bs[o] || !proto.be[o] || !proto.slo[o] || !proto.shi[o] || !proto.col[o]) {
            free(cnt); free(cur);
            for (uint32_t q = 0; q <= o; q++) { free(proto.bs[q]); free(proto.be[q]); free(proto.slo[q]); free(proto.shi[q]); free(proto.col[q]); }
            return -1;
        }
        for (uint32_t i = 0; i < ns; i++) {
            uint32_t c = C->orb_order[base + i];
            cnt[pass_of_syn(C->syns[c].lo, C->syns[c].hi, bmask)]++;
        }
        uint32_t acc = 0;
        for (uint32_t b = 0; b < NB; b++) { proto.bs[o][b] = acc; cur[b] = acc; acc += cnt[b]; proto.be[o][b] = acc; }
        for (uint32_t i = 0; i < ns; i++) {
            uint32_t c = C->orb_order[base + i];
            uint32_t pos = cur[pass_of_syn(C->syns[c].lo, C->syns[c].hi, bmask)]++;
            proto.slo[o][pos] = C->syns[c].lo; proto.shi[o][pos] = C->syns[c].hi; proto.col[o][pos] = c;
        }
        free(cnt); free(cur);
    }

    int nt = n_threads > 1 ? n_threads : 1;
    if (nt > 8) nt = 8;
    pthread_t th[8];
    hash_w7_job_t jobs[8];
    int created = 0, err = 0;
    for (int t = 0; t < nt; t++) {
        jobs[t] = proto;
        jobs[t].p_start = (NB * (uint32_t)t) / (uint32_t)nt;
        jobs[t].p_end = (NB * (uint32_t)(t + 1)) / (uint32_t)nt;
        int rc = pthread_create(&th[t], NULL, hash_w7_worker, &jobs[t]);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_create failed for hash_w7_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
            err = 1;
            break;
        }
        created++;
    }
    uint64_t a6 = 0, h6 = 0, a7 = 0, h7 = 0;
    uint32_t total_completed_passes = 0;
    uint64_t total_completed_orbits = 0;
    for (int t = 0; t < created; t++) {
        int rc = pthread_join(th[t], NULL);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_join failed for hash_w7_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
            err = 1;
            continue;
        }
        if (jobs[t].oom) {
            fprintf(stderr, "ERROR: OOM/load failure in hash_w7_worker[%d]\n", t);
            err = 1;
        }
        uint32_t exp_passes = jobs[t].p_end - jobs[t].p_start;
        uint64_t exp_orbits = (uint64_t)exp_passes * (uint64_t)C->n_orbits;
        if (!jobs[t].completed || jobs[t].completed_passes != exp_passes || jobs[t].completed_orbits != exp_orbits) {
            fprintf(stderr, "ERROR: hash_w7_worker[%d] incomplete (completed=%d, passes=%u/%u, orbits=%" PRIu64 "/%" PRIu64 ")\n",
                    t, jobs[t].completed, jobs[t].completed_passes, exp_passes, jobs[t].completed_orbits, exp_orbits);
            err = 1;
        }
        total_completed_passes += jobs[t].completed_passes;
        total_completed_orbits += jobs[t].completed_orbits;
        a6 += jobs[t].w6_acc_hits; h6 += jobs[t].w6_harm_hits;
        a7 += jobs[t].w7_acc_hits; h7 += jobs[t].w7_harm_hits;
        if (!R->has_w6_wit && jobs[t].has_w6_wit) { R->has_w6_wit = 1; memcpy(R->w6_wit, jobs[t].w6_wit, sizeof(R->w6_wit)); }
        if (!R->has_w7_wit && jobs[t].has_w7_wit) { R->has_w7_wit = 1; memcpy(R->w7_wit, jobs[t].w7_wit, sizeof(R->w7_wit)); }
    }
    for (uint32_t o = 0; o < C->n_orbits; o++) {
        free(proto.bs[o]); free(proto.be[o]); free(proto.slo[o]); free(proto.shi[o]); free(proto.col[o]);
    }
    uint64_t expected_total_orbits = (uint64_t)NB * (uint64_t)C->n_orbits;
    if (err || created != nt || total_completed_passes != NB || total_completed_orbits != expected_total_orbits) {
        fprintf(stderr, "ERROR: hash_w7_worker execution failed (created=%d/%d, passes=%u/%u, orbits=%" PRIu64 "/%" PRIu64 ")\n",
                created, nt, total_completed_passes, NB, total_completed_orbits, expected_total_orbits);
        return -1;
    }
    if (check_w6) { R->w6_acc = a6; R->w6_harm = h6; R->w6_sym_reduced = 1; }
    R->w7_acc = a7; R->w7_harm = h7; R->w7_sym_reduced = 1;
    R->w7_sec = now_sec() - t0;
    return 0;
}

/* ------------------------------------------------------------------------- Raw witness & raw-bin */

static int verify_raw_witness(const code_t *C, const uint32_t *wit, uint32_t w, uint32_t *out_lbl_wt) {
    if (w == 0 || w > 16U) return -1;
    for (uint32_t a = 0; a < w; a++) {
        if (wit[a] >= C->n) return -1;
        for (uint32_t b = a + 1U; b < w; b++) if (wit[a] == wit[b]) return -1;
    }
    for (uint32_t r = 0; r < C->r_chk; r++) {
        const uint64_t *row = C->G0_kept + (size_t)r * C->nw_kept;
        int parity = 0;
        for (uint32_t a = 0; a < w; a++) parity ^= get_bit(row, wit[a]);
        if (parity != 0) return -1;
    }
    uint32_t lwt = 0;
    for (uint32_t r = 0; r < C->k; r++) {
        const uint64_t *row = C->G1_kept + (size_t)r * C->nw_kept;
        int parity = 0;
        for (uint32_t a = 0; a < w; a++) parity ^= get_bit(row, wit[a]);
        if (parity) lwt++;
    }
    if (out_lbl_wt) *out_lbl_wt = lwt;
    return (lwt > 0) ? 0 : -1;
}

static int load_raw_bin(const char *path, code_t *C) {
    memset(C, 0, sizeof(*C));
    FILE *fp = fopen(path, "rb");
    if (!fp) return -1;
    uint32_t hdr[4];
    if (fread(hdr, sizeof(uint32_t), 4, fp) != 4) { fclose(fp); return -1; }
    if (hdr[0] != 0x4D534435U || hdr[1] == 0 || hdr[1] > 500000U || hdr[2] == 0 || hdr[3] == 0 || hdr[3] > 128U) {
        fclose(fp); return -1;
    }
    C->n = hdr[1]; C->k = hdr[2]; C->r_chk = hdr[3];
    C->nw_lbl = ((size_t)C->k + 63U) / 64U;
    C->syns = malloc((size_t)C->n * sizeof(syn128_t));
    C->col_labels = malloc((size_t)C->n * C->nw_lbl * sizeof(uint64_t));
    if (!C->syns || !C->col_labels) { free_code(C); fclose(fp); return -1; }
    for (uint32_t i = 0; i < C->n; i++) {
        uint64_t s[2];
        if (fread(s, sizeof(uint64_t), 2, fp) != 2) { free_code(C); fclose(fp); return -1; }
        C->syns[i] = (syn128_t){ s[0], s[1] };
    }
    if (fread(C->col_labels, sizeof(uint64_t), (size_t)C->n * C->nw_lbl, fp) != (size_t)C->n * C->nw_lbl) {
        free_code(C); fclose(fp); return -1;
    }
    fclose(fp);
    return 0;
}

/* ------------------------------------------------------------------------- Main */

int main(int argc, char **argv) {
    const char *design_path = NULL;
    const char *raw_bin_path = NULL;
    const char *json_out = NULL;
    int max_weight = 6;
    int n_threads = 3;
    uint32_t n_passes = 8U;
    uint32_t w5_bits = 7U;
    uint32_t w6_bits = 10U;
    uint32_t w7_bits = 12U;
    int tamper_w4 = 0, tamper_w6 = 0, tamper_w7 = 0;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--design") == 0 && i + 1 < argc) design_path = argv[++i];
        else if (strcmp(argv[i], "--raw-bin") == 0 && i + 1 < argc) raw_bin_path = argv[++i];
        else if (strcmp(argv[i], "--json-out") == 0 && i + 1 < argc) json_out = argv[++i];
        else if (strcmp(argv[i], "--max-weight") == 0 && i + 1 < argc) max_weight = atoi(argv[++i]);
        else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) n_threads = atoi(argv[++i]);
        else if (strcmp(argv[i], "--passes") == 0 && i + 1 < argc) n_passes = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--w5-bits") == 0 && i + 1 < argc) w5_bits = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--w6-bits") == 0 && i + 1 < argc) w6_bits = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--w7-bits") == 0 && i + 1 < argc) w7_bits = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--tamper-w4") == 0) tamper_w4 = 1;
        else if (strcmp(argv[i], "--tamper-w6") == 0) tamper_w6 = 1;
        else if (strcmp(argv[i], "--tamper-w7") == 0) tamper_w7 = 1;
        else { fprintf(stderr, "ERROR: unknown arg %s\n", argv[i]); return 2; }
    }
    if ((!design_path && !raw_bin_path) || (design_path && raw_bin_path) ||
        n_threads < 1 || n_threads > 8 || n_passes == 0 || (n_passes & (n_passes - 1U)) != 0U) {
        fprintf(stderr, "ERROR: invalid arguments\n");
        return 2;
    }

    double t_all = now_sec();
    code_t C;
    design_t D;
    memset(&D, 0, sizeof(D));
    double build_sec = 0.0;

    if (design_path) {
        if (load_design(design_path, &D) != 0) return 1;
        double tb = now_sec();
        if (build_code_engine2(&D, &C) != 0) { free_design(&D); return 1; }
        if (verify_aut_e2(&D, &C) != 0) { free_code(&C); free_design(&D); return 1; }
        build_sec = now_sec() - tb;
    } else {
        if (load_raw_bin(raw_bin_path, &C) != 0) return 1;
    }

    if (tamper_w4 && C.n >= 4U) {
        C.syns[3].lo = C.syns[0].lo ^ C.syns[1].lo ^ C.syns[2].lo;
        C.syns[3].hi = C.syns[0].hi ^ C.syns[1].hi ^ C.syns[2].hi;
        C.col_labels[3 * C.nw_lbl] ^= 1ULL;
    }
    if (tamper_w6 && C.n >= 6U) {
        uint64_t lo = 0, hi = 0;
        for (uint32_t j = 0; j < 5U; j++) { lo ^= C.syns[j].lo; hi ^= C.syns[j].hi; }
        C.syns[5].lo = lo; C.syns[5].hi = hi;
        C.col_labels[5 * C.nw_lbl] ^= 1ULL;
    }
    if (tamper_w7 && C.n >= 7U) {
        uint32_t idxs[7];
        for (uint32_t j = 0; j < 7U; j++) idxs[j] = C.aut_verified ? C.orb_order[j] : j;
        uint64_t lo = 0, hi = 0;
        for (uint32_t j = 0; j < 6U; j++) { lo ^= C.syns[idxs[j]].lo; hi ^= C.syns[idxs[j]].hi; }
        C.syns[idxs[6]].lo = lo; C.syns[idxs[6]].hi = hi;
        C.col_labels[(size_t)idxs[6] * C.nw_lbl] ^= 1ULL;
    }

    dist_res_t R;
    memset(&R, 0, sizeof(R));
    if (run_w1_to_w4_hash(&C, n_passes, n_threads, &R) != 0) { free_code(&C); free_design(&D); return 1; }

    int ran_w5 = 0, ran_w6 = 0, ran_w7 = 0;
    if (max_weight >= 5 && R.w1_harm == 0 && R.w2_harm == 0 && R.w3_harm == 0 && R.w4_harm == 0) {
        if (run_w5_hash(&C, w5_bits, n_threads, &R) != 0) { free_code(&C); free_design(&D); return 1; }
        ran_w5 = 1;
    }
    if (max_weight == 6 && ran_w5 && R.w5_harm == 0) {
        if (run_w6_unreduced_hash(&C, w6_bits, n_threads, &R) != 0) { free_code(&C); free_design(&D); return 1; }
        ran_w6 = 1;
    } else if (max_weight >= 7 && ran_w5 && R.w5_harm == 0) {
        if (run_w67_sym_hash(&C, w7_bits, 1, n_threads, &R) != 0) { free_code(&C); free_design(&D); return 1; }
        ran_w6 = 1;
        ran_w7 = 1;
    }

    uint32_t wit_cols[16];
    uint32_t wit_len = 0, wit_lbl_wt = 0;
    int wit_verified = 0;
    if (design_path && D.n_F == 8U && !tamper_w4 && !tamper_w6 && !tamper_w7) {
        uint32_t size = 1U << (uint32_t)D.L;
        for (uint32_t i = 0; i < 8U; i++) {
            uint32_t x = D.F_pts[i];
            int inQ = 0;
            for (uint32_t q = 0; q < D.n_Q; q++) if (D.Q_pts[q] == x) { inQ = 1; break; }
            if (inQ) continue;
            int hp = -1;
            for (uint32_t p = 0; p < D.n_P; p++) if (D.P_pts[p] == x) { hp = (int)D.h_bits[p]; break; }
            if (hp < 0) { wit_len = 0; break; }
            uint32_t coord = (uint32_t)(1 - hp) * size + x;
            int found_j = -1;
            for (uint32_t j = 0; j < C.n; j++) if (C.kept_coords[j] == coord) { found_j = (int)j; break; }
            if (found_j < 0) { wit_len = 0; break; }
            wit_cols[wit_len++] = (uint32_t)found_j;
        }
        if (wit_len > 0 && verify_raw_witness(&C, wit_cols, wit_len, &wit_lbl_wt) == 0) wit_verified = 1;
    }

    double total_sec = now_sec() - t_all;
    FILE *out = json_out ? fopen(json_out, "wb") : stdout;
    if (!out) { free_code(&C); free_design(&D); return 1; }

    int d_ge_5 = (R.w1_harm == 0 && R.w2_harm == 0 && R.w3_harm == 0 && R.w4_harm == 0);
    int d_ge_6 = (d_ge_5 && ran_w5 && R.w5_harm == 0);
    int d_ge_7 = (d_ge_6 && ran_w6 && R.w6_harm == 0);
    int d_ge_8 = (d_ge_7 && ran_w7 && R.w7_harm == 0);

    fprintf(out, "{\n");
    fprintf(out, "  \"engine\": \"msd_phase7_verify_hash\",\n");
    fprintf(out, "  \"algorithm\": \"lagrange_bq_or_reversed_rref_plus_open_addressing_hash_and_reversed_cand_mitm\",\n");
    fprintf(out, "  \"n\": %u,\n  \"k\": %u,\n  \"r_chk\": %u,\n", C.n, C.k, C.r_chk);
    if (design_path) fprintf(out, "  \"L\": %d,\n  \"r\": %d,\n  \"s\": %d,\n", D.L, D.r, D.s);
    fprintf(out, "  \"aut_group_verified\": %s,\n", C.aut_verified ? "true" : "false");
    fprintf(out, "  \"aut_field_bits\": %d,\n", design_path ? D.aut_field_bits : 0);
    fprintf(out, "  \"aut_group_order\": %u,\n  \"max_kept_orbit_size\": %u,\n  \"aut_kept_orbits\": %u,\n",
            C.aut_order, C.max_kept_orbit_size, C.n_orbits);
    fprintf(out, "  \"tamper_w4\": %s,\n  \"tamper_w6\": %s,\n  \"tamper_w7\": %s,\n",
            tamper_w4 ? "true" : "false", tamper_w6 ? "true" : "false", tamper_w7 ? "true" : "false");
    fprintf(out, "  \"max_weight_requested\": %d,\n", max_weight);
    fprintf(out, "  \"ran_w5\": %s,\n  \"ran_w6\": %s,\n  \"ran_w7\": %s,\n",
            ran_w5 ? "true" : "false", ran_w6 ? "true" : "false", ran_w7 ? "true" : "false");
    fprintf(out, "  \"w6_sym_reduced\": %s,\n  \"w7_sym_reduced\": %s,\n",
            R.w6_sym_reduced ? "true" : "false", R.w7_sym_reduced ? "true" : "false");
    fprintf(out, "  \"w1_accepted\": %" PRIu64 ",\n  \"w1_harmful\": %" PRIu64 ",\n", R.w1_acc, R.w1_harm);
    fprintf(out, "  \"w2_accepted\": %" PRIu64 ",\n  \"w2_harmful\": %" PRIu64 ",\n", R.w2_acc, R.w2_harm);
    fprintf(out, "  \"w3_accepted\": %" PRIu64 ",\n  \"w3_harmful\": %" PRIu64 ",\n", R.w3_acc, R.w3_harm);
    fprintf(out, "  \"w4_accepted\": %" PRIu64 ",\n  \"w4_harmful\": %" PRIu64 ",\n", R.w4_acc, R.w4_harm);
    fprintf(out, "  \"w5_accepted\": %" PRIu64 ",\n  \"w5_harmful\": %" PRIu64 ",\n", R.w5_acc, R.w5_harm);
    fprintf(out, "  \"w6_accepted\": %" PRIu64 ",\n  \"w6_harmful\": %" PRIu64 ",\n", R.w6_acc, R.w6_harm);
    fprintf(out, "  \"w7_accepted\": %" PRIu64 ",\n  \"w7_harmful\": %" PRIu64 ",\n", R.w7_acc, R.w7_harm);
    fprintf(out, "  \"d_ge_5\": %s,\n  \"d_ge_6\": %s,\n  \"d_ge_7\": %s,\n  \"d_ge_8\": %s,\n",
            d_ge_5 ? "true" : "false", d_ge_6 ? "true" : "false", d_ge_7 ? "true" : "false", d_ge_8 ? "true" : "false");
    if (R.has_w6_wit) fprintf(out, "  \"w6_harmful_witness\": [%u, %u, %u, %u, %u, %u],\n",
                              R.w6_wit[0], R.w6_wit[1], R.w6_wit[2], R.w6_wit[3], R.w6_wit[4], R.w6_wit[5]);
    else fprintf(out, "  \"w6_harmful_witness\": null,\n");
    if (R.has_w7_wit) fprintf(out, "  \"w7_harmful_witness\": [%u, %u, %u, %u, %u, %u, %u],\n",
                              R.w7_wit[0], R.w7_wit[1], R.w7_wit[2], R.w7_wit[3], R.w7_wit[4], R.w7_wit[5], R.w7_wit[6]);
    else fprintf(out, "  \"w7_harmful_witness\": null,\n");
    fprintf(out, "  \"explicit_witness_verified\": %s,\n", wit_verified ? "true" : "false");
    fprintf(out, "  \"explicit_witness_weight\": %u,\n  \"explicit_witness_label_weight\": %u,\n",
            wit_verified ? wit_len : 0U, wit_verified ? wit_lbl_wt : 0U);
    fprintf(out, "  \"explicit_witness_cols\": [");
    if (wit_verified) for (uint32_t i = 0; i < wit_len; i++) fprintf(out, "%s%u", i ? ", " : "", wit_cols[i]);
    fprintf(out, "],\n");
    fprintf(out, "  \"timings_sec\": {\n");
    fprintf(out, "    \"build\": %.3f,\n    \"w1_to_w4\": %.3f,\n    \"w5\": %.3f,\n    \"w6\": %.3f,\n    \"w7\": %.3f,\n    \"total\": %.3f\n  }\n}\n",
            build_sec, R.w1_4_sec, R.w5_sec, R.w6_sec, R.w7_sec, total_sec);

    if (json_out) fclose(out);
    free_code(&C); free_design(&D);
    return 0;
}
