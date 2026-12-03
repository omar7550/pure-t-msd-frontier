/*
 * msd_phase7_verify_mitm.c — Engine 1 (Full Gauss-Jordan + LSD Radix Sort & Prefix Binary Search)
 *
 * Independent exact C11 verifier for Phase 7 weighted Reed-Muller (u | u+v) magic-state factories
 * with quadratic B = RM(2, L), 2r + 2 < L, supporting exact distance verification up to d_Z = 8
 * (exhaustive w1..w6 unreduced, plus matrix-verified full-field or hyperplane GF(2^M) automorphism-
 * reduced w6..w7 up to 128 orbits).
 *
 * Algorithm (Engine 1):
 *   1. Rebuilds raw parent W = {(a, a+b) : a in RM(r,L), b in RM(2,L)} directly from design JSON
 *      (L, r, s, points_P, copies_h_bits, double_puncture_Q).
 *   2. Performs full-matrix bitpacked GF(2) Gauss-Jordan elimination on W|_Pi (keeping all 2^(L+1)
 *      columns in lockstep) to construct [G_1; G_0] with G_1|_Pi = I_k and G_0|_Pi = 0.
 *   3. Direct bitpacked kept-column moment verification: 100% singles, 100% pairs, and 100% ALL
 *      C(N, 3) triples when N <= 700 (else all (G_0,G_0,G_0) + 1,000,000 stratified triples).
 *   4. Optional direct matrix verification of any declared GF(2^L) automorphism group directly on
 *      G_0_kept and [G_1_kept; G_0_kept] row spaces (zero trust in design metadata).
 *   5. Exact w1..w4 via partitioned LSD radix sort & sweep; exact w5 via sorted pair arrays +
 *      prefix binary search; exact w6 (unreduced) via compact partitioned LSD radix sort & sweep;
 *      exact w6..w7 (with matrix-verified automorphism group) via orbit-ordered 16-bit bucket-sorted
 *      triple arrays + 4-bitmap filter + 16-bit prefix binary search.
 *   6. Raw-matrix verification of an explicit harmful witness e: G_0 e == 0 and G_1 e != 0.
 *   7. Supports --raw-bin regression mode and --tamper-w4 / --tamper-w6 / --tamper-w7 controls.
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

typedef struct {
    uint64_t lo;
    uint64_t hi;
    uint32_t i;
    uint32_t j;
} pair_t;

typedef struct {
    uint64_t key;
    uint64_t ijk;
} trip16_t;

typedef struct {
    uint64_t lo;
    uint64_t hi;
    uint64_t ijk;
} trip24_t;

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

static inline int syn_is_zero(syn128_t s) { return (s.lo | s.hi) == 0ULL; }
static inline int syn_cmp(syn128_t a, syn128_t b) {
    if (a.hi != b.hi) return (a.hi < b.hi) ? -1 : 1;
    if (a.lo != b.lo) return (a.lo < b.lo) ? -1 : 1;
    return 0;
}

/* Engine 1 linear bucket homomorphism (distinct from Engine 2) */
static inline uint32_t bucket_e1(uint64_t lo, uint64_t hi, uint32_t bmask) {
    return (uint32_t)((lo ^ (hi << 1) ^ (hi >> 11) ^ (lo >> 29)) & (uint64_t)bmask);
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
static uint32_t popcount_words(const uint64_t *w, size_t nw) {
    uint32_t acc = 0;
    for (size_t i = 0; i < nw; i++) acc += (uint32_t)__builtin_popcountll(w[i]);
    return acc;
}
static uint32_t popcount_and2(const uint64_t *a, const uint64_t *b, size_t nw) {
    uint32_t acc = 0;
    for (size_t i = 0; i < nw; i++) acc += (uint32_t)__builtin_popcountll(a[i] & b[i]);
    return acc;
}
static uint32_t popcount_and3(const uint64_t *a, const uint64_t *b, const uint64_t *c, size_t nw) {
    uint32_t acc = 0;
    for (size_t i = 0; i < nw; i++) acc += (uint32_t)__builtin_popcountll(a[i] & b[i] & c[i]);
    return acc;
}

static uint32_t gf_mul_L(uint32_t a, uint32_t b, int L, uint32_t poly) {
    uint32_t res = 0;
    uint32_t top = 1U << (uint32_t)L;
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
    free(D->P_pts);
    free(D->h_bits);
    free(D->Q_pts);
    free(D->F_pts);
    memset(D, 0, sizeof(*D));
}

static char *read_entire_file(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        fprintf(stderr, "ERROR: cannot open %s: %s\n", path, strerror(errno));
        return NULL;
    }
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

static const char *find_json_key(const char *json, const char *key) {
    char pat[128];
    int n = snprintf(pat, sizeof(pat), "\"%s\"", key);
    if (n <= 0 || (size_t)n >= sizeof(pat)) return NULL;
    const char *p = strstr(json, pat);
    if (!p) return NULL;
    p += (size_t)n;
    while (*p && isspace((unsigned char)*p)) p++;
    if (*p != ':') return NULL;
    p++;
    while (*p && isspace((unsigned char)*p)) p++;
    return p;
}

static int parse_json_int(const char *json, const char *key, int *out) {
    const char *p = find_json_key(json, key);
    if (!p) return -1;
    char *end = NULL;
    errno = 0;
    long v = strtol(p, &end, 10);
    if (errno != 0 || end == p || v < -1000000L || v > 1000000000L) return -1;
    *out = (int)v;
    return 0;
}

static int parse_json_u32_array(const char *json, const char *key, uint32_t **out_arr, uint32_t *out_len) {
    const char *p = find_json_key(json, key);
    if (!p || *p != '[') return -1;
    p++;
    size_t cap = 64, len = 0;
    uint32_t *arr = malloc(cap * sizeof(uint32_t));
    if (!arr) return -1;
    while (*p) {
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == ']') { *out_arr = arr; *out_len = (uint32_t)len; return 0; }
        char *end = NULL;
        errno = 0;
        unsigned long v = strtoul(p, &end, 10);
        if (errno != 0 || end == p || v > 0xFFFFFFFFUL) { free(arr); return -1; }
        if (len == cap) {
            cap *= 2U;
            uint32_t *na = realloc(arr, cap * sizeof(uint32_t));
            if (!na) { free(arr); return -1; }
            arr = na;
        }
        arr[len++] = (uint32_t)v;
        p = end;
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == ',') p++;
        else if (*p != ']') { free(arr); return -1; }
    }
    free(arr);
    return -1;
}

static int parse_json_bitstring(const char *json, const char *key, uint8_t **out_bits, uint32_t expected_len) {
    const char *p = find_json_key(json, key);
    if (!p || *p != '"') return -1;
    p++;
    uint8_t *bits = malloc((size_t)(expected_len > 0 ? expected_len : 1U));
    if (!bits) return -1;
    for (uint32_t i = 0; i < expected_len; i++) {
        if (p[i] != '0' && p[i] != '1') { free(bits); return -1; }
        bits[i] = (uint8_t)(p[i] - '0');
    }
    if (p[expected_len] != '"') { free(bits); return -1; }
    *out_bits = bits;
    return 0;
}

static int load_design(const char *path, design_t *D) {
    memset(D, 0, sizeof(*D));
    char *json = read_entire_file(path);
    if (!json) return -1;
    if (parse_json_int(json, "L", &D->L) != 0 ||
        parse_json_int(json, "r", &D->r) != 0 ||
        parse_json_int(json, "s", &D->s) != 0) {
        fprintf(stderr, "ERROR: missing L, r, or s in %s\n", path);
        free(json);
        return -1;
    }
    if (D->L < 5 || D->L > 18 || D->r < 2 || 2 * D->r + 2 >= D->L || D->s < 0 || D->s > 64) {
        fprintf(stderr, "ERROR: invalid parameters L=%d r=%d s=%d (require 2r+2 < L)\n", D->L, D->r, D->s);
        free(json);
        return -1;
    }
    if (parse_json_u32_array(json, "points_P", &D->P_pts, &D->n_P) != 0 ||
        parse_json_u32_array(json, "double_puncture_Q", &D->Q_pts, &D->n_Q) != 0 ||
        parse_json_bitstring(json, "copies_h_bits", &D->h_bits, D->n_P) != 0) {
        fprintf(stderr, "ERROR: failed to parse P, Q, or h in %s\n", path);
        free(json); free_design(D);
        return -1;
    }
    if (D->n_P == 0 || (int)D->n_Q != D->s) {
        fprintf(stderr, "ERROR: bad sizes n_P=%u len(Q)=%u s=%d\n", D->n_P, D->n_Q, D->s);
        free(json); free_design(D);
        return -1;
    }
    if (find_json_key(json, "witness_3flat_F")) {
        if (parse_json_u32_array(json, "witness_3flat_F", &D->F_pts, &D->n_F) != 0) {
            fprintf(stderr, "ERROR: malformed witness_3flat_F\n");
            free(json); free_design(D);
            return -1;
        }
    }
    int tmp_v = 0;
    D->aut_field_bits = D->L;
    if (find_json_key(json, "aut_field_bits") && parse_json_int(json, "aut_field_bits", &tmp_v) == 0 &&
        tmp_v >= 1 && tmp_v <= D->L) {
        D->aut_field_bits = tmp_v;
    }
    if (find_json_key(json, "gf_poly") && parse_json_int(json, "gf_poly", &tmp_v) == 0 && tmp_v > 0) {
        D->gf_poly = (uint32_t)tmp_v;
    }
    if (find_json_key(json, "aut_mul_g") && parse_json_int(json, "aut_mul_g", &tmp_v) == 0 && tmp_v > 0) {
        D->aut_mul_g = (uint32_t)tmp_v;
    }
    if (find_json_key(json, "aut_frobenius") && parse_json_int(json, "aut_frobenius", &tmp_v) == 0) {
        D->aut_frobenius = tmp_v ? 1 : 0;
    }
    free(json);
    return 0;
}

/* ------------------------------------------------------------------------- Full-matrix GF(2) builder */

typedef struct {
    uint32_t n;
    uint32_t k;
    uint32_t r_chk;
    uint32_t N_parent;
    uint32_t *kept_coords;
    syn128_t *syns;
    size_t nw_kept;
    uint64_t *G1_kept;
    uint64_t *G0_kept;
    size_t nw_lbl;
    uint64_t *col_labels;
    /* Matrix-verified automorphism group orbits (optional) */
    int aut_verified;
    uint32_t aut_order;
    uint32_t max_kept_orbit_size;
    uint32_t n_orbits;
    uint32_t *orb_order;   /* permutation of 0..n-1 grouped by descending orbit size */
    uint32_t *orb_start;   /* size n_orbits + 1 */
} code_t;

static void free_code(code_t *C) {
    free(C->kept_coords);
    free(C->syns);
    free(C->G1_kept);
    free(C->G0_kept);
    free(C->col_labels);
    free(C->orb_order);
    free(C->orb_start);
    memset(C, 0, sizeof(*C));
}

typedef struct {
    uint64_t *W_pi;
    uint64_t *W_full;
    size_t nw_pi;
    size_t nw_full;
    uint32_t piv_row;
    uint32_t piv_col;
    uint32_t row_start;
    uint32_t row_end;
    int completed;
} elim_job_t;

static void *elim_worker(void *arg) {
    elim_job_t *J = (elim_job_t *)arg;
    const uint64_t *p_pi = J->W_pi + (size_t)J->piv_row * J->nw_pi;
    const uint64_t *p_full = J->W_full + (size_t)J->piv_row * J->nw_full;
    uint32_t pc = J->piv_col;
    for (uint32_t r = J->row_start; r < J->row_end; r++) {
        if (r == J->piv_row) continue;
        uint64_t *r_pi = J->W_pi + (size_t)r * J->nw_pi;
        if (get_bit(r_pi, pc)) {
            xor_words(r_pi, p_pi, J->nw_pi);
            xor_words(J->W_full + (size_t)r * J->nw_full, p_full, J->nw_full);
        }
    }
    J->completed = 1;
    return NULL;
}

static int build_code_full_gauss(const design_t *D, int n_threads, code_t *C) {
    memset(C, 0, sizeof(*C));
    uint32_t size = 1U << (uint32_t)D->L;
    uint32_t N_parent = 2U * size;

    uint32_t *monsA = malloc((size_t)size * sizeof(uint32_t));
    uint32_t *monsB = malloc((size_t)size * sizeof(uint32_t));
    if (!monsA || !monsB) { free(monsA); free(monsB); return -1; }
    uint32_t dimA = 0, dimB = 0;
    for (uint32_t m = 0; m < size; m++) {
        int pc = __builtin_popcount(m);
        if (pc <= D->r) monsA[dimA++] = m;
        if (pc <= 2) monsB[dimB++] = m;
    }
    if (D->n_P > dimA) {
        fprintf(stderr, "ERROR: len(points_P)=%u > dim RM(%d,%d)=%u\n", D->n_P, D->r, D->L, dimA);
        free(monsA); free(monsB); return -1;
    }

    uint8_t *in_P = calloc((size_t)size, 1);
    uint8_t *in_Q = calloc((size_t)size, 1);
    if (!in_P || !in_Q) { free(in_P); free(in_Q); free(monsA); free(monsB); return -1; }
    for (uint32_t i = 0; i < D->n_P; i++) {
        if (D->P_pts[i] >= size || in_P[D->P_pts[i]]) {
            fprintf(stderr, "ERROR: invalid or duplicate P point at %u\n", i);
            free(in_P); free(in_Q); free(monsA); free(monsB); return -1;
        }
        in_P[D->P_pts[i]] = 1;
    }
    for (uint32_t i = 0; i < D->n_Q; i++) {
        if (D->Q_pts[i] >= size || !in_P[D->Q_pts[i]] || in_Q[D->Q_pts[i]]) {
            fprintf(stderr, "ERROR: invalid Q point at %u\n", i);
            free(in_P); free(in_Q); free(monsA); free(monsB); return -1;
        }
        in_Q[D->Q_pts[i]] = 1;
    }

    uint32_t k = D->n_P + D->n_Q;
    uint32_t *Pi = malloc((size_t)k * sizeof(uint32_t));
    uint8_t *is_punc = calloc((size_t)N_parent, 1);
    if (!Pi || !is_punc) { free(Pi); free(is_punc); free(in_P); free(in_Q); free(monsA); free(monsB); return -1; }
    for (uint32_t i = 0; i < D->n_P; i++) {
        uint32_t coord = (uint32_t)D->h_bits[i] * size + D->P_pts[i];
        Pi[i] = coord;
        is_punc[coord] = 1;
    }
    uint32_t q_added = 0;
    for (uint32_t i = 0; i < D->n_P; i++) {
        if (in_Q[D->P_pts[i]]) {
            uint32_t coord = (uint32_t)(1U - D->h_bits[i]) * size + D->P_pts[i];
            if (is_punc[coord]) {
                free(Pi); free(is_punc); free(in_P); free(in_Q); free(monsA); free(monsB); return -1;
            }
            Pi[D->n_P + q_added] = coord;
            is_punc[coord] = 1;
            q_added++;
        }
    }
    free(in_P); free(in_Q);
    if (q_added != D->n_Q) { free(Pi); free(is_punc); free(monsA); free(monsB); return -1; }

    uint32_t n_rows = dimA + dimB;
    if (k >= n_rows) { free(Pi); free(is_punc); free(monsA); free(monsB); return -1; }
    uint32_t r_chk = n_rows - k;
    if (r_chk == 0 || r_chk > 128U) {
        fprintf(stderr, "ERROR: r_chk=%u out of range [1, 128]\n", r_chk);
        free(Pi); free(is_punc); free(monsA); free(monsB); return -1;
    }

    size_t nw_sz = ((size_t)size + 63U) / 64U;
    size_t nw_full = ((size_t)N_parent + 63U) / 64U;
    size_t nw_pi = ((size_t)k + 63U) / 64U;
    uint64_t *W_full = calloc((size_t)n_rows * nw_full, sizeof(uint64_t));
    uint64_t *W_pi = calloc((size_t)n_rows * nw_pi, sizeof(uint64_t));
    uint64_t *coord_mask = calloc((size_t)D->L * nw_sz, sizeof(uint64_t));
    uint64_t *tmp = malloc(nw_sz * sizeof(uint64_t));
    if (!W_full || !W_pi || !coord_mask || !tmp) {
        free(W_full); free(W_pi); free(coord_mask); free(tmp); free(Pi); free(is_punc); free(monsA); free(monsB);
        return -1;
    }
    for (int t = 0; t < D->L; t++) {
        uint64_t *cm = coord_mask + (size_t)t * nw_sz;
        for (uint32_t x = 0; x < size; x++) if ((x >> (uint32_t)t) & 1U) set_bit(cm, x);
    }
    for (uint32_t i = 0; i < dimA; i++) {
        memset(tmp, 0xFF, nw_sz * sizeof(uint64_t));
        uint32_t m = monsA[i];
        for (int t = 0; t < D->L; t++) {
            if ((m >> (uint32_t)t) & 1U) {
                const uint64_t *cm = coord_mask + (size_t)t * nw_sz;
                for (size_t w = 0; w < nw_sz; w++) tmp[w] &= cm[w];
            }
        }
        uint64_t *dst = W_full + (size_t)i * nw_full;
        memcpy(dst, tmp, nw_sz * sizeof(uint64_t));
        memcpy(dst + nw_sz, tmp, nw_sz * sizeof(uint64_t));
    }
    for (uint32_t i = 0; i < dimB; i++) {
        memset(tmp, 0xFF, nw_sz * sizeof(uint64_t));
        uint32_t m = monsB[i];
        for (int t = 0; t < D->L; t++) {
            if ((m >> (uint32_t)t) & 1U) {
                const uint64_t *cm = coord_mask + (size_t)t * nw_sz;
                for (size_t w = 0; w < nw_sz; w++) tmp[w] &= cm[w];
            }
        }
        uint64_t *dst = W_full + (size_t)(dimA + i) * nw_full;
        memcpy(dst + nw_sz, tmp, nw_sz * sizeof(uint64_t));
    }
    free(tmp); free(coord_mask); free(monsA); free(monsB);

    for (uint32_t r = 0; r < n_rows; r++) {
        const uint64_t *rf = W_full + (size_t)r * nw_full;
        uint64_t *rp = W_pi + (size_t)r * nw_pi;
        for (uint32_t j = 0; j < k; j++) if (get_bit(rf, Pi[j])) set_bit(rp, j);
    }

    uint32_t *piv_row_of_col = malloc((size_t)k * sizeof(uint32_t));
    uint8_t *row_is_piv = calloc((size_t)n_rows, 1);
    if (!piv_row_of_col || !row_is_piv) {
        free(piv_row_of_col); free(row_is_piv); free(W_full); free(W_pi); free(Pi); free(is_punc);
        return -1;
    }

    int nt = (n_threads > 1 && n_rows >= 1000U) ? n_threads : 1;
    if (nt > 8) nt = 8;
    for (uint32_t col = 0; col < k; col++) {
        uint32_t found = n_rows;
        for (uint32_t r = 0; r < n_rows; r++) {
            if (!row_is_piv[r] && get_bit(W_pi + (size_t)r * nw_pi, col)) { found = r; break; }
        }
        if (found == n_rows) {
            fprintf(stderr, "ERROR: W|_Pi rank-deficient at col %u\n", col);
            free(piv_row_of_col); free(row_is_piv); free(W_full); free(W_pi); free(Pi); free(is_punc);
            return -1;
        }
        row_is_piv[found] = 1;
        piv_row_of_col[col] = found;
        if (nt == 1) {
            elim_job_t j0 = { W_pi, W_full, nw_pi, nw_full, found, col, 0, n_rows, 0 };
            elim_worker(&j0);
            if (!j0.completed) {
                fprintf(stderr, "ERROR: elim_worker failed to complete\n");
                free(piv_row_of_col); free(row_is_piv); free(W_full); free(W_pi); free(Pi); free(is_punc);
                return -1;
            }
        } else {
            pthread_t th[8];
            elim_job_t jobs[8];
            int created = 0, thread_err = 0;
            for (int t = 0; t < nt; t++) {
                jobs[t] = (elim_job_t){
                    W_pi, W_full, nw_pi, nw_full, found, col,
                    (uint32_t)(((size_t)n_rows * (size_t)t) / (size_t)nt),
                    (uint32_t)(((size_t)n_rows * (size_t)(t + 1)) / (size_t)nt),
                    0
                };
                int rc = pthread_create(&th[t], NULL, elim_worker, &jobs[t]);
                if (rc != 0) {
                    fprintf(stderr, "ERROR: pthread_create failed for elim_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
                    thread_err = 1;
                    break;
                }
                created++;
            }
            for (int t = 0; t < created; t++) {
                int rc = pthread_join(th[t], NULL);
                if (rc != 0) {
                    fprintf(stderr, "ERROR: pthread_join failed for elim_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
                    thread_err = 1;
                } else if (!jobs[t].completed) {
                    fprintf(stderr, "ERROR: elim_worker[%d] did not complete\n", t);
                    thread_err = 1;
                }
            }
            if (thread_err || created != nt) {
                free(piv_row_of_col); free(row_is_piv); free(W_full); free(W_pi); free(Pi); free(is_punc);
                return -1;
            }
        }
    }

    /* Verify G1|_Pi == I_k and G0|_Pi == 0 directly on W_full */
    for (uint32_t col = 0; col < k; col++) {
        const uint64_t *rf = W_full + (size_t)piv_row_of_col[col] * nw_full;
        for (uint32_t j = 0; j < k; j++) {
            if (get_bit(rf, Pi[j]) != (j == col ? 1 : 0)) {
                free(piv_row_of_col); free(row_is_piv); free(W_full); free(W_pi); free(Pi); free(is_punc);
                return -1;
            }
        }
    }
    uint32_t *g0_rows = malloc((size_t)r_chk * sizeof(uint32_t));
    if (!g0_rows) {
        free(piv_row_of_col); free(row_is_piv); free(W_full); free(W_pi); free(Pi); free(is_punc);
        return -1;
    }
    uint32_t g0_cnt = 0;
    for (uint32_t r = 0; r < n_rows; r++) {
        if (!row_is_piv[r]) {
            const uint64_t *rf = W_full + (size_t)r * nw_full;
            for (uint32_t j = 0; j < k; j++) {
                if (get_bit(rf, Pi[j]) != 0) {
                    free(g0_rows); free(piv_row_of_col); free(row_is_piv); free(W_full); free(W_pi); free(Pi); free(is_punc);
                    return -1;
                }
            }
            g0_rows[g0_cnt++] = r;
        }
    }
    if (g0_cnt != r_chk) {
        free(g0_rows); free(piv_row_of_col); free(row_is_piv); free(W_full); free(W_pi); free(Pi); free(is_punc);
        return -1;
    }

    uint32_t n = N_parent - k;
    C->n = n; C->k = k; C->r_chk = r_chk; C->N_parent = N_parent;
    C->kept_coords = malloc((size_t)n * sizeof(uint32_t));
    C->nw_kept = ((size_t)n + 63U) / 64U;
    C->G1_kept = calloc((size_t)k * C->nw_kept, sizeof(uint64_t));
    C->G0_kept = calloc((size_t)r_chk * C->nw_kept, sizeof(uint64_t));
    C->syns = calloc((size_t)n, sizeof(syn128_t));
    C->nw_lbl = ((size_t)k + 63U) / 64U;
    C->col_labels = calloc((size_t)n * C->nw_lbl, sizeof(uint64_t));
    if (!C->kept_coords || !C->G1_kept || !C->G0_kept || !C->syns || !C->col_labels) {
        free(g0_rows); free(piv_row_of_col); free(row_is_piv); free(W_full); free(W_pi); free(Pi); free(is_punc);
        free_code(C);
        return -1;
    }

    uint32_t nk = 0;
    for (uint32_t coord = 0; coord < N_parent; coord++) if (!is_punc[coord]) C->kept_coords[nk++] = coord;
    if (nk != n) {
        free(g0_rows); free(piv_row_of_col); free(row_is_piv); free(W_full); free(W_pi); free(Pi); free(is_punc);
        free_code(C);
        return -1;
    }

    for (uint32_t i = 0; i < k; i++) {
        const uint64_t *rf = W_full + (size_t)piv_row_of_col[i] * nw_full;
        uint64_t *dst = C->G1_kept + (size_t)i * C->nw_kept;
        for (uint32_t j = 0; j < n; j++) {
            if (get_bit(rf, C->kept_coords[j])) {
                set_bit(dst, j);
                set_bit(C->col_labels + (size_t)j * C->nw_lbl, i);
            }
        }
    }
    for (uint32_t c = 0; c < r_chk; c++) {
        const uint64_t *rf = W_full + (size_t)g0_rows[c] * nw_full;
        uint64_t *dst = C->G0_kept + (size_t)c * C->nw_kept;
        for (uint32_t j = 0; j < n; j++) {
            if (get_bit(rf, C->kept_coords[j])) {
                set_bit(dst, j);
                if (c < 64U) C->syns[j].lo |= (1ULL << c);
                else C->syns[j].hi |= (1ULL << (c - 64U));
            }
        }
    }

    free(g0_rows); free(piv_row_of_col); free(row_is_piv); free(W_full); free(W_pi); free(Pi); free(is_punc);
    return 0;
}

/* ------------------------------------------------------------------------- Direct matrix automorphism verification */

static int check_rowspace_invariant(const uint64_t *M, uint32_t n_rows, uint32_t n_cols, size_t nw, const uint32_t *perm) {
    /* Build RREF basis of M, then check every permuted row of M reduces to 0! */
    uint64_t *basis = calloc((size_t)n_rows * nw, sizeof(uint64_t));
    int32_t *piv_col = malloc((size_t)n_rows * sizeof(int32_t));
    uint64_t *tmp = malloc(nw * sizeof(uint64_t));
    if (!basis || !piv_col || !tmp) { free(basis); free(piv_col); free(tmp); return -1; }

    uint32_t rank = 0;
    for (uint32_t r = 0; r < n_rows; r++) {
        memcpy(tmp, M + (size_t)r * nw, nw * sizeof(uint64_t));
        for (uint32_t b = 0; b < rank; b++) {
            if (get_bit(tmp, (uint32_t)piv_col[b])) xor_words(tmp, basis + (size_t)b * nw, nw);
        }
        int32_t lead = -1;
        for (size_t w = 0; w < nw; w++) {
            if (tmp[w]) { lead = (int32_t)((w << 6) + (size_t)__builtin_ctzll(tmp[w])); break; }
        }
        if (lead >= 0) {
            memcpy(basis + (size_t)rank * nw, tmp, nw * sizeof(uint64_t));
            piv_col[rank] = lead;
            rank++;
        }
    }
    if (rank != n_rows) { free(basis); free(piv_col); free(tmp); return -1; }

    int ok = 1;
    for (uint32_t r = 0; r < n_rows && ok; r++) {
        const uint64_t *src = M + (size_t)r * nw;
        memset(tmp, 0, nw * sizeof(uint64_t));
        for (uint32_t j = 0; j < n_cols; j++) {
            if (get_bit(src, j)) set_bit(tmp, perm[j]);
        }
        for (uint32_t b = 0; b < rank; b++) {
            if (get_bit(tmp, (uint32_t)piv_col[b])) xor_words(tmp, basis + (size_t)b * nw, nw);
        }
        for (size_t w = 0; w < nw; w++) if (tmp[w] != 0ULL) { ok = 0; break; }
    }
    free(basis); free(piv_col); free(tmp);
    return ok ? 0 : -1;
}

static uint64_t hash_perm_u32(const uint32_t *p, uint32_t n) {
    uint64_t h = 0xcbf29ce484222325ULL;
    for (uint32_t i = 0; i < n; i++) {
        h ^= (uint64_t)p[i] + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    return mix64(h);
}

static int compute_perm_group_order(uint32_t n, uint32_t *const *gens, int n_gen, uint32_t *out_order) {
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
    ht[hash_perm_u32(id, n) & HT_MASK] = 1U;
    uint32_t qhead = 0, count = 1U;
    int err = 0;
    while (qhead < count && !err) {
        const uint32_t *cur = elems[qhead++];
        for (int g = 0; g < n_gen; g++) {
            const uint32_t *gen = gens[g];
            for (uint32_t j = 0; j < n; j++) cand[j] = gen[cur[j]];
            uint32_t slot = (uint32_t)(hash_perm_u32(cand, n) & HT_MASK);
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

static int verify_automorphism_group(const design_t *D, code_t *C) {
    if (D->gf_poly == 0U || D->aut_mul_g == 0U) return 0;
    uint32_t size = 1U << (uint32_t)D->L;
    uint32_t N_parent = 2U * size;
    int32_t *coord_to_kept = malloc((size_t)N_parent * sizeof(int32_t));
    if (!coord_to_kept) return -1;
    for (uint32_t c = 0; c < N_parent; c++) coord_to_kept[c] = -1;
    for (uint32_t j = 0; j < C->n; j++) coord_to_kept[C->kept_coords[j]] = (int32_t)j;

    int M = (D->aut_field_bits >= 1 && D->aut_field_bits <= D->L) ? D->aut_field_bits : D->L;
    uint32_t lo_mask = (1U << (uint32_t)M) - 1U;
    int n_gen = D->aut_frobenius ? 2 : 1;
    uint32_t *gens[2] = { NULL, NULL };
    for (int g = 0; g < n_gen; g++) {
        gens[g] = malloc((size_t)C->n * sizeof(uint32_t));
        uint8_t *seen = calloc((size_t)C->n, 1);
        if (!gens[g] || !seen) { free(gens[0]); free(gens[1]); free(seen); free(coord_to_kept); return -1; }
        for (uint32_t j = 0; j < C->n; j++) {
            uint32_t coord = C->kept_coords[j];
            uint32_t y = (coord >= size) ? 1U : 0U;
            uint32_t x = y ? (coord - size) : coord;
            uint32_t x_lo = x & lo_mask;
            uint32_t x_hi = x & ~lo_mask;
            uint32_t nx_lo = (g == 0) ? gf_mul_L(x_lo, D->aut_mul_g, M, D->gf_poly)
                                      : gf_mul_L(x_lo, x_lo, M, D->gf_poly);
            uint32_t nx = x_hi | nx_lo;
            uint32_t ncoord = y * size + nx;
            int32_t nj = coord_to_kept[ncoord];
            if (nj < 0 || seen[nj]) {
                fprintf(stderr, "ERROR: automorphism generator %d does not preserve kept set\n", g);
                free(gens[0]); free(gens[1]); free(seen); free(coord_to_kept);
                return -1;
            }
            seen[nj] = 1;
            gens[g][j] = (uint32_t)nj;
        }
        free(seen);
    }
    free(coord_to_kept);

    /* Direct GF(2) rowspace invariance verification on BOTH G0_kept and [G1_kept; G0_kept]! */
    uint32_t N_tot = C->k + C->r_chk;
    uint64_t *G_all = malloc((size_t)N_tot * C->nw_kept * sizeof(uint64_t));
    if (!G_all) { free(gens[0]); free(gens[1]); return -1; }
    memcpy(G_all, C->G1_kept, (size_t)C->k * C->nw_kept * sizeof(uint64_t));
    memcpy(G_all + (size_t)C->k * C->nw_kept, C->G0_kept, (size_t)C->r_chk * C->nw_kept * sizeof(uint64_t));

    for (int g = 0; g < n_gen; g++) {
        if (check_rowspace_invariant(C->G0_kept, C->r_chk, C->n, C->nw_kept, gens[g]) != 0) {
            fprintf(stderr, "ERROR: G0_kept rowspace NOT invariant under generator %d\n", g);
            free(G_all); free(gens[0]); free(gens[1]); return -1;
        }
        if (check_rowspace_invariant(G_all, N_tot, C->n, C->nw_kept, gens[g]) != 0) {
            fprintf(stderr, "ERROR: [G1;G0]_kept rowspace NOT invariant under generator %d\n", g);
            free(G_all); free(gens[0]); free(gens[1]); return -1;
        }
    }
    free(G_all);

    /* Compute true generated permutation group order via BFS closure on 0..n-1 */
    uint32_t group_order = 0;
    if (compute_perm_group_order(C->n, gens, n_gen, &group_order) != 0 || group_order == 0U) {
        fprintf(stderr, "ERROR: failed to compute generated automorphism group order\n");
        free(gens[0]); free(gens[1]); return -1;
    }

    /* Compute orbits on 0..n-1 via BFS, sort orbits descending by size */
    uint8_t *vis = calloc((size_t)C->n, 1);
    uint32_t *q = malloc((size_t)C->n * sizeof(uint32_t));
    uint32_t *orb_elems = malloc((size_t)C->n * sizeof(uint32_t));
    uint32_t *ostart = malloc(((size_t)C->n + 1U) * sizeof(uint32_t));
    uint32_t *olen = malloc((size_t)C->n * sizeof(uint32_t));
    if (!vis || !q || !orb_elems || !ostart || !olen) {
        free(vis); free(q); free(orb_elems); free(ostart); free(olen); free(gens[0]); free(gens[1]);
        return -1;
    }
    uint32_t n_orbs = 0, total = 0;
    for (uint32_t j = 0; j < C->n; j++) {
        if (vis[j]) continue;
        ostart[n_orbs] = total;
        uint32_t qs = 0, qe = 0;
        q[qe++] = j; vis[j] = 1;
        while (qs < qe) {
            uint32_t u = q[qs++];
            orb_elems[total++] = u;
            for (int g = 0; g < n_gen; g++) {
                uint32_t v = gens[g][u];
                if (!vis[v]) { vis[v] = 1; q[qe++] = v; }
            }
        }
        olen[n_orbs] = total - ostart[n_orbs];
        n_orbs++;
    }
    free(vis); free(q); free(gens[0]); free(gens[1]);
    if (total != C->n) { free(orb_elems); free(ostart); free(olen); return -1; }
    for (uint32_t o = 0; o < n_orbs; o++) {
        if (olen[o] == 0U || (group_order % olen[o]) != 0U) {
            fprintf(stderr, "ERROR: orbit %u size %u does not divide group order %u\n", o, olen[o], group_order);
            free(orb_elems); free(ostart); free(olen); return -1;
        }
    }

    /* Sort orbit indices descending by olen */
    uint32_t *oidx = malloc((size_t)n_orbs * sizeof(uint32_t));
    if (!oidx) { free(orb_elems); free(ostart); free(olen); return -1; }
    for (uint32_t o = 0; o < n_orbs; o++) oidx[o] = o;
    for (uint32_t a = 0; a < n_orbs; a++) {
        for (uint32_t b = a + 1U; b < n_orbs; b++) {
            if (olen[oidx[b]] > olen[oidx[a]]) { uint32_t t = oidx[a]; oidx[a] = oidx[b]; oidx[b] = t; }
        }
    }

    C->orb_order = malloc((size_t)C->n * sizeof(uint32_t));
    C->orb_start = malloc(((size_t)n_orbs + 1U) * sizeof(uint32_t));
    if (!C->orb_order || !C->orb_start) { free(oidx); free(orb_elems); free(ostart); free(olen); return -1; }
    uint32_t pos = 0, max_ol = 0;
    for (uint32_t a = 0; a < n_orbs; a++) {
        uint32_t o = oidx[a];
        C->orb_start[a] = pos;
        if (olen[o] > max_ol) max_ol = olen[o];
        for (uint32_t t = 0; t < olen[o]; t++) C->orb_order[pos++] = orb_elems[ostart[o] + t];
    }
    C->orb_start[n_orbs] = pos;
    C->n_orbits = n_orbs;
    C->aut_order = group_order;
    C->max_kept_orbit_size = max_ol;
    C->aut_verified = 1;

    free(oidx); free(orb_elems); free(ostart); free(olen);
    return 0;
}

/* ------------------------------------------------------------------------- Direct kept-column moments */

typedef struct {
    const uint64_t *all_rows;
    uint32_t total_rows;
    size_t nw_kept;
    uint32_t i_start;
    uint32_t i_end;
    uint64_t checked;
    uint64_t bad;
    uint32_t rows_done;
    int oom;
    int completed;
} mom_job_t;

static void *pair_mom_worker(void *arg) {
    mom_job_t *J = (mom_job_t *)arg;
    uint64_t chk = 0, bad = 0;
    uint32_t rows = 0;
    for (uint32_t i = J->i_start; i < J->i_end; i++) {
        const uint64_t *ri = J->all_rows + (size_t)i * J->nw_kept;
        for (uint32_t j = i + 1U; j < J->total_rows; j++) {
            chk++;
            if (popcount_and2(ri, J->all_rows + (size_t)j * J->nw_kept, J->nw_kept) & 1U) bad++;
        }
        rows++;
    }
    J->checked = chk; J->bad = bad;
    J->rows_done = rows;
    J->completed = 1;
    return NULL;
}

static void *triple_mom_worker(void *arg) {
    mom_job_t *J = (mom_job_t *)arg;
    uint64_t chk = 0, bad = 0;
    uint32_t rows = 0;
    size_t nw = J->nw_kept;
    uint64_t *ij = malloc(nw * sizeof(uint64_t));
    if (!ij) { J->oom = 1; return NULL; }
    for (uint32_t i = J->i_start; i < J->i_end; i++) {
        const uint64_t *ri = J->all_rows + (size_t)i * nw;
        for (uint32_t j = i + 1U; j < J->total_rows; j++) {
            const uint64_t *rj = J->all_rows + (size_t)j * nw;
            for (size_t w = 0; w < nw; w++) ij[w] = ri[w] & rj[w];
            for (uint32_t l = j + 1U; l < J->total_rows; l++) {
                const uint64_t *rl = J->all_rows + (size_t)l * nw;
                uint32_t acc = 0;
                for (size_t w = 0; w < nw; w++) acc += (uint32_t)__builtin_popcountll(ij[w] & rl[w]);
                chk++;
                if (acc & 1U) bad++;
            }
        }
        rows++;
    }
    free(ij);
    J->checked = chk; J->bad = bad;
    J->rows_done = rows;
    J->completed = 1;
    return NULL;
}

typedef struct {
    uint64_t singles_checked, singles_bad;
    uint64_t pairs_checked, pairs_bad;
    uint64_t triples_checked, triples_bad;
    int triples_exhaustive;
    double elapsed_sec;
} moment_stats_t;

static int verify_kept_moments(const code_t *C, int n_threads, moment_stats_t *S) {
    memset(S, 0, sizeof(*S));
    double t0 = now_sec();
    uint32_t N = C->k + C->r_chk;
    size_t nw = C->nw_kept;
    uint64_t *all = malloc((size_t)N * nw * sizeof(uint64_t));
    if (!all) return -1;
    memcpy(all, C->G1_kept, (size_t)C->k * nw * sizeof(uint64_t));
    memcpy(all + (size_t)C->k * nw, C->G0_kept, (size_t)C->r_chk * nw * sizeof(uint64_t));

    for (uint32_t i = 0; i < N; i++) {
        uint32_t w = popcount_words(all + (size_t)i * nw, nw);
        S->singles_checked++;
        if ((w & 1U) != (i < C->k ? 1U : 0U)) S->singles_bad++;
    }

    int nt = n_threads > 1 ? n_threads : 1;
    if (nt > 8) nt = 8;
    pthread_t th[8];
    mom_job_t jobs[8];
    uint32_t bounds[9];
    bounds[0] = 0; bounds[nt] = N;
    for (int t = 1; t < nt; t++) {
        double frac = (double)(nt - t) / (double)nt;
        double s = 1.0;
        for (int it = 0; it < 20; it++) s = 0.5 * (s + frac / s);
        uint32_t b = (uint32_t)((double)N * (1.0 - s));
        if (b < bounds[t - 1]) b = bounds[t - 1];
        if (b > N) b = N;
        bounds[t] = b;
    }
    int created = 0, thread_err = 0;
    for (int t = 0; t < nt; t++) {
        jobs[t] = (mom_job_t){ all, N, nw, bounds[t], bounds[t + 1], 0, 0, 0, 0, 0 };
        int rc = pthread_create(&th[t], NULL, pair_mom_worker, &jobs[t]);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_create failed for pair_mom_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
            thread_err = 1;
            break;
        }
        created++;
    }
    uint32_t pair_rows_done = 0;
    for (int t = 0; t < created; t++) {
        int rc = pthread_join(th[t], NULL);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_join failed for pair_mom_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
            thread_err = 1;
            continue;
        }
        if (!jobs[t].completed || jobs[t].rows_done != (jobs[t].i_end - jobs[t].i_start)) {
            fprintf(stderr, "ERROR: pair_mom_worker[%d] incomplete (completed=%d, rows=%u/%u)\n",
                    t, jobs[t].completed, jobs[t].rows_done, jobs[t].i_end - jobs[t].i_start);
            thread_err = 1;
            continue;
        }
        pair_rows_done += jobs[t].rows_done;
        S->pairs_checked += jobs[t].checked;
        S->pairs_bad += jobs[t].bad;
    }
    uint64_t expected_pairs = (uint64_t)N * (uint64_t)(N - 1U) / 2ULL;
    if (thread_err || created != nt || pair_rows_done != N || S->pairs_checked != expected_pairs) {
        fprintf(stderr, "ERROR: pair_mom_worker coverage failed (rows=%u/%u, pairs=%" PRIu64 "/%" PRIu64 ")\n",
                pair_rows_done, N, S->pairs_checked, expected_pairs);
        free(all);
        return -2;
    }

    if (N <= 700U) {
        /* 100% EXHAUSTIVE C(N, 3) triple moments! */
        S->triples_exhaustive = 1;
        uint32_t tb[9];
        tb[0] = 0; tb[nt] = N;
        /* Balance cubic tail (N - i)^3 across threads */
        for (int t = 1; t < nt; t++) {
            double frac = (double)(nt - t) / (double)nt;
            double cbrt_v = 1.0;
            for (int it = 0; it < 30; it++) cbrt_v = (2.0 * cbrt_v + frac / (cbrt_v * cbrt_v)) / 3.0;
            uint32_t b = (uint32_t)((double)N * (1.0 - cbrt_v));
            if (b < tb[t - 1]) b = tb[t - 1];
            if (b > N) b = N;
            tb[t] = b;
        }
        int t_created = 0, t_err = 0;
        for (int t = 0; t < nt; t++) {
            jobs[t] = (mom_job_t){ all, N, nw, tb[t], tb[t + 1], 0, 0, 0, 0, 0 };
            int rc = pthread_create(&th[t], NULL, triple_mom_worker, &jobs[t]);
            if (rc != 0) {
                fprintf(stderr, "ERROR: pthread_create failed for triple_mom_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
                t_err = 1;
                break;
            }
            t_created++;
        }
        uint32_t triple_rows_done = 0;
        for (int t = 0; t < t_created; t++) {
            int rc = pthread_join(th[t], NULL);
            if (rc != 0) {
                fprintf(stderr, "ERROR: pthread_join failed for triple_mom_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
                t_err = 1;
                continue;
            }
            if (jobs[t].oom || !jobs[t].completed || jobs[t].rows_done != (jobs[t].i_end - jobs[t].i_start)) {
                fprintf(stderr, "ERROR: triple_mom_worker[%d] incomplete (oom=%d, completed=%d, rows=%u/%u)\n",
                        t, jobs[t].oom, jobs[t].completed, jobs[t].rows_done, jobs[t].i_end - jobs[t].i_start);
                t_err = 1;
                continue;
            }
            triple_rows_done += jobs[t].rows_done;
            S->triples_checked += jobs[t].checked;
            S->triples_bad += jobs[t].bad;
        }
        uint64_t expected_triples = ((uint64_t)N * (uint64_t)(N - 1U) / 2ULL) * (uint64_t)(N - 2U) / 3ULL;
        if (t_err || t_created != nt || triple_rows_done != N || S->triples_checked != expected_triples) {
            fprintf(stderr, "ERROR: triple_mom_worker coverage failed (rows=%u/%u, triples=%" PRIu64 "/%" PRIu64 ")\n",
                    triple_rows_done, N, S->triples_checked, expected_triples);
            free(all);
            return -2;
        }
    } else {
        S->triples_exhaustive = 0;
        for (uint32_t a = 0; a < C->r_chk; a++) {
            const uint64_t *ra = all + (size_t)(C->k + a) * nw;
            for (uint32_t b = a + 1U; b < C->r_chk; b++) {
                const uint64_t *rb = all + (size_t)(C->k + b) * nw;
                for (uint32_t c = b + 1U; c < C->r_chk; c++) {
                    S->triples_checked++;
                    if (popcount_and3(ra, rb, all + (size_t)(C->k + c) * nw, nw) & 1U) S->triples_bad++;
                }
            }
        }
        uint64_t rng = 0x51a7f3c9d2e4b815ULL ^ (uint64_t)N;
        for (uint32_t t = 0; t < 1000000U; t++) {
            rng += 0x9e3779b97f4a7c15ULL;
            uint64_t z = mix64(rng);
            uint32_t i = t % N;
            uint32_t j = (uint32_t)(z % (uint64_t)N);
            uint32_t l = (uint32_t)((z >> 24) % (uint64_t)N);
            if (i == j || i == l || j == l) continue;
            S->triples_checked++;
            if (popcount_and3(all + (size_t)i * nw, all + (size_t)j * nw, all + (size_t)l * nw, nw) & 1U) S->triples_bad++;
        }
    }
    free(all);
    S->elapsed_sec = now_sec() - t0;
    return (S->singles_bad == 0 && S->pairs_bad == 0 && S->triples_bad == 0) ? 0 : -1;
}

/* ------------------------------------------------------------------------- Label XOR helpers */

static int label_xor_nonzero_arr(const code_t *C, const uint32_t *cols, uint32_t cnt) {
    for (size_t w = 0; w < C->nw_lbl; w++) {
        uint64_t x = 0ULL;
        for (uint32_t a = 0; a < cnt; a++) x ^= C->col_labels[(size_t)cols[a] * C->nw_lbl + w];
        if (x) return 1;
    }
    return 0;
}

/* ------------------------------------------------------------------------- LSD Radix Sorts */

static void lsd_radix_sort_pairs(pair_t *arr, pair_t *tmp, size_t n, uint32_t r_chk) {
    if (n <= 1) return;
    uint32_t n_lo_bytes = (r_chk >= 64U) ? 8U : ((r_chk + 7U) / 8U);
    uint32_t n_hi_bytes = (r_chk > 64U) ? ((r_chk - 64U + 7U) / 8U) : 0U;
    pair_t *src = arr, *dst = tmp;
    for (uint32_t b = 0; b < n_lo_bytes; b++) {
        size_t cnt[256] = {0};
        uint32_t sh = b * 8U;
        for (size_t i = 0; i < n; i++) cnt[(src[i].lo >> sh) & 0xFFU]++;
        size_t off = 0;
        for (int k = 0; k < 256; k++) { size_t c = cnt[k]; cnt[k] = off; off += c; }
        for (size_t i = 0; i < n; i++) dst[cnt[(src[i].lo >> sh) & 0xFFU]++] = src[i];
        pair_t *sw = src; src = dst; dst = sw;
    }
    for (uint32_t b = 0; b < n_hi_bytes; b++) {
        size_t cnt[256] = {0};
        uint32_t sh = b * 8U;
        for (size_t i = 0; i < n; i++) cnt[(src[i].hi >> sh) & 0xFFU]++;
        size_t off = 0;
        for (int k = 0; k < 256; k++) { size_t c = cnt[k]; cnt[k] = off; off += c; }
        for (size_t i = 0; i < n; i++) dst[cnt[(src[i].hi >> sh) & 0xFFU]++] = src[i];
        pair_t *sw = src; src = dst; dst = sw;
    }
    if (src != arr) memcpy(arr, src, n * sizeof(pair_t));
}

static void lsd_radix_sort_trip16(trip16_t *arr, trip16_t *tmp, size_t n, uint32_t n_bytes) {
    if (n <= 1) return;
    trip16_t *src = arr, *dst = tmp;
    for (uint32_t b = 0; b < n_bytes; b++) {
        size_t cnt[256] = {0};
        uint32_t sh = b * 8U;
        for (size_t i = 0; i < n; i++) cnt[(src[i].key >> sh) & 0xFFU]++;
        size_t off = 0;
        for (int k = 0; k < 256; k++) { size_t c = cnt[k]; cnt[k] = off; off += c; }
        for (size_t i = 0; i < n; i++) dst[cnt[(src[i].key >> sh) & 0xFFU]++] = src[i];
        trip16_t *sw = src; src = dst; dst = sw;
    }
    if (src != arr) memcpy(arr, src, n * sizeof(trip16_t));
}

static void lsd_radix_sort_trip24(trip24_t *arr, trip24_t *tmp, size_t n) {
    if (n <= 1) return;
    /* Primary sort key = lo (bits 0..63), secondary = hi (bits 0..63): sort hi first then lo! */
    trip24_t *src = arr, *dst = tmp;
    for (uint32_t b = 0; b < 8U; b++) {
        size_t cnt[256] = {0};
        uint32_t sh = b * 8U;
        for (size_t i = 0; i < n; i++) cnt[(src[i].hi >> sh) & 0xFFU]++;
        size_t off = 0;
        for (int k = 0; k < 256; k++) { size_t c = cnt[k]; cnt[k] = off; off += c; }
        for (size_t i = 0; i < n; i++) dst[cnt[(src[i].hi >> sh) & 0xFFU]++] = src[i];
        trip24_t *sw = src; src = dst; dst = sw;
    }
    for (uint32_t b = 0; b < 8U; b++) {
        size_t cnt[256] = {0};
        uint32_t sh = b * 8U;
        for (size_t i = 0; i < n; i++) cnt[(src[i].lo >> sh) & 0xFFU]++;
        size_t off = 0;
        for (int k = 0; k < 256; k++) { size_t c = cnt[k]; cnt[k] = off; off += c; }
        for (size_t i = 0; i < n; i++) dst[cnt[(src[i].lo >> sh) & 0xFFU]++] = src[i];
        trip24_t *sw = src; src = dst; dst = sw;
    }
    if (src != arr) memcpy(arr, src, n * sizeof(trip24_t));
}

/* ------------------------------------------------------------------------- Distance results struct */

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
    int w6_sym_reduced;
    int w7_sym_reduced;
    double w1_4_sec, w5_sec, w6_sec, w7_sec;
} dist_res_t;

/* ------------------------------------------------------------------------- w1..w4 LSD Radix Sort & Sweep */

typedef struct {
    const code_t *C;
    const pair_t *s1_sorted;
    uint32_t n_passes;
    uint32_t p_start, p_end;
    uint64_t w3_acc_raw, w3_harm_raw;
    uint64_t w4_acc_raw, w4_harm_raw;
    int has_w4_wit;
    uint32_t w4_wit[4];
    int oom;
    uint32_t completed_passes;
    int completed;
} w4_worker_t;

static void *w4_sort_worker(void *arg) {
    w4_worker_t *W = (w4_worker_t *)arg;
    const code_t *C = W->C;
    uint32_t n = C->n;
    const syn128_t *syns = C->syns;
    uint32_t P = W->n_passes;
    uint32_t pmask = P - 1U;
    uint64_t total_pairs = (uint64_t)n * (uint64_t)(n - 1U) / 2ULL;
    size_t cap = (size_t)(total_pairs / (uint64_t)P * 3ULL / 2ULL + 65536ULL);
    pair_t *buf = malloc(cap * sizeof(pair_t));
    pair_t *tmp = malloc(cap * sizeof(pair_t));
    uint32_t *bcnt = calloc((size_t)P, sizeof(uint32_t));
    uint32_t *bstart = malloc((size_t)P * sizeof(uint32_t));
    uint32_t *bend = malloc((size_t)P * sizeof(uint32_t));
    uint32_t *bcur = malloc((size_t)P * sizeof(uint32_t));
    uint32_t *bidx = malloc((size_t)n * sizeof(uint32_t));
    syn128_t *bsyn = malloc((size_t)n * sizeof(syn128_t));
    if (!buf || !tmp || !bcnt || !bstart || !bend || !bcur || !bidx || !bsyn) {
        free(buf); free(tmp); free(bcnt); free(bstart); free(bend); free(bcur); free(bidx); free(bsyn);
        W->oom = 1; return NULL;
    }
    for (uint32_t i = 0; i < n; i++) bcnt[bucket_e1(syns[i].lo, syns[i].hi, pmask)]++;
    uint32_t acc = 0;
    for (uint32_t p = 0; p < P; p++) { bstart[p] = acc; bcur[p] = acc; acc += bcnt[p]; bend[p] = acc; }
    for (uint32_t i = 0; i < n; i++) {
        uint32_t b = bucket_e1(syns[i].lo, syns[i].hi, pmask);
        uint32_t pos = bcur[b]++;
        bidx[pos] = i; bsyn[pos] = syns[i];
    }
    free(bcnt); free(bcur);

    for (uint32_t pass = W->p_start; pass < W->p_end; pass++) {
        size_t cnt = 0;
        for (uint32_t p = 0; p < P; p++) {
            uint32_t q = p ^ pass;
            if (q < p) continue;
            uint32_t ps = bstart[p], pe = bend[p], qs = bstart[q], qe = bend[q];
            for (uint32_t u = ps; u < pe; u++) {
                uint32_t v0 = (p == q) ? (u + 1U) : qs;
                uint64_t ulo = bsyn[u].lo, uhi = bsyn[u].hi;
                uint32_t ui = bidx[u];
                for (uint32_t v = v0; v < qe; v++) {
                    if (cnt == cap) {
                        cap = cap * 3U / 2U + 65536U;
                        pair_t *nb = realloc(buf, cap * sizeof(pair_t));
                        pair_t *nt = realloc(tmp, cap * sizeof(pair_t));
                        if (!nb || !nt) {
                            free(nb ? nb : buf); free(nt ? nt : tmp);
                            free(bstart); free(bend); free(bidx); free(bsyn);
                            W->oom = 1; return NULL;
                        }
                        buf = nb; tmp = nt;
                    }
                    buf[cnt++] = (pair_t){ ulo ^ bsyn[v].lo, uhi ^ bsyn[v].hi, ui, bidx[v] };
                }
            }
        }
        lsd_radix_sort_pairs(buf, tmp, cnt, C->r_chk);

        size_t p1 = 0, p2 = 0;
        while (p1 < (size_t)n && p2 < cnt) {
            int cmp = syn_cmp((syn128_t){ W->s1_sorted[p1].lo, W->s1_sorted[p1].hi },
                              (syn128_t){ buf[p2].lo, buf[p2].hi });
            if (cmp < 0) p1++;
            else if (cmp > 0) p2++;
            else {
                uint64_t lo = W->s1_sorted[p1].lo, hi = W->s1_sorted[p1].hi;
                size_t q2 = p2;
                while (q2 < cnt && buf[q2].lo == lo && buf[q2].hi == hi) {
                    uint32_t c0 = W->s1_sorted[p1].i;
                    if (c0 != buf[q2].i && c0 != buf[q2].j) {
                        W->w3_acc_raw++;
                        uint32_t cols[3] = { c0, buf[q2].i, buf[q2].j };
                        if (label_xor_nonzero_arr(C, cols, 3U)) W->w3_harm_raw++;
                    }
                    q2++;
                }
                p1++;
            }
        }

        for (size_t a = 0; a < cnt; ) {
            size_t b = a + 1U;
            while (b < cnt && buf[b].lo == buf[a].lo && buf[b].hi == buf[a].hi) b++;
            if (b - a >= 2U) {
                for (size_t u = a; u < b; u++) {
                    for (size_t v = u + 1U; v < b; v++) {
                        if (buf[u].i != buf[v].i && buf[u].i != buf[v].j &&
                            buf[u].j != buf[v].i && buf[u].j != buf[v].j) {
                            W->w4_acc_raw++;
                            uint32_t cols[4] = { buf[u].i, buf[u].j, buf[v].i, buf[v].j };
                            if (label_xor_nonzero_arr(C, cols, 4U)) {
                                W->w4_harm_raw++;
                                if (!W->has_w4_wit) {
                                    W->has_w4_wit = 1;
                                    memcpy(W->w4_wit, cols, sizeof(cols));
                                }
                            }
                        }
                    }
                }
            }
            a = b;
        }
        W->completed_passes++;
    }
    free(buf); free(tmp); free(bstart); free(bend); free(bidx); free(bsyn);
    W->completed = 1;
    return NULL;
}

static int run_w1_to_w4_sort(const code_t *C, uint32_t n_passes, int n_threads, dist_res_t *R) {
    double t0 = now_sec();
    uint32_t n = C->n;
    pair_t *s1 = malloc((size_t)n * sizeof(pair_t));
    pair_t *s1_tmp = malloc((size_t)n * sizeof(pair_t));
    if (!s1 || !s1_tmp) { free(s1); free(s1_tmp); return -1; }
    for (uint32_t i = 0; i < n; i++) {
        if (syn_is_zero(C->syns[i])) {
            R->w1_acc++;
            uint32_t c1[1] = { i };
            if (label_xor_nonzero_arr(C, c1, 1U)) R->w1_harm++;
        }
        s1[i] = (pair_t){ C->syns[i].lo, C->syns[i].hi, i, 0 };
    }
    lsd_radix_sort_pairs(s1, s1_tmp, (size_t)n, C->r_chk);
    free(s1_tmp);
    for (uint32_t a = 0; a < n; ) {
        uint32_t b = a + 1U;
        while (b < n && s1[b].lo == s1[a].lo && s1[b].hi == s1[a].hi) b++;
        if (b - a >= 2U) {
            for (uint32_t u = a; u < b; u++) {
                for (uint32_t v = u + 1U; v < b; v++) {
                    R->w2_acc++;
                    uint32_t c2[2] = { s1[u].i, s1[v].i };
                    if (label_xor_nonzero_arr(C, c2, 2U)) R->w2_harm++;
                }
            }
        }
        a = b;
    }

    int nt = n_threads > 1 ? n_threads : 1;
    if (nt > 8) nt = 8;
    if ((uint32_t)nt > n_passes) nt = (int)n_passes;
    pthread_t th[8];
    w4_worker_t workers[8];
    int created = 0, err = 0;
    for (int t = 0; t < nt; t++) {
        memset(&workers[t], 0, sizeof(workers[t]));
        workers[t].C = C; workers[t].s1_sorted = s1; workers[t].n_passes = n_passes;
        workers[t].p_start = (n_passes * (uint32_t)t) / (uint32_t)nt;
        workers[t].p_end = (n_passes * (uint32_t)(t + 1)) / (uint32_t)nt;
        int rc = pthread_create(&th[t], NULL, w4_sort_worker, &workers[t]);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_create failed for w4_sort_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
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
            fprintf(stderr, "ERROR: pthread_join failed for w4_sort_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
            err = 1;
            continue;
        }
        if (workers[t].oom) {
            fprintf(stderr, "ERROR: OOM in w4_sort_worker[%d]\n", t);
            err = 1;
        }
        uint32_t exp_passes = workers[t].p_end - workers[t].p_start;
        if (!workers[t].completed || workers[t].completed_passes != exp_passes) {
            fprintf(stderr, "ERROR: w4_sort_worker[%d] incomplete (completed=%d, passes=%u/%u)\n",
                    t, workers[t].completed, workers[t].completed_passes, exp_passes);
            err = 1;
        }
        total_completed_passes += workers[t].completed_passes;
        w3a += workers[t].w3_acc_raw; w3h += workers[t].w3_harm_raw;
        w4a += workers[t].w4_acc_raw; w4h += workers[t].w4_harm_raw;
        if (!R->has_w4_wit && workers[t].has_w4_wit) {
            R->has_w4_wit = 1;
            memcpy(R->w4_wit, workers[t].w4_wit, sizeof(R->w4_wit));
        }
    }
    free(s1);
    if (err || created != nt || total_completed_passes != n_passes) {
        fprintf(stderr, "ERROR: w4_sort_worker execution failed (created=%d/%d, passes=%u/%u)\n",
                created, nt, total_completed_passes, n_passes);
        return -1;
    }
    if ((w3a % 3ULL) || (w3h % 3ULL) || (w4a % 3ULL) || (w4h % 3ULL)) return -1;
    R->w3_acc = w3a / 3ULL; R->w3_harm = w3h / 3ULL;
    R->w4_acc = w4a / 3ULL; R->w4_harm = w4h / 3ULL;
    R->w1_4_sec = now_sec() - t0;
    return 0;
}

/* ------------------------------------------------------------------------- w5 Sorted-Prefix Binary Search */

typedef struct {
    const code_t *C;
    uint32_t n_buckets;
    const uint64_t *slo, *shi;
    const uint32_t *orig_idx, *blk_start, *blk_end;
    uint32_t b_start, b_end;
    uint64_t w5_acc_raw, w5_harm_raw;
    int has_w5_wit;
    uint32_t w5_wit[5];
    int oom;
    uint32_t completed_buckets;
    int completed;
} w5_sort_job_t;

static void *w5_sort_worker(void *arg) {
    w5_sort_job_t *J = (w5_sort_job_t *)arg;
    const code_t *C = J->C;
    uint32_t n = C->n, NB = J->n_buckets, bmask = NB - 1U;
    const uint64_t *slo = J->slo, *shi = J->shi;
    const uint32_t *orig_idx = J->orig_idx, *blk_start = J->blk_start, *blk_end = J->blk_end;

    const uint32_t BM_BITS = 22U;
    const uint64_t BM_MASK = (1ULL << BM_BITS) - 1ULL;
    uint64_t *bm = malloc((1ULL << (BM_BITS - 6U)) * sizeof(uint64_t));
    uint32_t *pref = malloc((65536U + 1U) * sizeof(uint32_t));
    uint64_t approx = ((uint64_t)n * (uint64_t)(n - 1U) / 2ULL) / (uint64_t)NB;
    size_t cap = (size_t)(approx * 3ULL / 2ULL + 16384ULL);
    pair_t *pairs = malloc(cap * sizeof(pair_t));
    pair_t *ptmp = malloc(cap * sizeof(pair_t));
    if (!bm || !pref || !pairs || !ptmp) {
        free(bm); free(pref); free(pairs); free(ptmp); J->oom = 1; return NULL;
    }

    for (uint32_t b = J->b_start; b < J->b_end; b++) {
        memset(bm, 0, (1ULL << (BM_BITS - 6U)) * sizeof(uint64_t));
        size_t cnt = 0;
        for (uint32_t p = 0; p < NB; p++) {
            uint32_t q = p ^ b;
            if (q < p) continue;
            uint32_t ps = blk_start[p], pe = blk_end[p], qs = blk_start[q], qe = blk_end[q];
            for (uint32_t u = ps; u < pe; u++) {
                uint32_t v0 = (p == q) ? (u + 1U) : qs;
                uint64_t ulo = slo[u], uhi = shi[u];
                for (uint32_t v = v0; v < qe; v++) {
                    if (cnt == cap) {
                        cap = cap * 3U / 2U + 16384U;
                        pair_t *np = realloc(pairs, cap * sizeof(pair_t));
                        pair_t *nt = realloc(ptmp, cap * sizeof(pair_t));
                        if (!np || !nt) { free(np ? np : pairs); free(nt ? nt : ptmp); free(bm); free(pref); J->oom = 1; return NULL; }
                        pairs = np; ptmp = nt;
                    }
                    uint64_t xlo = ulo ^ slo[v], xhi = uhi ^ shi[v];
                    uint32_t h1 = (uint32_t)(mix64(xlo ^ (xhi * 0x9e3779b97f4a7c15ULL)) & BM_MASK);
                    bm[h1 >> 6] |= (1ULL << (h1 & 63U));
                    pairs[cnt++] = (pair_t){ xhi, xlo, u, v };
                }
            }
        }
        lsd_radix_sort_pairs(pairs, ptmp, cnt, 128U);
        memset(pref, 0, (65536U + 1U) * sizeof(uint32_t));
        for (size_t idx = 0; idx < cnt; idx++) pref[((pairs[idx].hi >> 48) & 0xFFFFU) + 1U]++;
        for (uint32_t k = 0; k < 65536U; k++) pref[k + 1U] += pref[k];

        for (uint32_t i = 0; i < n; i++) {
            uint64_t ilo = slo[i], ihi = shi[i];
            for (uint32_t j = i + 1U; j < n; j++) {
                uint64_t ijlo = ilo ^ slo[j], ijhi = ihi ^ shi[j];
                uint32_t q = bucket_e1(ijlo, ijhi, bmask) ^ b;
                uint32_t ke = blk_end[q];
                if (ke <= j + 1U) continue;
                uint32_t ks = blk_start[q];
                if (ks <= j) ks = j + 1U;
                for (uint32_t k = ks; k < ke; k++) {
                    uint64_t xlo = ijlo ^ slo[k], xhi = ijhi ^ shi[k];
                    uint32_t h1 = (uint32_t)(mix64(xlo ^ (xhi * 0x9e3779b97f4a7c15ULL)) & BM_MASK);
                    if (!((bm[h1 >> 6] >> (h1 & 63U)) & 1ULL)) continue;
                    uint32_t pkey = (uint32_t)((xlo >> 48) & 0xFFFFU);
                    uint32_t lo_i = pref[pkey], hi_i = pref[pkey + 1U];
                    while (lo_i < hi_i) {
                        uint32_t mid = lo_i + ((hi_i - lo_i) >> 1);
                        if (pairs[mid].hi < xlo || (pairs[mid].hi == xlo && pairs[mid].lo < xhi)) lo_i = mid + 1U;
                        else hi_i = mid;
                    }
                    while (lo_i < (uint32_t)cnt && pairs[lo_i].hi == xlo && pairs[lo_i].lo == xhi) {
                        uint32_t u = pairs[lo_i].i, v = pairs[lo_i].j;
                        if (u != i && u != j && u != k && v != i && v != j && v != k) {
                            J->w5_acc_raw++;
                            uint32_t cols[5] = { orig_idx[i], orig_idx[j], orig_idx[k], orig_idx[u], orig_idx[v] };
                            if (label_xor_nonzero_arr(C, cols, 5U)) {
                                J->w5_harm_raw++;
                                if (!J->has_w5_wit) { J->has_w5_wit = 1; memcpy(J->w5_wit, cols, sizeof(cols)); }
                            }
                        }
                        lo_i++;
                    }
                }
            }
        }
        J->completed_buckets++;
    }
    free(bm); free(pref); free(pairs); free(ptmp);
    J->completed = 1;
    return NULL;
}

static int run_w5_sort(const code_t *C, uint32_t B_BITS, int n_threads, dist_res_t *R) {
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
    for (uint32_t i = 0; i < n; i++) cnt[bucket_e1(C->syns[i].lo, C->syns[i].hi, bmask)]++;
    uint32_t acc = 0;
    for (uint32_t b = 0; b < NB; b++) { blk_start[b] = acc; cur[b] = acc; acc += cnt[b]; blk_end[b] = acc; }
    for (uint32_t i = 0; i < n; i++) {
        uint32_t pos = cur[bucket_e1(C->syns[i].lo, C->syns[i].hi, bmask)]++;
        slo[pos] = C->syns[i].lo; shi[pos] = C->syns[i].hi; orig_idx[pos] = i;
    }
    free(cnt); free(cur);

    int nt = n_threads > 1 ? n_threads : 1;
    if (nt > 8) nt = 8;
    pthread_t th[8];
    w5_sort_job_t jobs[8];
    int created = 0, err = 0;
    for (int t = 0; t < nt; t++) {
        memset(&jobs[t], 0, sizeof(jobs[t]));
        jobs[t].C = C; jobs[t].n_buckets = NB;
        jobs[t].slo = slo; jobs[t].shi = shi; jobs[t].orig_idx = orig_idx;
        jobs[t].blk_start = blk_start; jobs[t].blk_end = blk_end;
        jobs[t].b_start = (NB * (uint32_t)t) / (uint32_t)nt;
        jobs[t].b_end = (NB * (uint32_t)(t + 1)) / (uint32_t)nt;
        int rc = pthread_create(&th[t], NULL, w5_sort_worker, &jobs[t]);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_create failed for w5_sort_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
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
            fprintf(stderr, "ERROR: pthread_join failed for w5_sort_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
            err = 1;
            continue;
        }
        if (jobs[t].oom) {
            fprintf(stderr, "ERROR: OOM in w5_sort_worker[%d]\n", t);
            err = 1;
        }
        uint32_t exp_buckets = jobs[t].b_end - jobs[t].b_start;
        if (!jobs[t].completed || jobs[t].completed_buckets != exp_buckets) {
            fprintf(stderr, "ERROR: w5_sort_worker[%d] incomplete (completed=%d, buckets=%u/%u)\n",
                    t, jobs[t].completed, jobs[t].completed_buckets, exp_buckets);
            err = 1;
        }
        total_completed_buckets += jobs[t].completed_buckets;
        a5 += jobs[t].w5_acc_raw; h5 += jobs[t].w5_harm_raw;
        if (!R->has_w5_wit && jobs[t].has_w5_wit) {
            R->has_w5_wit = 1; memcpy(R->w5_wit, jobs[t].w5_wit, sizeof(R->w5_wit));
        }
    }
    free(slo); free(shi); free(orig_idx); free(blk_start); free(blk_end);
    if (err || created != nt || total_completed_buckets != NB) {
        fprintf(stderr, "ERROR: w5_sort_worker execution failed (created=%d/%d, buckets=%u/%u)\n",
                created, nt, total_completed_buckets, NB);
        return -1;
    }
    if ((a5 % 10ULL) || (h5 % 10ULL)) return -1;
    R->w5_acc = a5 / 10ULL; R->w5_harm = h5 / 10ULL;
    R->w5_sec = now_sec() - t0;
    return 0;
}

/* ------------------------------------------------------------------------- w6 Unreduced LSD Radix Sort & Sweep */

typedef struct {
    const code_t *C;
    uint32_t B_BITS;
    uint32_t NB;
    int use_trip16; /* 1 when r_chk <= 64 + B_BITS and raw low-bit bucketing is balanced */
    const uint64_t *slo, *shi;
    const uint32_t *orig_idx, *bs, *be;
    uint32_t p_start, p_end;
    uint64_t w6_acc_raw, w6_harm_raw;
    int has_w6_wit;
    uint32_t w6_wit[6];
    int oom;
    uint32_t completed_passes;
    int completed;
} w6_sort_job_t;

static void *w6_sort_worker(void *arg) {
    w6_sort_job_t *J = (w6_sort_job_t *)arg;
    const code_t *C = J->C;
    uint32_t n = C->n, B_BITS = J->B_BITS, NB = J->NB, bmask = NB - 1U;
    const uint64_t *slo = J->slo, *shi = J->shi;
    const uint32_t *orig = J->orig_idx, *bs = J->bs, *be = J->be;
    uint64_t tot_trips = ((uint64_t)n * (uint64_t)(n - 1U) / 2ULL) * (uint64_t)(n - 2U) / 3ULL;
    size_t cap = (size_t)(tot_trips / (uint64_t)NB * 5ULL / 4ULL + 65536ULL);

    if (J->use_trip16) {
        trip16_t *buf = malloc(cap * sizeof(trip16_t));
        trip16_t *tmp = malloc(cap * sizeof(trip16_t));
        if (!buf || !tmp) { free(buf); free(tmp); J->oom = 1; return NULL; }
        uint32_t rem_bits = (C->r_chk > B_BITS) ? (C->r_chk - B_BITS) : 1U;
        uint32_t n_bytes = (rem_bits + 7U) / 8U;
        if (n_bytes > 8U) n_bytes = 8U;
        uint32_t hi_shift = 64U - B_BITS;

        for (uint32_t pass = J->p_start; pass < J->p_end; pass++) {
            size_t cnt = 0;
            for (uint32_t i = 0; i < n; i++) {
                uint64_t ilo = slo[i], ihi = shi[i];
                for (uint32_t j = i + 1U; j < n; j++) {
                    uint64_t ijlo = ilo ^ slo[j];
                    uint32_t q = ((uint32_t)ijlo & bmask) ^ pass;
                    uint32_t ke = be[q];
                    if (ke <= j + 1U) continue;
                    uint32_t ks = bs[q];
                    if (ks <= j) ks = j + 1U;
                    uint64_t ijhi = ihi ^ shi[j];
                    uint64_t ij_pack = (uint64_t)i | ((uint64_t)j << 20);
                    for (uint32_t k = ks; k < ke; k++) {
                        if (cnt == cap) {
                            cap = cap * 3U / 2U + 65536U;
                            trip16_t *nb = realloc(buf, cap * sizeof(trip16_t));
                            trip16_t *nt = realloc(tmp, cap * sizeof(trip16_t));
                            if (!nb || !nt) { free(nb ? nb : buf); free(nt ? nt : tmp); J->oom = 1; return NULL; }
                            buf = nb; tmp = nt;
                        }
                        uint64_t xlo = ijlo ^ slo[k];
                        uint64_t xhi = ijhi ^ shi[k];
                        uint64_t key = (xlo >> B_BITS) | (B_BITS > 0 ? (xhi << hi_shift) : 0ULL);
                        buf[cnt++] = (trip16_t){ key, ij_pack | ((uint64_t)k << 40) };
                    }
                }
            }
            lsd_radix_sort_trip16(buf, tmp, cnt, n_bytes);
            for (size_t a = 0; a < cnt; ) {
                size_t b = a + 1U;
                while (b < cnt && buf[b].key == buf[a].key) b++;
                if (b - a >= 2U) {
                    for (size_t u = a; u < b; u++) {
                        uint32_t ui = (uint32_t)(buf[u].ijk & 0xFFFFFU);
                        uint32_t uj = (uint32_t)((buf[u].ijk >> 20) & 0xFFFFFU);
                        uint32_t uk = (uint32_t)((buf[u].ijk >> 40) & 0xFFFFFU);
                        for (size_t v = u + 1U; v < b; v++) {
                            uint32_t vi = (uint32_t)(buf[v].ijk & 0xFFFFFU);
                            uint32_t vj = (uint32_t)((buf[v].ijk >> 20) & 0xFFFFFU);
                            uint32_t vk = (uint32_t)((buf[v].ijk >> 40) & 0xFFFFFU);
                            if (ui!=vi && ui!=vj && ui!=vk && uj!=vi && uj!=vj && uj!=vk && uk!=vi && uk!=vj && uk!=vk) {
                                J->w6_acc_raw++;
                                uint32_t cols[6] = { orig[ui], orig[uj], orig[uk], orig[vi], orig[vj], orig[vk] };
                                if (label_xor_nonzero_arr(C, cols, 6U)) {
                                    J->w6_harm_raw++;
                                    if (!J->has_w6_wit) { J->has_w6_wit = 1; memcpy(J->w6_wit, cols, sizeof(cols)); }
                                }
                            }
                        }
                    }
                }
                a = b;
            }
            J->completed_passes++;
        }
        free(buf); free(tmp);
    } else {
        trip24_t *buf = malloc(cap * sizeof(trip24_t));
        trip24_t *tmp = malloc(cap * sizeof(trip24_t));
        if (!buf || !tmp) { free(buf); free(tmp); J->oom = 1; return NULL; }
        for (uint32_t pass = J->p_start; pass < J->p_end; pass++) {
            size_t cnt = 0;
            for (uint32_t i = 0; i < n; i++) {
                uint64_t ilo = slo[i], ihi = shi[i];
                for (uint32_t j = i + 1U; j < n; j++) {
                    uint64_t ijlo = ilo ^ slo[j], ijhi = ihi ^ shi[j];
                    uint32_t q = bucket_e1(ijlo, ijhi, bmask) ^ pass;
                    uint32_t ke = be[q];
                    if (ke <= j + 1U) continue;
                    uint32_t ks = bs[q];
                    if (ks <= j) ks = j + 1U;
                    uint64_t ij_pack = (uint64_t)i | ((uint64_t)j << 20);
                    for (uint32_t k = ks; k < ke; k++) {
                        if (cnt == cap) {
                            cap = cap * 3U / 2U + 65536U;
                            trip24_t *nb = realloc(buf, cap * sizeof(trip24_t));
                            trip24_t *nt = realloc(tmp, cap * sizeof(trip24_t));
                            if (!nb || !nt) { free(nb ? nb : buf); free(nt ? nt : tmp); J->oom = 1; return NULL; }
                            buf = nb; tmp = nt;
                        }
                        buf[cnt++] = (trip24_t){ ijlo ^ slo[k], ijhi ^ shi[k], ij_pack | ((uint64_t)k << 40) };
                    }
                }
            }
            lsd_radix_sort_trip24(buf, tmp, cnt);
            for (size_t a = 0; a < cnt; ) {
                size_t b = a + 1U;
                while (b < cnt && buf[b].lo == buf[a].lo && buf[b].hi == buf[a].hi) b++;
                if (b - a >= 2U) {
                    for (size_t u = a; u < b; u++) {
                        uint32_t ui = (uint32_t)(buf[u].ijk & 0xFFFFFU);
                        uint32_t uj = (uint32_t)((buf[u].ijk >> 20) & 0xFFFFFU);
                        uint32_t uk = (uint32_t)((buf[u].ijk >> 40) & 0xFFFFFU);
                        for (size_t v = u + 1U; v < b; v++) {
                            uint32_t vi = (uint32_t)(buf[v].ijk & 0xFFFFFU);
                            uint32_t vj = (uint32_t)((buf[v].ijk >> 20) & 0xFFFFFU);
                            uint32_t vk = (uint32_t)((buf[v].ijk >> 40) & 0xFFFFFU);
                            if (ui!=vi && ui!=vj && ui!=vk && uj!=vi && uj!=vj && uj!=vk && uk!=vi && uk!=vj && uk!=vk) {
                                J->w6_acc_raw++;
                                uint32_t cols[6] = { orig[ui], orig[uj], orig[uk], orig[vi], orig[vj], orig[vk] };
                                if (label_xor_nonzero_arr(C, cols, 6U)) {
                                    J->w6_harm_raw++;
                                    if (!J->has_w6_wit) { J->has_w6_wit = 1; memcpy(J->w6_wit, cols, sizeof(cols)); }
                                }
                            }
                        }
                    }
                }
                a = b;
            }
            J->completed_passes++;
        }
        free(buf); free(tmp);
    }
    J->completed = 1;
    return NULL;
}

static int run_w6_unreduced_sort(const code_t *C, uint32_t B_BITS, int n_threads, dist_res_t *R) {
    double t0 = now_sec();
    uint32_t n = C->n, NB = 1U << B_BITS, bmask = NB - 1U;
    /* Use compact 16-byte key path only if r_chk <= 64 + B_BITS AND low-bit bucketing is well-balanced */
    int use_t16 = (C->r_chk <= 64U + B_BITS && B_BITS >= 1U && B_BITS <= 12U) ? 1 : 0;
    if (use_t16) {
        uint32_t *test_cnt = calloc((size_t)NB, sizeof(uint32_t));
        if (!test_cnt) return -1;
        for (uint32_t i = 0; i < n; i++) test_cnt[C->syns[i].lo & bmask]++;
        uint32_t mx = 0;
        for (uint32_t b = 0; b < NB; b++) if (test_cnt[b] > mx) mx = test_cnt[b];
        free(test_cnt);
        if (mx > (n / NB) * 4U + 32U) use_t16 = 0;
    }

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
    for (uint32_t i = 0; i < n; i++) {
        uint32_t b = use_t16 ? (uint32_t)(C->syns[i].lo & bmask) : bucket_e1(C->syns[i].lo, C->syns[i].hi, bmask);
        cnt[b]++;
    }
    uint32_t acc = 0;
    for (uint32_t b = 0; b < NB; b++) { bs[b] = acc; cur[b] = acc; acc += cnt[b]; be[b] = acc; }
    for (uint32_t i = 0; i < n; i++) {
        uint32_t b = use_t16 ? (uint32_t)(C->syns[i].lo & bmask) : bucket_e1(C->syns[i].lo, C->syns[i].hi, bmask);
        uint32_t pos = cur[b]++;
        slo[pos] = C->syns[i].lo; shi[pos] = C->syns[i].hi; orig[pos] = i;
    }
    free(cnt); free(cur);

    int nt = n_threads > 1 ? n_threads : 1;
    if (nt > 8) nt = 8;
    pthread_t th[8];
    w6_sort_job_t jobs[8];
    int created = 0, err = 0;
    for (int t = 0; t < nt; t++) {
        memset(&jobs[t], 0, sizeof(jobs[t]));
        jobs[t].C = C; jobs[t].B_BITS = B_BITS; jobs[t].NB = NB; jobs[t].use_trip16 = use_t16;
        jobs[t].slo = slo; jobs[t].shi = shi; jobs[t].orig_idx = orig; jobs[t].bs = bs; jobs[t].be = be;
        jobs[t].p_start = (NB * (uint32_t)t) / (uint32_t)nt;
        jobs[t].p_end = (NB * (uint32_t)(t + 1)) / (uint32_t)nt;
        int rc = pthread_create(&th[t], NULL, w6_sort_worker, &jobs[t]);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_create failed for w6_sort_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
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
            fprintf(stderr, "ERROR: pthread_join failed for w6_sort_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
            err = 1;
            continue;
        }
        if (jobs[t].oom) {
            fprintf(stderr, "ERROR: OOM in w6_sort_worker[%d]\n", t);
            err = 1;
        }
        uint32_t exp_passes = jobs[t].p_end - jobs[t].p_start;
        if (!jobs[t].completed || jobs[t].completed_passes != exp_passes) {
            fprintf(stderr, "ERROR: w6_sort_worker[%d] incomplete (completed=%d, passes=%u/%u)\n",
                    t, jobs[t].completed, jobs[t].completed_passes, exp_passes);
            err = 1;
        }
        total_completed_passes += jobs[t].completed_passes;
        a6 += jobs[t].w6_acc_raw; h6 += jobs[t].w6_harm_raw;
        if (!R->has_w6_wit && jobs[t].has_w6_wit) {
            R->has_w6_wit = 1; memcpy(R->w6_wit, jobs[t].w6_wit, sizeof(R->w6_wit));
        }
    }
    free(slo); free(shi); free(orig); free(bs); free(be);
    if (err || created != nt || total_completed_passes != NB) {
        fprintf(stderr, "ERROR: w6_sort_worker execution failed (created=%d/%d, passes=%u/%u)\n",
                created, nt, total_completed_passes, NB);
        return -1;
    }
    if ((a6 % 10ULL) || (h6 % 10ULL)) return -1;
    R->w6_acc = a6 / 10ULL; R->w6_harm = h6 / 10ULL;
    R->w6_sec = now_sec() - t0;
    return 0;
}

/* ------------------------------------------------------------------------- w6..w7 Symmetry-Reduced Sorted Prefix MITM */

#define MAX_SYM_ORBITS 128U

typedef struct {
    const code_t *C;
    uint32_t n_ko;
    uint32_t NB, bmask;
    const uint32_t *orb_start;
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
} w7_sort_job_t;

static inline void hash4_l3(uint64_t lo, uint64_t hi, uint32_t *h1, uint32_t *h2, uint32_t *h3, uint32_t *h4) {
    /* 4 x 2^25 bits = 16 MB per thread (48 MB across 3 threads); <0.01% FP rate */
    const uint64_t M = (1ULL << 25) - 1ULL;
    uint64_t m1 = mix64(lo ^ (hi * 0x9e3779b97f4a7c15ULL));
    uint64_t m2 = mix64(hi ^ (lo * 0xbf58476d1ce4e5b9ULL));
    *h1 = (uint32_t)(m1 & M);
    *h2 = (uint32_t)((m1 >> 25) & M);
    *h3 = (uint32_t)(m2 & M);
    *h4 = (uint32_t)((m2 >> 25) & M);
}

static void bucket_sort_trip24_by_lo_hi(trip24_t **p_arr, trip24_t **p_tmp, size_t cnt, uint32_t *pref, uint32_t *cur) {
    trip24_t *src = *p_arr, *dst = *p_tmp;
    memset(pref, 0, (65536U + 1U) * sizeof(uint32_t));
    for (size_t i = 0; i < cnt; i++) pref[((src[i].lo >> 48) & 0xFFFFU) + 1U]++;
    for (uint32_t k = 0; k < 65536U; k++) {
        pref[k + 1U] += pref[k];
        cur[k] = pref[k];
    }
    for (size_t i = 0; i < cnt; i++) {
        uint32_t b = (uint32_t)((src[i].lo >> 48) & 0xFFFFU);
        dst[cur[b]++] = src[i];
    }
    /* Sort each tiny (~57-element) L1-resident bucket in-place by (lo, hi) using shell/insertion sort */
    for (uint32_t b = 0; b < 65536U; b++) {
        uint32_t s = pref[b], e = pref[b + 1U];
        uint32_t len = e - s;
        if (len <= 1U) continue;
        if (len > 32U) {
            for (uint32_t gap = len >> 1; gap > 0U; gap >>= 1) {
                for (uint32_t i = s + gap; i < e; i++) {
                    trip24_t v = dst[i];
                    uint32_t j = i;
                    while (j >= s + gap && (dst[j - gap].lo > v.lo || (dst[j - gap].lo == v.lo && dst[j - gap].hi > v.hi))) {
                        dst[j] = dst[j - gap];
                        j -= gap;
                    }
                    dst[j] = v;
                }
            }
        } else {
            for (uint32_t i = s + 1U; i < e; i++) {
                trip24_t v = dst[i];
                uint32_t j = i;
                while (j > s && (dst[j - 1U].lo > v.lo || (dst[j - 1U].lo == v.lo && dst[j - 1U].hi > v.hi))) {
                    dst[j] = dst[j - 1U];
                    j--;
                }
                dst[j] = v;
            }
        }
    }
    *p_arr = dst;
    *p_tmp = src;
}

static void *w7_sort_worker(void *arg) {
    w7_sort_job_t *J = (w7_sort_job_t *)arg;
    const code_t *C = J->C;
    uint32_t NB = J->NB, bmask = J->bmask;
    uint32_t n0 = J->ns[0];
    const uint64_t *slo0 = J->slo[0], *shi0 = J->shi[0];
    const uint32_t *col0 = J->col[0], *bs0 = J->bs[0], *be0 = J->be[0];

    uint64_t tot_trips = ((uint64_t)n0 * (uint64_t)(n0 - 1U) / 2ULL) * (uint64_t)(n0 - 2U) / 3ULL;
    size_t cap = (size_t)(tot_trips / (uint64_t)NB * 5ULL / 4ULL + 32768ULL);
    trip24_t *arr = malloc(cap * sizeof(trip24_t));
    trip24_t *tmp = malloc(cap * sizeof(trip24_t));
    uint32_t *pref = malloc((65536U + 1U) * sizeof(uint32_t));
    uint32_t *bcur = malloc(65536U * sizeof(uint32_t));
    const size_t BM_WORDS = 1ULL << (25 - 6); /* 4 MB per bitmap */
    uint64_t *bm1 = malloc(BM_WORDS * sizeof(uint64_t));
    uint64_t *bm2 = malloc(BM_WORDS * sizeof(uint64_t));
    uint64_t *bm3 = malloc(BM_WORDS * sizeof(uint64_t));
    uint64_t *bm4 = malloc(BM_WORDS * sizeof(uint64_t));
    if (!arr || !tmp || !pref || !bcur || !bm1 || !bm2 || !bm3 || !bm4) {
        free(arr); free(tmp); free(pref); free(bcur); free(bm1); free(bm2); free(bm3); free(bm4);
        J->oom = 1; return NULL;
    }

    for (uint32_t pass = J->p_start; pass < J->p_end; pass++) {
        memset(bm1, 0, BM_WORDS * sizeof(uint64_t));
        memset(bm2, 0, BM_WORDS * sizeof(uint64_t));
        memset(bm3, 0, BM_WORDS * sizeof(uint64_t));
        memset(bm4, 0, BM_WORDS * sizeof(uint64_t));
        size_t cnt = 0;

        /* 1. Build sorted right-side triples (e < f < g) in pass + 4 bitmaps */
        for (uint32_t i = 0; i < n0; i++) {
            uint64_t ilo = slo0[i], ihi = shi0[i];
            for (uint32_t j = i + 1U; j < n0; j++) {
                uint64_t ijlo = ilo ^ slo0[j], ijhi = ihi ^ shi0[j];
                uint32_t q = bucket_e1(ijlo, ijhi, bmask) ^ pass;
                uint32_t ke = be0[q];
                if (ke <= j + 1U) continue;
                uint32_t ks = bs0[q];
                if (ks <= j) ks = j + 1U;
                uint64_t ij_pack = (uint64_t)i | ((uint64_t)j << 20);
                for (uint32_t k = ks; k < ke; k++) {
                    if (cnt == cap) {
                        cap = cap * 3U / 2U + 32768U;
                        trip24_t *na = realloc(arr, cap * sizeof(trip24_t));
                        trip24_t *nt = realloc(tmp, cap * sizeof(trip24_t));
                        if (!na || !nt) {
                            free(na ? na : arr); free(nt ? nt : tmp); free(pref); free(bcur);
                            free(bm1); free(bm2); free(bm3); free(bm4);
                            J->oom = 1; return NULL;
                        }
                        arr = na; tmp = nt;
                    }
                    uint64_t xlo = ijlo ^ slo0[k], xhi = ijhi ^ shi0[k];
                    uint32_t h1, h2, h3, h4;
                    hash4_l3(xlo, xhi, &h1, &h2, &h3, &h4);
                    bm1[h1 >> 6] |= (1ULL << (h1 & 63U));
                    bm2[h2 >> 6] |= (1ULL << (h2 & 63U));
                    bm3[h3 >> 6] |= (1ULL << (h3 & 63U));
                    bm4[h4 >> 6] |= (1ULL << (h4 & 63U));
                    arr[cnt++] = (trip24_t){ xlo, xhi, ij_pack | ((uint64_t)k << 40) };
                }
            }
        }
        bucket_sort_trip24_by_lo_hi(&arr, &tmp, cnt, pref, bcur);

        /* 2. Query orbit-ordered (rep[o], b, c) for w6 and (rep[o], b, c, d) for w7 via prefix binary search! */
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
                    uint32_t q = bucket_e1(rblo, rbhi, bmask) ^ pass;
                    uint32_t ce = be[q];
                    if (ce <= b + 1U) continue;
                    uint32_t cs = bs[q];
                    if (cs <= b) cs = b + 1U;
                    for (uint32_t c = cs; c < ce; c++) {
                        if (col[c] == rcol) continue;
                        uint64_t xlo = rblo ^ slo[c], xhi = rbhi ^ shi[c];
                        uint32_t h1, h2, h3, h4;
                        hash4_l3(xlo, xhi, &h1, &h2, &h3, &h4);
                        if (!((bm1[h1 >> 6] >> (h1 & 63U)) & 1ULL)) continue;
                        if (!((bm2[h2 >> 6] >> (h2 & 63U)) & 1ULL)) continue;
                        if (!((bm3[h3 >> 6] >> (h3 & 63U)) & 1ULL)) continue;
                        if (!((bm4[h4 >> 6] >> (h4 & 63U)) & 1ULL)) continue;
                        uint32_t pkey = (uint32_t)((xlo >> 48) & 0xFFFFU);
                        uint32_t lo_i = pref[pkey], hi_i = pref[pkey + 1U];
                        while (lo_i < hi_i) {
                            uint32_t mid = lo_i + ((hi_i - lo_i) >> 1);
                            if (arr[mid].lo < xlo || (arr[mid].lo == xlo && arr[mid].hi < xhi)) lo_i = mid + 1U;
                            else hi_i = mid;
                        }
                        while (lo_i < (uint32_t)cnt && arr[lo_i].lo == xlo && arr[lo_i].hi == xhi) {
                            uint32_t ei = col0[(uint32_t)(arr[lo_i].ijk & 0xFFFFFU)];
                            uint32_t ej = col0[(uint32_t)((arr[lo_i].ijk >> 20) & 0xFFFFFU)];
                            uint32_t ek = col0[(uint32_t)((arr[lo_i].ijk >> 40) & 0xFFFFFU)];
                            uint32_t cb = col[b], cc = col[c];
                            if (ei!=rcol && ej!=rcol && ek!=rcol && ei!=cb && ej!=cb && ek!=cb && ei!=cc && ej!=cc && ek!=cc) {
                                J->w6_acc_hits++;
                                uint32_t cols[6] = { rcol, cb, cc, ei, ej, ek };
                                if (label_xor_nonzero_arr(C, cols, 6U)) {
                                    J->w6_harm_hits++;
                                    if (!J->has_w6_wit) { J->has_w6_wit = 1; memcpy(J->w6_wit, cols, sizeof(cols)); }
                                }
                            }
                            lo_i++;
                        }
                    }
                }
            }

            for (uint32_t b = 0; b < ns; b++) {
                if (col[b] == rcol) continue;
                uint64_t rblo = rlo ^ slo[b], rbhi = rhi ^ shi[b];
                for (uint32_t c = b + 1U; c < ns; c++) {
                    if (col[c] == rcol) continue;
                    uint64_t rbclo = rblo ^ slo[c], rbchi = rbhi ^ shi[c];
                    uint32_t q = bucket_e1(rbclo, rbchi, bmask) ^ pass;
                    uint32_t de = be[q];
                    if (de <= c + 1U) continue;
                    uint32_t ds = bs[q];
                    if (ds <= c) ds = c + 1U;
                    for (uint32_t d = ds; d < de; d++) {
                        if (col[d] == rcol) continue;
                        uint64_t xlo = rbclo ^ slo[d], xhi = rbchi ^ shi[d];
                        uint32_t h1, h2, h3, h4;
                        hash4_l3(xlo, xhi, &h1, &h2, &h3, &h4);
                        if (!((bm1[h1 >> 6] >> (h1 & 63U)) & 1ULL)) continue;
                        if (!((bm2[h2 >> 6] >> (h2 & 63U)) & 1ULL)) continue;
                        if (!((bm3[h3 >> 6] >> (h3 & 63U)) & 1ULL)) continue;
                        if (!((bm4[h4 >> 6] >> (h4 & 63U)) & 1ULL)) continue;
                        uint32_t pkey = (uint32_t)((xlo >> 48) & 0xFFFFU);
                        uint32_t lo_i = pref[pkey], hi_i = pref[pkey + 1U];
                        while (lo_i < hi_i) {
                            uint32_t mid = lo_i + ((hi_i - lo_i) >> 1);
                            if (arr[mid].lo < xlo || (arr[mid].lo == xlo && arr[mid].hi < xhi)) lo_i = mid + 1U;
                            else hi_i = mid;
                        }
                        while (lo_i < (uint32_t)cnt && arr[lo_i].lo == xlo && arr[lo_i].hi == xhi) {
                            uint32_t ei = col0[(uint32_t)(arr[lo_i].ijk & 0xFFFFFU)];
                            uint32_t ej = col0[(uint32_t)((arr[lo_i].ijk >> 20) & 0xFFFFFU)];
                            uint32_t ek = col0[(uint32_t)((arr[lo_i].ijk >> 40) & 0xFFFFFU)];
                            uint32_t cb = col[b], cc = col[c], cd = col[d];
                            if (ei!=rcol && ej!=rcol && ek!=rcol &&
                                ei!=cb && ej!=cb && ek!=cb &&
                                ei!=cc && ej!=cc && ek!=cc &&
                                ei!=cd && ej!=cd && ek!=cd) {
                                J->w7_acc_hits++;
                                uint32_t cols[7] = { rcol, cb, cc, cd, ei, ej, ek };
                                if (label_xor_nonzero_arr(C, cols, 7U)) {
                                    J->w7_harm_hits++;
                                    if (!J->has_w7_wit) { J->has_w7_wit = 1; memcpy(J->w7_wit, cols, sizeof(cols)); }
                                }
                            }
                            lo_i++;
                        }
                    }
                }
            }
            J->completed_orbits++;
        }
        J->completed_passes++;
    }
    free(arr); free(tmp); free(pref); free(bcur); free(bm1); free(bm2); free(bm3); free(bm4);
    J->completed = 1;
    return NULL;
}

static int run_w67_sym_sort(const code_t *C, uint32_t B_BITS, int check_w6, int n_threads, dist_res_t *R) {
    if (!C->aut_verified || C->n_orbits == 0 || C->n_orbits > MAX_SYM_ORBITS) {
        fprintf(stderr, "ERROR: w7 requires matrix-verified automorphism group with <= %u orbits\n", MAX_SYM_ORBITS);
        return -1;
    }
    double t0 = now_sec();
    uint32_t NB = 1U << B_BITS, bmask = NB - 1U;
    w7_sort_job_t proto;
    memset(&proto, 0, sizeof(proto));
    proto.C = C; proto.n_ko = C->n_orbits; proto.NB = NB; proto.bmask = bmask;
    proto.orb_start = C->orb_start; proto.check_w6 = check_w6;

    for (uint32_t o = 0; o < C->n_orbits; o++) {
        uint32_t base = C->orb_start[o];
        uint32_t ns = C->n - base;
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
            cnt[bucket_e1(C->syns[c].lo, C->syns[c].hi, bmask)]++;
        }
        uint32_t acc = 0;
        for (uint32_t b = 0; b < NB; b++) { proto.bs[o][b] = acc; cur[b] = acc; acc += cnt[b]; proto.be[o][b] = acc; }
        for (uint32_t i = 0; i < ns; i++) {
            uint32_t c = C->orb_order[base + i];
            uint32_t pos = cur[bucket_e1(C->syns[c].lo, C->syns[c].hi, bmask)]++;
            proto.slo[o][pos] = C->syns[c].lo;
            proto.shi[o][pos] = C->syns[c].hi;
            proto.col[o][pos] = c;
        }
        free(cnt); free(cur);
    }

    int nt = n_threads > 1 ? n_threads : 1;
    if (nt > 8) nt = 8;
    pthread_t th[8];
    w7_sort_job_t jobs[8];
    int created = 0, err = 0;
    for (int t = 0; t < nt; t++) {
        jobs[t] = proto;
        jobs[t].p_start = (NB * (uint32_t)t) / (uint32_t)nt;
        jobs[t].p_end = (NB * (uint32_t)(t + 1)) / (uint32_t)nt;
        int rc = pthread_create(&th[t], NULL, w7_sort_worker, &jobs[t]);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_create failed for w7_sort_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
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
            fprintf(stderr, "ERROR: pthread_join failed for w7_sort_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
            err = 1;
            continue;
        }
        if (jobs[t].oom) {
            fprintf(stderr, "ERROR: OOM in w7_sort_worker[%d]\n", t);
            err = 1;
        }
        uint32_t exp_passes = jobs[t].p_end - jobs[t].p_start;
        uint64_t exp_orbits = (uint64_t)exp_passes * (uint64_t)C->n_orbits;
        if (!jobs[t].completed || jobs[t].completed_passes != exp_passes || jobs[t].completed_orbits != exp_orbits) {
            fprintf(stderr, "ERROR: w7_sort_worker[%d] incomplete (completed=%d, passes=%u/%u, orbits=%" PRIu64 "/%" PRIu64 ")\n",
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
        fprintf(stderr, "ERROR: w7_sort_worker execution failed (created=%d/%d, passes=%u/%u, orbits=%" PRIu64 "/%" PRIu64 ")\n",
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
    uint32_t w6_bits = 9U;
    uint32_t w7_bits = 12U;
    int check_moments = 0;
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
        else if (strcmp(argv[i], "--check-moments") == 0) check_moments = 1;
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
        if (build_code_full_gauss(&D, n_threads, &C) != 0) { free_design(&D); return 1; }
        if (verify_automorphism_group(&D, &C) != 0) { free_code(&C); free_design(&D); return 1; }
        build_sec = now_sec() - tb;
    } else {
        if (load_raw_bin(raw_bin_path, &C) != 0) return 1;
    }

    /* Optional syndrome tamper injections (after matrix/automorphism build) */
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
        /* Place injected w7 on orb_order[0..6] so orbit 0 rep is guaranteed to cover it */
        uint32_t idxs[7];
        for (uint32_t j = 0; j < 7U; j++) idxs[j] = C.aut_verified ? C.orb_order[j] : j;
        uint64_t lo = 0, hi = 0;
        for (uint32_t j = 0; j < 6U; j++) { lo ^= C.syns[idxs[j]].lo; hi ^= C.syns[idxs[j]].hi; }
        C.syns[idxs[6]].lo = lo; C.syns[idxs[6]].hi = hi;
        C.col_labels[(size_t)idxs[6] * C.nw_lbl] ^= 1ULL;
    }

    moment_stats_t M;
    memset(&M, 0, sizeof(M));
    int moments_ok = 1;
    if (check_moments && design_path) {
        int mrc = verify_kept_moments(&C, n_threads, &M);
        if (mrc == -2) { free_code(&C); free_design(&D); return 1; }
        if (mrc != 0) moments_ok = 0;
    }

    dist_res_t R;
    memset(&R, 0, sizeof(R));
    if (run_w1_to_w4_sort(&C, n_passes, n_threads, &R) != 0) { free_code(&C); free_design(&D); return 1; }

    int ran_w5 = 0, ran_w6 = 0, ran_w7 = 0;
    if (max_weight >= 5 && R.w1_harm == 0 && R.w2_harm == 0 && R.w3_harm == 0 && R.w4_harm == 0) {
        if (run_w5_sort(&C, w5_bits, n_threads, &R) != 0) { free_code(&C); free_design(&D); return 1; }
        ran_w5 = 1;
    }
    if (max_weight == 6 && ran_w5 && R.w5_harm == 0) {
        if (run_w6_unreduced_sort(&C, w6_bits, n_threads, &R) != 0) { free_code(&C); free_design(&D); return 1; }
        ran_w6 = 1;
    } else if (max_weight >= 7 && ran_w5 && R.w5_harm == 0) {
        if (run_w67_sym_sort(&C, w7_bits, 1, n_threads, &R) != 0) { free_code(&C); free_design(&D); return 1; }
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
    fprintf(out, "  \"engine\": \"msd_phase7_verify_mitm\",\n");
    fprintf(out, "  \"algorithm\": \"full_gauss_jordan_plus_lsd_radix_sort_and_prefix_bsearch\",\n");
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
    if (check_moments && design_path) {
        fprintf(out, "  \"moments\": {\n");
        fprintf(out, "    \"passed\": %s,\n", moments_ok ? "true" : "false");
        fprintf(out, "    \"singles_checked\": %" PRIu64 ",\n    \"singles_bad\": %" PRIu64 ",\n", M.singles_checked, M.singles_bad);
        fprintf(out, "    \"pairs_checked\": %" PRIu64 ",\n    \"pairs_bad\": %" PRIu64 ",\n", M.pairs_checked, M.pairs_bad);
        fprintf(out, "    \"triples_checked\": %" PRIu64 ",\n    \"triples_bad\": %" PRIu64 ",\n", M.triples_checked, M.triples_bad);
        fprintf(out, "    \"triples_exhaustive\": %s,\n", M.triples_exhaustive ? "true" : "false");
        fprintf(out, "    \"elapsed_sec\": %.3f\n  },\n", M.elapsed_sec);
    }
    fprintf(out, "  \"timings_sec\": {\n");
    fprintf(out, "    \"build\": %.3f,\n    \"w1_to_w4\": %.3f,\n    \"w5\": %.3f,\n    \"w6\": %.3f,\n    \"w7\": %.3f,\n    \"total\": %.3f\n  }\n}\n",
            build_sec, R.w1_4_sec, R.w5_sec, R.w6_sec, R.w7_sec, total_sec);

    if (json_out) fclose(out);
    free_code(&C); free_design(&D);
    return moments_ok ? 0 : 1;
}
