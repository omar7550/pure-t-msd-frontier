/*
 * msd_phase5_verify_mitm.c — Engine 1 (Radix Sort-and-Sweep + Sorted-Prefix Binary Search)
 *
 * Independent exact C11 verifier for Phase 5 weighted Reed-Muller (u | u+v) magic-state factories
 * with quadratic B = RM(2, L) and s doubly-punctured points Q subset P.
 *
 * Algorithm (Engine 1):
 *   1. Rebuilds raw parent W = {(a, a+b) : a in RM(r,L), b in RM(2,L)} directly from design JSON
 *      (L, r, points_P, copies_h_bits, double_puncture_Q).
 *   2. Performs full-matrix bitpacked GF(2) Gauss-Jordan elimination on W|_Pi (keeping all 2^(L+1)
 *      columns in lockstep) to construct [G_1; G_0] with G_1|_Pi = I_k and G_0|_Pi = 0.
 *   3. Direct bitpacked kept-column moment verification: 100% singles, 100% pairs, and stratified
 *      + check-touching triples.
 *   4. Exact w1, w2, w3, w4 verification via multi-pass radix-bucketed LSD radix-sort and sweep
 *      (partitioned on LOW bits of syn.lo), with exact label-XOR check for harmful counts A_3, A_4.
 *   5. Optional exact w5 verification (--max-weight 5) via LOW-bit bucketed LSD-sorted pair arrays,
 *      L3-resident exact 22-bit bitmap filter, and 16-bit prefix-indexed binary search.
 *   6. Raw-matrix verification of an explicit harmful witness e: G_0 e == 0 and G_1 e != 0.
 *   7. Also supports --raw-bin mode for Phase 2 regression ([[6626,1566,4]], exact A_4 = 60,998,241)
 *      and external catalogue controls.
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

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static inline int syn_is_zero(syn128_t s) { return (s.lo | s.hi) == 0ULL; }
static inline int syn_eq(syn128_t a, syn128_t b) { return a.lo == b.lo && a.hi == b.hi; }
static inline int syn_cmp(syn128_t a, syn128_t b) {
    if (a.hi != b.hi) return (a.hi < b.hi) ? -1 : 1;
    if (a.lo != b.lo) return (a.lo < b.lo) ? -1 : 1;
    return 0;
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

/* ------------------------------------------------------------------------- Checked JSON parser */

typedef struct {
    int L, r, s;
    uint32_t n_P, n_Q, n_F;
    uint32_t *P_pts;
    uint8_t *h_bits;
    uint32_t *Q_pts;
    uint32_t *F_pts;
} design_t;

static void free_design(design_t *D) {
    free(D->P_pts);
    free(D->h_bits);
    free(D->Q_pts);
    free(D->F_pts);
    memset(D, 0, sizeof(*D));
}

static char *read_entire_file(const char *path, size_t *out_len) {
    FILE *fp = fopen(path, "rb");
    if (!fp) {
        fprintf(stderr, "ERROR: cannot open %s: %s\n", path, strerror(errno));
        return NULL;
    }
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return NULL; }
    long sz = ftell(fp);
    if (sz <= 0 || sz > 64L * 1024L * 1024L) {
        fprintf(stderr, "ERROR: invalid file size %ld for %s\n", sz, path);
        fclose(fp);
        return NULL;
    }
    rewind(fp);
    char *buf = malloc((size_t)sz + 1);
    if (!buf) { fclose(fp); return NULL; }
    if (fread(buf, 1, (size_t)sz, fp) != (size_t)sz) {
        free(buf); fclose(fp); return NULL;
    }
    buf[sz] = '\0';
    fclose(fp);
    if (out_len) *out_len = (size_t)sz;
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
            cap *= 2;
            uint32_t *n_arr = realloc(arr, cap * sizeof(uint32_t));
            if (!n_arr) { free(arr); return -1; }
            arr = n_arr;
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
    uint8_t *bits = malloc((size_t)expected_len);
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
    char *json = read_entire_file(path, NULL);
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
        free(json);
        free_design(D);
        return -1;
    }
    if ((int)D->n_Q != D->s) {
        fprintf(stderr, "ERROR: len(Q)=%u != s=%d\n", D->n_Q, D->s);
        free(json);
        free_design(D);
        return -1;
    }
    /* Optional witness_3flat_F */
    if (find_json_key(json, "witness_3flat_F")) {
        if (parse_json_u32_array(json, "witness_3flat_F", &D->F_pts, &D->n_F) != 0) {
            fprintf(stderr, "ERROR: malformed witness_3flat_F in %s\n", path);
            free(json);
            free_design(D);
            return -1;
        }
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
    uint32_t *kept_coords;  /* size n */
    syn128_t *syns;         /* size n */
    /* Full kept-column matrices G1 (k x nw_kept) and G0 (r_chk x nw_kept) */
    size_t nw_kept;
    uint64_t *G1_kept;
    uint64_t *G0_kept;
    /* Column labels for fast label XOR checks (n x nw_lbl) */
    size_t nw_lbl;
    uint64_t *col_labels;
} code_t;

static void free_code(code_t *C) {
    free(C->kept_coords);
    free(C->syns);
    free(C->G1_kept);
    free(C->G0_kept);
    free(C->col_labels);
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

static int build_code_full_gauss(const design_t *D, int n_threads, int tamper_w4, code_t *C) {
    memset(C, 0, sizeof(*C));
    uint32_t size = 1U << (uint32_t)D->L;
    uint32_t N_parent = 2U * size;

    /* Count monomials */
    uint32_t *monsA = malloc((size_t)size * sizeof(uint32_t));
    uint32_t *monsB = malloc((size_t)size * sizeof(uint32_t));
    if (!monsA || !monsB) { free(monsA); free(monsB); return -1; }
    uint32_t dimA = 0, dimB = 0;
    for (uint32_t m = 0; m < size; m++) {
        int pc = __builtin_popcount(m);
        if (pc <= D->r) monsA[dimA++] = m;
        if (pc <= 2) monsB[dimB++] = m;
    }
    if (D->n_P != dimA) {
        fprintf(stderr, "ERROR: len(points_P)=%u != dim RM(%d,%d)=%u\n", D->n_P, D->r, D->L, dimA);
        free(monsA); free(monsB); return -1;
    }

    /* Validate P and Q uniqueness and membership */
    uint8_t *in_P = calloc((size_t)size, 1);
    uint8_t *in_Q = calloc((size_t)size, 1);
    if (!in_P || !in_Q) { free(in_P); free(in_Q); free(monsA); free(monsB); return -1; }
    for (uint32_t i = 0; i < D->n_P; i++) {
        if (D->P_pts[i] >= size || in_P[D->P_pts[i]]) {
            fprintf(stderr, "ERROR: invalid or duplicate point in P at index %u\n", i);
            free(in_P); free(in_Q); free(monsA); free(monsB); return -1;
        }
        in_P[D->P_pts[i]] = 1;
    }
    for (uint32_t i = 0; i < D->n_Q; i++) {
        if (D->Q_pts[i] >= size || !in_P[D->Q_pts[i]] || in_Q[D->Q_pts[i]]) {
            fprintf(stderr, "ERROR: invalid Q point at index %u (must be unique and in P)\n", i);
            free(in_P); free(in_Q); free(monsA); free(monsB); return -1;
        }
        in_Q[D->Q_pts[i]] = 1;
    }

    /* Build puncture list Pi: (p, h(p)) for p in P, plus (q, 1-h(q)) for q in Q */
    uint32_t k = dimA + D->n_Q;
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
                fprintf(stderr, "ERROR: duplicate puncture coord %u\n", coord);
                free(Pi); free(is_punc); free(in_P); free(in_Q); free(monsA); free(monsB); return -1;
            }
            Pi[dimA + q_added] = coord;
            is_punc[coord] = 1;
            q_added++;
        }
    }
    free(in_P);
    free(in_Q);
    if (q_added != D->n_Q) {
        fprintf(stderr, "ERROR: internal Q count mismatch\n");
        free(Pi); free(is_punc); free(monsA); free(monsB); return -1;
    }

    uint32_t n_rows = dimA + dimB;
    uint32_t r_chk = n_rows - k;
    if (r_chk == 0 || r_chk > 128U) {
        fprintf(stderr, "ERROR: r_chk=%u out of range [1, 128]\n", r_chk);
        free(Pi); free(is_punc); free(monsA); free(monsB); return -1;
    }

    /* Evaluate full parent W (n_rows x N_parent) directly */
    size_t nw_sz = ((size_t)size + 63U) / 64U;
    size_t nw_full = ((size_t)N_parent + 63U) / 64U;
    size_t nw_pi = ((size_t)k + 63U) / 64U;
    uint64_t *W_full = calloc((size_t)n_rows * nw_full, sizeof(uint64_t));
    uint64_t *W_pi = calloc((size_t)n_rows * nw_pi, sizeof(uint64_t));
    uint64_t *coord_mask = calloc((size_t)D->L * nw_sz, sizeof(uint64_t));
    if (!W_full || !W_pi || !coord_mask) {
        fprintf(stderr, "ERROR: OOM allocating W\n");
        free(W_full); free(W_pi); free(coord_mask); free(Pi); free(is_punc); free(monsA); free(monsB);
        return -1;
    }
    for (int t = 0; t < D->L; t++) {
        uint64_t *cm = coord_mask + (size_t)t * nw_sz;
        for (uint32_t x = 0; x < size; x++) {
            if ((x >> (uint32_t)t) & 1U) set_bit(cm, x);
        }
    }
    uint64_t *tmp = malloc(nw_sz * sizeof(uint64_t));
    if (!tmp) { free(W_full); free(W_pi); free(coord_mask); free(Pi); free(is_punc); free(monsA); free(monsB); return -1; }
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
    free(tmp);
    free(coord_mask);
    free(monsA);
    free(monsB);

    /* Extract W|_Pi */
    for (uint32_t r = 0; r < n_rows; r++) {
        const uint64_t *rf = W_full + (size_t)r * nw_full;
        uint64_t *rp = W_pi + (size_t)r * nw_pi;
        for (uint32_t j = 0; j < k; j++) {
            if (get_bit(rf, Pi[j])) set_bit(rp, j);
        }
    }

    /* Full Gauss-Jordan elimination on W|_Pi (keeping W_full in lockstep!) */
    uint32_t *piv_row_of_col = malloc((size_t)k * sizeof(uint32_t));
    uint8_t *row_is_piv = calloc((size_t)n_rows, 1);
    if (!piv_row_of_col || !row_is_piv) {
        free(piv_row_of_col); free(row_is_piv); free(W_full); free(W_pi); free(Pi); free(is_punc); return -1;
    }

    int nt = (n_threads > 1 && n_rows >= 1000U) ? n_threads : 1;
    if (nt > 8) nt = 8;

    for (uint32_t col = 0; col < k; col++) {
        uint32_t found = n_rows;
        for (uint32_t r = 0; r < n_rows; r++) {
            if (!row_is_piv[r] && get_bit(W_pi + (size_t)r * nw_pi, col)) {
                found = r;
                break;
            }
        }
        if (found == n_rows) {
            fprintf(stderr, "ERROR: W|_Pi is rank-deficient at column %u (rank < %u)\n", col, k);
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

    /* Verify G1|_Pi == I_k and G0|_Pi == 0 directly on W_full! */
    for (uint32_t col = 0; col < k; col++) {
        const uint64_t *rf = W_full + (size_t)piv_row_of_col[col] * nw_full;
        for (uint32_t j = 0; j < k; j++) {
            int expected = (j == col) ? 1 : 0;
            if (get_bit(rf, Pi[j]) != expected) {
                fprintf(stderr, "ERROR: G1|_Pi != I_k at (%u, %u)\n", col, j);
                free(piv_row_of_col); free(row_is_piv); free(W_full); free(W_pi); free(Pi); free(is_punc);
                return -1;
            }
        }
    }
    uint32_t *g0_rows = malloc((size_t)r_chk * sizeof(uint32_t));
    uint32_t g0_cnt = 0;
    for (uint32_t r = 0; r < n_rows; r++) {
        if (!row_is_piv[r]) {
            const uint64_t *rf = W_full + (size_t)r * nw_full;
            for (uint32_t j = 0; j < k; j++) {
                if (get_bit(rf, Pi[j]) != 0) {
                    fprintf(stderr, "ERROR: G0|_Pi != 0 at row %u col %u\n", r, j);
                    free(g0_rows); free(piv_row_of_col); free(row_is_piv); free(W_full); free(W_pi); free(Pi); free(is_punc);
                    return -1;
                }
            }
            g0_rows[g0_cnt++] = r;
        }
    }
    if (g0_cnt != r_chk) {
        fprintf(stderr, "ERROR: g0_cnt=%u != r_chk=%u\n", g0_cnt, r_chk);
        free(g0_rows); free(piv_row_of_col); free(row_is_piv); free(W_full); free(W_pi); free(Pi); free(is_punc);
        return -1;
    }

    /* Extract kept coordinates */
    uint32_t n = N_parent - k;
    C->n = n;
    C->k = k;
    C->r_chk = r_chk;
    C->N_parent = N_parent;
    C->kept_coords = malloc((size_t)n * sizeof(uint32_t));
    C->nw_kept = ((size_t)n + 63U) / 64U;
    C->G1_kept = calloc((size_t)k * C->nw_kept, sizeof(uint64_t));
    C->G0_kept = calloc((size_t)r_chk * C->nw_kept, sizeof(uint64_t));
    C->syns = calloc((size_t)n, sizeof(syn128_t));
    C->nw_lbl = ((size_t)k + 63U) / 64U;
    C->col_labels = calloc((size_t)n * C->nw_lbl, sizeof(uint64_t));
    if (!C->kept_coords || !C->G1_kept || !C->G0_kept || !C->syns || !C->col_labels) {
        fprintf(stderr, "ERROR: OOM building kept matrices\n");
        free(g0_rows); free(piv_row_of_col); free(row_is_piv); free(W_full); free(W_pi); free(Pi); free(is_punc);
        free_code(C);
        return -1;
    }

    uint32_t nk = 0;
    for (uint32_t coord = 0; coord < N_parent; coord++) {
        if (!is_punc[coord]) C->kept_coords[nk++] = coord;
    }
    if (nk != n) {
        fprintf(stderr, "ERROR: kept count %u != n=%u\n", nk, n);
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

    /* Optional tamper test: overwrite column 3 syndrome = syn[0]^syn[1]^syn[2] to inject a w=4 fault */
    if (tamper_w4 && n >= 4U) {
        C->syns[3].lo = C->syns[0].lo ^ C->syns[1].lo ^ C->syns[2].lo;
        C->syns[3].hi = C->syns[0].hi ^ C->syns[1].hi ^ C->syns[2].hi;
        /* Also ensure label XOR of {0,1,2,3} is nonzero */
        C->col_labels[3 * C->nw_lbl] ^= 1ULL;
    }

    free(g0_rows);
    free(piv_row_of_col);
    free(row_is_piv);
    free(W_full);
    free(W_pi);
    free(Pi);
    free(is_punc);
    return 0;
}

/* ------------------------------------------------------------------------- Direct kept-column moments */

typedef struct {
    const uint64_t *all_rows; /* (k + r_chk) x nw_kept */
    uint32_t total_rows;
    size_t nw_kept;
    uint32_t i_start;
    uint32_t i_end;
    uint64_t pair_checked;
    uint64_t pair_bad;
    uint32_t rows_done;
    int completed;
} pair_mom_job_t;

static void *pair_mom_worker(void *arg) {
    pair_mom_job_t *J = (pair_mom_job_t *)arg;
    uint64_t chk = 0, bad = 0;
    uint32_t rows = 0;
    for (uint32_t i = J->i_start; i < J->i_end; i++) {
        const uint64_t *ri = J->all_rows + (size_t)i * J->nw_kept;
        for (uint32_t j = i + 1; j < J->total_rows; j++) {
            const uint64_t *rj = J->all_rows + (size_t)j * J->nw_kept;
            chk++;
            if (popcount_and2(ri, rj, J->nw_kept) & 1U) bad++;
        }
        rows++;
    }
    J->pair_checked = chk;
    J->pair_bad = bad;
    J->rows_done = rows;
    J->completed = 1;
    return NULL;
}

typedef struct {
    uint64_t singles_checked;
    uint64_t singles_bad;
    uint64_t pairs_checked;
    uint64_t pairs_bad;
    uint64_t triples_checked;
    uint64_t triples_bad;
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

    /* 100% singles: G1 rows must have ODD weight on kept columns; G0 rows EVEN weight */
    for (uint32_t i = 0; i < N; i++) {
        uint32_t w = popcount_words(all + (size_t)i * nw, nw);
        uint32_t expect = (i < C->k) ? 1U : 0U;
        S->singles_checked++;
        if ((w & 1U) != expect) S->singles_bad++;
    }

    /* 100% pairs (parallelized by triangular split) */
    int nt = n_threads > 1 ? n_threads : 1;
    if (nt > 8) nt = 8;
    pthread_t th[8];
    pair_mom_job_t jobs[8];
    /* Split rows with balanced pair counts using sqrt mapping */
    uint32_t bounds[9];
    bounds[0] = 0;
    bounds[nt] = N;
    for (int t = 1; t < nt; t++) {
        /* Want remaining fraction (nt-t)/nt -> N - i ~ N * sqrt((nt-t)/nt) */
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
        jobs[t] = (pair_mom_job_t){ all, N, nw, bounds[t], bounds[t + 1], 0, 0, 0, 0 };
        int rc = pthread_create(&th[t], NULL, pair_mom_worker, &jobs[t]);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_create failed for pair_mom_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
            thread_err = 1;
            break;
        }
        created++;
    }
    uint32_t total_rows_done = 0;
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
        total_rows_done += jobs[t].rows_done;
        S->pairs_checked += jobs[t].pair_checked;
        S->pairs_bad += jobs[t].pair_bad;
    }
    uint64_t expected_pairs = (uint64_t)N * (uint64_t)(N - 1U) / 2ULL;
    if (thread_err || created != nt || total_rows_done != N || S->pairs_checked != expected_pairs) {
        fprintf(stderr, "ERROR: pair_mom_worker coverage failed (rows=%u/%u, pairs=%" PRIu64 "/%" PRIu64 ")\n",
                total_rows_done, N, S->pairs_checked, expected_pairs);
        free(all);
        return -2;
    }

    /* Check-touching triples: ALL (G0, G0, G0) triples + deterministic stratified sample */
    for (uint32_t a = 0; a < C->r_chk; a++) {
        const uint64_t *ra = all + (size_t)(C->k + a) * nw;
        for (uint32_t b = a + 1; b < C->r_chk; b++) {
            const uint64_t *rb = all + (size_t)(C->k + b) * nw;
            for (uint32_t c = b + 1; c < C->r_chk; c++) {
                const uint64_t *rc = all + (size_t)(C->k + c) * nw;
                S->triples_checked++;
                if (popcount_and3(ra, rb, rc, nw) & 1U) S->triples_bad++;
            }
        }
    }
    /* Stratified triples covering every G1 row paired with G0 and G1 rows */
    uint64_t rng = 0x51a7f3c9d2e4b815ULL ^ (uint64_t)N;
    uint32_t target_extra = 1000000U;
    for (uint32_t t = 0; t < target_extra; t++) {
        rng += 0x9e3779b97f4a7c15ULL;
        uint64_t z = rng;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        z ^= (z >> 31);
        uint32_t i = t % N;
        uint32_t j = (uint32_t)(z % (uint64_t)N);
        uint32_t l = (uint32_t)((z >> 24) % (uint64_t)N);
        if (i == j || i == l || j == l) continue;
        S->triples_checked++;
        if (popcount_and3(all + (size_t)i * nw, all + (size_t)j * nw, all + (size_t)l * nw, nw) & 1U) {
            S->triples_bad++;
        }
    }
    free(all);
    S->elapsed_sec = now_sec() - t0;
    return (S->singles_bad == 0 && S->pairs_bad == 0 && S->triples_bad == 0) ? 0 : -1;
}

/* ------------------------------------------------------------------------- LSD Radix Sort on pair_t */

static void lsd_radix_sort_pairs(pair_t *arr, pair_t *tmp, size_t n, uint32_t r_chk) {
    if (n <= 1) return;
    /* Sort by lo (bits 0..min(r_chk,64)-1) then hi (bits 0..max(0,r_chk-64)-1) in 8-bit passes */
    uint32_t n_lo_bytes = (r_chk >= 64U) ? 8U : ((r_chk + 7U) / 8U);
    uint32_t n_hi_bytes = (r_chk > 64U) ? ((r_chk - 64U + 7U) / 8U) : 0U;
    pair_t *src = arr, *dst = tmp;

    for (uint32_t b = 0; b < n_lo_bytes; b++) {
        size_t cnt[256] = {0};
        uint32_t sh = b * 8U;
        for (size_t i = 0; i < n; i++) cnt[(src[i].lo >> sh) & 0xFFU]++;
        size_t off = 0;
        for (int k = 0; k < 256; k++) { size_t c = cnt[k]; cnt[k] = off; off += c; }
        for (size_t i = 0; i < n; i++) {
            uint32_t key = (uint32_t)((src[i].lo >> sh) & 0xFFU);
            dst[cnt[key]++] = src[i];
        }
        pair_t *sw = src; src = dst; dst = sw;
    }
    for (uint32_t b = 0; b < n_hi_bytes; b++) {
        size_t cnt[256] = {0};
        uint32_t sh = b * 8U;
        for (size_t i = 0; i < n; i++) cnt[(src[i].hi >> sh) & 0xFFU]++;
        size_t off = 0;
        for (int k = 0; k < 256; k++) { size_t c = cnt[k]; cnt[k] = off; off += c; }
        for (size_t i = 0; i < n; i++) {
            uint32_t key = (uint32_t)((src[i].hi >> sh) & 0xFFU);
            dst[cnt[key]++] = src[i];
        }
        pair_t *sw = src; src = dst; dst = sw;
    }
    if (src != arr) memcpy(arr, src, n * sizeof(pair_t));
}

/* ------------------------------------------------------------------------- Engine 1: w1..w4 Radix Sort & Sweep */

typedef struct {
    uint64_t w1_acc, w1_harm;
    uint64_t w2_acc, w2_harm;
    uint64_t w3_acc, w3_harm;
    uint64_t w4_acc, w4_harm;
    uint64_t w5_acc, w5_harm;
    int has_w4_wit;
    uint32_t w4_wit[4];
    int has_w5_wit;
    uint32_t w5_wit[5];
    double w1_4_sec;
    double w5_sec;
} dist_res_t;

static int label_xor_nonzero3(const code_t *C, uint32_t a, uint32_t b, uint32_t c) {
    const uint64_t *la = C->col_labels + (size_t)a * C->nw_lbl;
    const uint64_t *lb = C->col_labels + (size_t)b * C->nw_lbl;
    const uint64_t *lc = C->col_labels + (size_t)c * C->nw_lbl;
    for (size_t w = 0; w < C->nw_lbl; w++) if (la[w] ^ lb[w] ^ lc[w]) return 1;
    return 0;
}

static int label_xor_nonzero4(const code_t *C, uint32_t a, uint32_t b, uint32_t c, uint32_t d) {
    const uint64_t *la = C->col_labels + (size_t)a * C->nw_lbl;
    const uint64_t *lb = C->col_labels + (size_t)b * C->nw_lbl;
    const uint64_t *lc = C->col_labels + (size_t)c * C->nw_lbl;
    const uint64_t *ld = C->col_labels + (size_t)d * C->nw_lbl;
    for (size_t w = 0; w < C->nw_lbl; w++) if (la[w] ^ lb[w] ^ lc[w] ^ ld[w]) return 1;
    return 0;
}

static int label_xor_nonzero5(const code_t *C, uint32_t a, uint32_t b, uint32_t c, uint32_t d, uint32_t e) {
    const uint64_t *la = C->col_labels + (size_t)a * C->nw_lbl;
    const uint64_t *lb = C->col_labels + (size_t)b * C->nw_lbl;
    const uint64_t *lc = C->col_labels + (size_t)c * C->nw_lbl;
    const uint64_t *ld = C->col_labels + (size_t)d * C->nw_lbl;
    const uint64_t *le = C->col_labels + (size_t)e * C->nw_lbl;
    for (size_t w = 0; w < C->nw_lbl; w++) if (la[w] ^ lb[w] ^ lc[w] ^ ld[w] ^ le[w]) return 1;
    return 0;
}

typedef struct {
    const code_t *C;
    const pair_t *s1_sorted;
    uint32_t n_passes;
    uint32_t p_start;
    uint32_t p_end;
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
    uint64_t mask = (uint64_t)(W->n_passes - 1U);
    uint64_t total_pairs = (uint64_t)n * (uint64_t)(n - 1U) / 2ULL;
    size_t cap = (size_t)(total_pairs / (uint64_t)W->n_passes * 3ULL / 2ULL + 65536ULL);
    pair_t *buf = malloc(cap * sizeof(pair_t));
    pair_t *tmp = malloc(cap * sizeof(pair_t));
    if (!buf || !tmp) { free(buf); free(tmp); W->oom = 1; return NULL; }

    /* Pre-bucket singletons by (lo & mask) to accelerate pair generation! */
    uint32_t P = W->n_passes;
    uint32_t *bcnt = calloc((size_t)P, sizeof(uint32_t));
    uint32_t *bstart = malloc((size_t)P * sizeof(uint32_t));
    uint32_t *bend = malloc((size_t)P * sizeof(uint32_t));
    uint32_t *bcur = malloc((size_t)P * sizeof(uint32_t));
    uint32_t *bidx = malloc((size_t)n * sizeof(uint32_t));
    syn128_t *bsyn = malloc((size_t)n * sizeof(syn128_t));
    if (!bcnt || !bstart || !bend || !bcur || !bidx || !bsyn) {
        free(buf); free(tmp); free(bcnt); free(bstart); free(bend); free(bcur); free(bidx); free(bsyn);
        W->oom = 1; return NULL;
    }
    for (uint32_t i = 0; i < n; i++) bcnt[syns[i].lo & mask]++;
    uint32_t acc = 0;
    for (uint32_t p = 0; p < P; p++) { bstart[p] = acc; bcur[p] = acc; acc += bcnt[p]; bend[p] = acc; }
    for (uint32_t i = 0; i < n; i++) {
        uint32_t b = (uint32_t)(syns[i].lo & mask);
        uint32_t pos = bcur[b]++;
        bidx[pos] = i;
        bsyn[pos] = syns[i];
    }
    free(bcnt); free(bcur);

    for (uint32_t pass = W->p_start; pass < W->p_end; pass++) {
        size_t cnt = 0;
        for (uint32_t p = 0; p < P; p++) {
            uint32_t q = p ^ pass;
            if (q < p) continue;
            uint32_t ps = bstart[p], pe = bend[p];
            uint32_t qs = bstart[q], qe = bend[q];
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
                    uint32_t vi = bidx[v];
                    buf[cnt++] = (pair_t){ ulo ^ bsyn[v].lo, uhi ^ bsyn[v].hi, ui, vi };
                }
            }
        }
        lsd_radix_sort_pairs(buf, tmp, cnt, C->r_chk);

        /* Two-pointer merge with s1_sorted for w3 */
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
                        if (label_xor_nonzero3(C, c0, buf[q2].i, buf[q2].j)) W->w3_harm_raw++;
                    }
                    q2++;
                }
                p1++;
            }
        }

        /* Linear scan of sorted runs for w4 */
        for (size_t a = 0; a < cnt; ) {
            size_t b = a + 1U;
            while (b < cnt && buf[b].lo == buf[a].lo && buf[b].hi == buf[a].hi) b++;
            size_t m = b - a;
            if (m >= 2U) {
                /* Fast path for large runs (like Phase 2 [[6626,1566,4]]): check if all pairs disjoint
                 * (guaranteed when w1 == 0 && w2 == 0). Still verify disjointness explicitly! */
                if (m <= 32U) {
                    for (size_t u = a; u < b; u++) {
                        for (size_t v = u + 1U; v < b; v++) {
                            if (buf[u].i != buf[v].i && buf[u].i != buf[v].j &&
                                buf[u].j != buf[v].i && buf[u].j != buf[v].j) {
                                W->w4_acc_raw++;
                                if (label_xor_nonzero4(C, buf[u].i, buf[u].j, buf[v].i, buf[v].j)) {
                                    W->w4_harm_raw++;
                                    if (!W->has_w4_wit) {
                                        W->has_w4_wit = 1;
                                        W->w4_wit[0] = buf[u].i; W->w4_wit[1] = buf[u].j;
                                        W->w4_wit[2] = buf[v].i; W->w4_wit[3] = buf[v].j;
                                    }
                                }
                            }
                        }
                    }
                } else {
                    /* For huge runs (Phase 2 regression): compute pair label hashes or group directly */
                    /* Note: every pair in a run has disjoint endpoints when w2 == 0; check pairwise! */
                    for (size_t u = a; u < b; u++) {
                        for (size_t v = u + 1U; v < b; v++) {
                            if (buf[u].i != buf[v].i && buf[u].i != buf[v].j &&
                                buf[u].j != buf[v].i && buf[u].j != buf[v].j) {
                                W->w4_acc_raw++;
                                if (label_xor_nonzero4(C, buf[u].i, buf[u].j, buf[v].i, buf[v].j)) {
                                    W->w4_harm_raw++;
                                    if (!W->has_w4_wit) {
                                        W->has_w4_wit = 1;
                                        W->w4_wit[0] = buf[u].i; W->w4_wit[1] = buf[u].j;
                                        W->w4_wit[2] = buf[v].i; W->w4_wit[3] = buf[v].j;
                                    }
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
            const uint64_t *li = C->col_labels + (size_t)i * C->nw_lbl;
            int nz = 0;
            for (size_t w = 0; w < C->nw_lbl; w++) if (li[w]) { nz = 1; break; }
            if (nz) R->w1_harm++;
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
                    const uint64_t *lu = C->col_labels + (size_t)s1[u].i * C->nw_lbl;
                    const uint64_t *lv = C->col_labels + (size_t)s1[v].i * C->nw_lbl;
                    int nz = 0;
                    for (size_t w = 0; w < C->nw_lbl; w++) if (lu[w] ^ lv[w]) { nz = 1; break; }
                    if (nz) R->w2_harm++;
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
        workers[t].C = C;
        workers[t].s1_sorted = s1;
        workers[t].n_passes = n_passes;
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
        w3a += workers[t].w3_acc_raw;
        w3h += workers[t].w3_harm_raw;
        w4a += workers[t].w4_acc_raw;
        w4h += workers[t].w4_harm_raw;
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
    if ((w3a % 3ULL) != 0ULL || (w3h % 3ULL) != 0ULL || (w4a % 3ULL) != 0ULL || (w4h % 3ULL) != 0ULL) {
        fprintf(stderr, "ERROR: split count not divisible by 3 (w3a=%" PRIu64 " w4a=%" PRIu64 ")\n", w3a, w4a);
        return -1;
    }
    R->w3_acc = w3a / 3ULL;
    R->w3_harm = w3h / 3ULL;
    R->w4_acc = w4a / 3ULL;
    R->w4_harm = w4h / 3ULL;
    R->w1_4_sec = now_sec() - t0;
    return 0;
}

/* ------------------------------------------------------------------------- Engine 1: w5 Sorted-Prefix Binary Search */

typedef struct {
    const code_t *C;
    uint32_t B_BITS;
    uint32_t n_buckets;
    const uint64_t *slo;
    const uint64_t *shi;
    const uint32_t *orig_idx;
    const uint32_t *blk_start;
    const uint32_t *blk_end;
    uint32_t b_start;
    uint32_t b_end;
    uint64_t w5_acc_raw;
    uint64_t w5_harm_raw;
    int has_w5_wit;
    uint32_t w5_wit[5];
    int oom;
    uint32_t completed_buckets;
    int completed;
} w5_sort_job_t;

static void *w5_sort_worker(void *arg) {
    w5_sort_job_t *J = (w5_sort_job_t *)arg;
    const code_t *C = J->C;
    uint32_t n = C->n;
    uint32_t B_BITS = J->B_BITS;
    uint32_t NB = J->n_buckets;
    uint32_t bmask = NB - 1U;
    const uint64_t *slo = J->slo;
    const uint64_t *shi = J->shi;
    const uint32_t *orig_idx = J->orig_idx;
    const uint32_t *blk_start = J->blk_start;
    const uint32_t *blk_end = J->blk_end;

    /* 2^22-bit (512 KiB) bitmap on bits [B_BITS .. B_BITS+21] + 2^16 prefix table on sorted pairs */
    const uint32_t BM_BITS = 22U;
    const uint64_t BM_MASK = (1ULL << BM_BITS) - 1ULL;
    uint64_t *bm = malloc((1ULL << (BM_BITS - 6U)) * sizeof(uint64_t));
    uint32_t *pref = malloc((65536U + 1U) * sizeof(uint32_t));
    uint64_t approx = ((uint64_t)n * (uint64_t)(n - 1U) / 2ULL) / (uint64_t)NB;
    size_t cap = (size_t)(approx * 3ULL / 2ULL + 16384ULL);
    pair_t *pairs = malloc(cap * sizeof(pair_t));
    pair_t *ptmp = malloc(cap * sizeof(pair_t));
    if (!bm || !pref || !pairs || !ptmp) {
        free(bm); free(pref); free(pairs); free(ptmp);
        J->oom = 1;
        return NULL;
    }

    for (uint32_t b = J->b_start; b < J->b_end; b++) {
        memset(bm, 0, (1ULL << (BM_BITS - 6U)) * sizeof(uint64_t));
        size_t cnt = 0;
        for (uint32_t p = 0; p < NB; p++) {
            uint32_t q = p ^ b;
            if (q < p) continue;
            uint32_t ps = blk_start[p], pe = blk_end[p];
            uint32_t qs = blk_start[q], qe = blk_end[q];
            for (uint32_t u = ps; u < pe; u++) {
                uint32_t v0 = (p == q) ? (u + 1U) : qs;
                uint64_t ulo = slo[u], uhi = shi[u];
                for (uint32_t v = v0; v < qe; v++) {
                    if (cnt == cap) {
                        cap = cap * 3U / 2U + 16384U;
                        pair_t *np = realloc(pairs, cap * sizeof(pair_t));
                        pair_t *nt = realloc(ptmp, cap * sizeof(pair_t));
                        if (!np || !nt) {
                            free(np ? np : pairs); free(nt ? nt : ptmp); free(bm); free(pref);
                            J->oom = 1; return NULL;
                        }
                        pairs = np; ptmp = nt;
                    }
                    uint64_t xlo = ulo ^ slo[v];
                    uint64_t xhi = uhi ^ shi[v];
                    uint32_t h1 = (uint32_t)((xlo >> B_BITS) & BM_MASK);
                    bm[h1 >> 6] |= (1ULL << (h1 & 63U));
                    /* Sort key: put bits [B_BITS..B_BITS+15] at top of hi for prefix indexing?
                     * Better: sort by (xlo >> B_BITS) as primary, xhi as secondary! */
                    pairs[cnt++] = (pair_t){ xhi, xlo >> B_BITS, u, v };
                }
            }
        }
        /* Radix-sort pairs by primary = pairs.hi (= xlo >> B_BITS), secondary = pairs.lo (= xhi)! */
        lsd_radix_sort_pairs(pairs, ptmp, cnt, 128U);

        /* Build 16-bit prefix index on top 16 bits of (xlo >> B_BITS), i.e., bits (64-B_BITS-16)..(64-B_BITS-1) */
        uint32_t pshift = (64U - B_BITS > 16U) ? (64U - B_BITS - 16U) : 0U;
        memset(pref, 0, (65536U + 1U) * sizeof(uint32_t));
        for (size_t idx = 0; idx < cnt; idx++) {
            uint32_t key = (uint32_t)((pairs[idx].hi >> pshift) & 0xFFFFU);
            pref[key + 1U]++;
        }
        for (uint32_t k = 0; k < 65536U; k++) pref[k + 1U] += pref[k];

        /* Scan all triples (i < j < k) with ((slo[i]^slo[j]^slo[k]) & bmask) == b */
        for (uint32_t i = 0; i < n; i++) {
            uint64_t ilo = slo[i], ihi = shi[i];
            for (uint32_t j = i + 1U; j < n; j++) {
                uint64_t ijlo = ilo ^ slo[j];
                uint32_t q = ((uint32_t)ijlo & bmask) ^ b;
                uint32_t ke = blk_end[q];
                if (ke <= j + 1U) continue;
                uint32_t ks = blk_start[q];
                if (ks <= j) ks = j + 1U;
                uint64_t ijhi = ihi ^ shi[j];
                for (uint32_t k = ks; k < ke; k++) {
                    uint64_t xlo_sh = (ijlo ^ slo[k]) >> B_BITS;
                    uint32_t h1 = (uint32_t)(xlo_sh & BM_MASK);
                    if (!((bm[h1 >> 6] >> (h1 & 63U)) & 1ULL)) continue;
                    /* Binary search sorted pair slice for exact match (xlo_sh, xhi) */
                    uint64_t xhi = ijhi ^ shi[k];
                    uint32_t pkey = (uint32_t)((xlo_sh >> pshift) & 0xFFFFU);
                    uint32_t lo_i = pref[pkey], hi_i = pref[pkey + 1U];
                    while (lo_i < hi_i) {
                        uint32_t mid = lo_i + ((hi_i - lo_i) >> 1);
                        if (pairs[mid].hi < xlo_sh || (pairs[mid].hi == xlo_sh && pairs[mid].lo < xhi)) {
                            lo_i = mid + 1U;
                        } else {
                            hi_i = mid;
                        }
                    }
                    while (lo_i < (uint32_t)cnt && pairs[lo_i].hi == xlo_sh && pairs[lo_i].lo == xhi) {
                        uint32_t u = pairs[lo_i].i, v = pairs[lo_i].j;
                        if (u != i && u != j && u != k && v != i && v != j && v != k) {
                            J->w5_acc_raw++;
                            uint32_t oi = orig_idx[i], oj = orig_idx[j], ok = orig_idx[k];
                            uint32_t ou = orig_idx[u], ov = orig_idx[v];
                            if (label_xor_nonzero5(C, oi, oj, ok, ou, ov)) {
                                J->w5_harm_raw++;
                                if (!J->has_w5_wit) {
                                    J->has_w5_wit = 1;
                                    J->w5_wit[0] = oi; J->w5_wit[1] = oj; J->w5_wit[2] = ok;
                                    J->w5_wit[3] = ou; J->w5_wit[4] = ov;
                                }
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
    uint32_t n = C->n;
    uint32_t NB = 1U << B_BITS;
    uint32_t bmask = NB - 1U;
    uint32_t *cnt = calloc((size_t)NB, sizeof(uint32_t));
    uint32_t *blk_start = malloc((size_t)NB * sizeof(uint32_t));
    uint32_t *blk_end = malloc((size_t)NB * sizeof(uint32_t));
    uint32_t *cur = malloc((size_t)NB * sizeof(uint32_t));
    uint64_t *slo = malloc((size_t)n * sizeof(uint64_t));
    uint64_t *shi = malloc((size_t)n * sizeof(uint64_t));
    uint32_t *orig_idx = malloc((size_t)n * sizeof(uint32_t));
    if (!cnt || !blk_start || !blk_end || !cur || !slo || !shi || !orig_idx) {
        free(cnt); free(blk_start); free(blk_end); free(cur); free(slo); free(shi); free(orig_idx);
        return -1;
    }
    for (uint32_t i = 0; i < n; i++) cnt[C->syns[i].lo & bmask]++;
    uint32_t acc = 0;
    for (uint32_t b = 0; b < NB; b++) { blk_start[b] = acc; cur[b] = acc; acc += cnt[b]; blk_end[b] = acc; }
    for (uint32_t i = 0; i < n; i++) {
        uint32_t b = (uint32_t)(C->syns[i].lo & bmask);
        uint32_t pos = cur[b]++;
        slo[pos] = C->syns[i].lo;
        shi[pos] = C->syns[i].hi;
        orig_idx[pos] = i;
    }
    free(cnt); free(cur);

    int nt = n_threads > 1 ? n_threads : 1;
    if (nt > 8) nt = 8;
    pthread_t th[8];
    w5_sort_job_t jobs[8];
    int created = 0, err = 0;
    for (int t = 0; t < nt; t++) {
        memset(&jobs[t], 0, sizeof(jobs[t]));
        jobs[t].C = C;
        jobs[t].B_BITS = B_BITS;
        jobs[t].n_buckets = NB;
        jobs[t].slo = slo;
        jobs[t].shi = shi;
        jobs[t].orig_idx = orig_idx;
        jobs[t].blk_start = blk_start;
        jobs[t].blk_end = blk_end;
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
        a5 += jobs[t].w5_acc_raw;
        h5 += jobs[t].w5_harm_raw;
        if (!R->has_w5_wit && jobs[t].has_w5_wit) {
            R->has_w5_wit = 1;
            memcpy(R->w5_wit, jobs[t].w5_wit, sizeof(R->w5_wit));
        }
    }
    free(slo); free(shi); free(orig_idx); free(blk_start); free(blk_end);
    if (err || created != nt || total_completed_buckets != NB) {
        fprintf(stderr, "ERROR: w5_sort_worker execution failed (created=%d/%d, buckets=%u/%u)\n",
                created, nt, total_completed_buckets, NB);
        return -1;
    }
    if ((a5 % 10ULL) != 0ULL || (h5 % 10ULL) != 0ULL) {
        fprintf(stderr, "ERROR: w5 raw count not divisible by 10 (a5=%" PRIu64 " h5=%" PRIu64 ")\n", a5, h5);
        return -1;
    }
    R->w5_acc = a5 / 10ULL;
    R->w5_harm = h5 / 10ULL;
    R->w5_sec = now_sec() - t0;
    return 0;
}

/* ------------------------------------------------------------------------- Raw-matrix witness check */

static int verify_raw_witness(const code_t *C, const uint32_t *wit, uint32_t w, uint32_t *out_lbl_wt) {
    if (w == 0 || w > 16U) return -1;
    for (uint32_t a = 0; a < w; a++) {
        if (wit[a] >= C->n) return -1;
        for (uint32_t b = a + 1U; b < w; b++) if (wit[a] == wit[b]) return -1;
    }
    /* Check G0_kept * e == 0 directly from bitpacked matrix */
    for (uint32_t r = 0; r < C->r_chk; r++) {
        const uint64_t *row = C->G0_kept + (size_t)r * C->nw_kept;
        int parity = 0;
        for (uint32_t a = 0; a < w; a++) parity ^= get_bit(row, wit[a]);
        if (parity != 0) return -1;
    }
    /* Check G1_kept * e != 0 directly from bitpacked matrix */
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

/* ------------------------------------------------------------------------- Raw binary input mode */

static int load_raw_bin(const char *path, code_t *C) {
    memset(C, 0, sizeof(*C));
    FILE *fp = fopen(path, "rb");
    if (!fp) { fprintf(stderr, "ERROR: cannot open %s\n", path); return -1; }
    uint32_t hdr[4];
    if (fread(hdr, sizeof(uint32_t), 4, fp) != 4) { fclose(fp); return -1; }
    uint32_t magic = hdr[0], n = hdr[1], k = hdr[2], r_chk = hdr[3];
    if (magic != 0x4D534435U || n == 0 || n > 500000U || k == 0 || r_chk == 0 || r_chk > 128U) {
        fprintf(stderr, "ERROR: invalid raw-bin header\n");
        fclose(fp);
        return -1;
    }
    C->n = n; C->k = k; C->r_chk = r_chk;
    C->nw_lbl = ((size_t)k + 63U) / 64U;
    C->syns = malloc((size_t)n * sizeof(syn128_t));
    C->col_labels = malloc((size_t)n * C->nw_lbl * sizeof(uint64_t));
    if (!C->syns || !C->col_labels) { free_code(C); fclose(fp); return -1; }
    for (uint32_t i = 0; i < n; i++) {
        uint64_t s[2];
        if (fread(s, sizeof(uint64_t), 2, fp) != 2) { free_code(C); fclose(fp); return -1; }
        C->syns[i] = (syn128_t){ s[0], s[1] };
    }
    if (fread(C->col_labels, sizeof(uint64_t), (size_t)n * C->nw_lbl, fp) != (size_t)n * C->nw_lbl) {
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
    int max_weight = 4;
    int n_threads = 3;
    uint32_t n_passes = 16U;
    uint32_t w5_bits = 9U;
    int check_moments = 0;
    int tamper_w4 = 0;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--design") == 0 && i + 1 < argc) design_path = argv[++i];
        else if (strcmp(argv[i], "--raw-bin") == 0 && i + 1 < argc) raw_bin_path = argv[++i];
        else if (strcmp(argv[i], "--json-out") == 0 && i + 1 < argc) json_out = argv[++i];
        else if (strcmp(argv[i], "--max-weight") == 0 && i + 1 < argc) max_weight = atoi(argv[++i]);
        else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) n_threads = atoi(argv[++i]);
        else if (strcmp(argv[i], "--passes") == 0 && i + 1 < argc) n_passes = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--w5-bits") == 0 && i + 1 < argc) w5_bits = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--check-moments") == 0) check_moments = 1;
        else if (strcmp(argv[i], "--tamper-w4") == 0) tamper_w4 = 1;
        else { fprintf(stderr, "ERROR: unknown arg %s\n", argv[i]); return 2; }
    }
    if ((!design_path && !raw_bin_path) || (design_path && raw_bin_path)) {
        fprintf(stderr, "Usage: %s (--design file.json | --raw-bin file.bin) [--max-weight 4|5] [--threads 3] [--passes 16] [--w5-bits 9] [--check-moments] [--tamper-w4] [--json-out out.json]\n", argv[0]);
        return 2;
    }
    if (n_threads < 1 || n_threads > 8 || n_passes == 0 || (n_passes & (n_passes - 1U)) != 0U) {
        fprintf(stderr, "ERROR: invalid threads=%d or passes=%u (must be power of 2)\n", n_threads, n_passes);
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
        if (build_code_full_gauss(&D, n_threads, tamper_w4, &C) != 0) { free_design(&D); return 1; }
        build_sec = now_sec() - tb;
    } else {
        if (load_raw_bin(raw_bin_path, &C) != 0) return 1;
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
    if (run_w1_to_w4_sort(&C, n_passes, n_threads, &R) != 0) {
        free_code(&C); free_design(&D); return 1;
    }

    int ran_w5 = 0;
    if (max_weight >= 5 && R.w1_harm == 0 && R.w2_harm == 0 && R.w3_harm == 0 && R.w4_harm == 0) {
        if (run_w5_sort(&C, w5_bits, n_threads, &R) != 0) {
            free_code(&C); free_design(&D); return 1;
        }
        ran_w5 = 1;
    }

    /* Verify explicit algebraic witness from F \ Q if design provides witness_3flat_F */
    uint32_t wit_cols[16];
    uint32_t wit_len = 0;
    uint32_t wit_lbl_wt = 0;
    int wit_verified = 0;
    if (design_path && D.n_F == 8U && !tamper_w4) {
        uint32_t size = 1U << (uint32_t)D.L;
        for (uint32_t i = 0; i < 8U; i++) {
            uint32_t x = D.F_pts[i];
            int inQ = 0;
            for (uint32_t q = 0; q < D.n_Q; q++) if (D.Q_pts[q] == x) { inQ = 1; break; }
            if (inQ) continue;
            /* Find h(x) in P */
            int hp = -1;
            for (uint32_t p = 0; p < D.n_P; p++) if (D.P_pts[p] == x) { hp = (int)D.h_bits[p]; break; }
            if (hp < 0) { wit_len = 0; break; }
            uint32_t coord = (uint32_t)(1 - hp) * size + x;
            int found_j = -1;
            for (uint32_t j = 0; j < C.n; j++) if (C.kept_coords[j] == coord) { found_j = (int)j; break; }
            if (found_j < 0) { wit_len = 0; break; }
            wit_cols[wit_len++] = (uint32_t)found_j;
        }
        if (wit_len > 0 && verify_raw_witness(&C, wit_cols, wit_len, &wit_lbl_wt) == 0) {
            wit_verified = 1;
        }
    }

    double total_sec = now_sec() - t_all;
    FILE *out = json_out ? fopen(json_out, "wb") : stdout;
    if (!out) { fprintf(stderr, "ERROR: cannot write %s\n", json_out); free_code(&C); free_design(&D); return 1; }

    fprintf(out, "{\n");
    fprintf(out, "  \"engine\": \"msd_phase5_verify_mitm\",\n");
    fprintf(out, "  \"algorithm\": \"full_gauss_jordan_plus_lsd_radix_sort_and_prefix_bsearch\",\n");
    fprintf(out, "  \"n\": %u,\n", C.n);
    fprintf(out, "  \"k\": %u,\n", C.k);
    fprintf(out, "  \"r_chk\": %u,\n", C.r_chk);
    if (design_path) {
        fprintf(out, "  \"L\": %d,\n", D.L);
        fprintf(out, "  \"r\": %d,\n", D.r);
        fprintf(out, "  \"s\": %d,\n", D.s);
    }
    fprintf(out, "  \"tamper_w4\": %s,\n", tamper_w4 ? "true" : "false");
    fprintf(out, "  \"max_weight_requested\": %d,\n", max_weight);
    fprintf(out, "  \"ran_w5\": %s,\n", ran_w5 ? "true" : "false");
    fprintf(out, "  \"w1_accepted\": %" PRIu64 ",\n", R.w1_acc);
    fprintf(out, "  \"w1_harmful\": %" PRIu64 ",\n", R.w1_harm);
    fprintf(out, "  \"w2_accepted\": %" PRIu64 ",\n", R.w2_acc);
    fprintf(out, "  \"w2_harmful\": %" PRIu64 ",\n", R.w2_harm);
    fprintf(out, "  \"w3_accepted\": %" PRIu64 ",\n", R.w3_acc);
    fprintf(out, "  \"w3_harmful\": %" PRIu64 ",\n", R.w3_harm);
    fprintf(out, "  \"w4_accepted\": %" PRIu64 ",\n", R.w4_acc);
    fprintf(out, "  \"w4_harmful\": %" PRIu64 ",\n", R.w4_harm);
    fprintf(out, "  \"w5_accepted\": %" PRIu64 ",\n", R.w5_acc);
    fprintf(out, "  \"w5_harmful\": %" PRIu64 ",\n", R.w5_harm);
    fprintf(out, "  \"d_ge_5\": %s,\n", (R.w1_harm == 0 && R.w2_harm == 0 && R.w3_harm == 0 && R.w4_harm == 0) ? "true" : "false");
    fprintf(out, "  \"d_ge_6\": %s,\n", (ran_w5 && R.w5_harm == 0) ? "true" : "false");
    if (R.has_w4_wit) {
        fprintf(out, "  \"w4_harmful_witness\": [%u, %u, %u, %u],\n", R.w4_wit[0], R.w4_wit[1], R.w4_wit[2], R.w4_wit[3]);
    } else {
        fprintf(out, "  \"w4_harmful_witness\": null,\n");
    }
    if (R.has_w5_wit) {
        fprintf(out, "  \"w5_harmful_witness\": [%u, %u, %u, %u, %u],\n", R.w5_wit[0], R.w5_wit[1], R.w5_wit[2], R.w5_wit[3], R.w5_wit[4]);
    } else {
        fprintf(out, "  \"w5_harmful_witness\": null,\n");
    }
    fprintf(out, "  \"explicit_witness_verified\": %s,\n", wit_verified ? "true" : "false");
    fprintf(out, "  \"explicit_witness_weight\": %u,\n", wit_verified ? wit_len : 0U);
    fprintf(out, "  \"explicit_witness_label_weight\": %u,\n", wit_verified ? wit_lbl_wt : 0U);
    fprintf(out, "  \"explicit_witness_cols\": [");
    if (wit_verified) {
        for (uint32_t i = 0; i < wit_len; i++) fprintf(out, "%s%u", i ? ", " : "", wit_cols[i]);
    }
    fprintf(out, "],\n");
    if (check_moments && design_path) {
        fprintf(out, "  \"moments\": {\n");
        fprintf(out, "    \"passed\": %s,\n", moments_ok ? "true" : "false");
        fprintf(out, "    \"singles_checked\": %" PRIu64 ",\n", M.singles_checked);
        fprintf(out, "    \"singles_bad\": %" PRIu64 ",\n", M.singles_bad);
        fprintf(out, "    \"pairs_checked\": %" PRIu64 ",\n", M.pairs_checked);
        fprintf(out, "    \"pairs_bad\": %" PRIu64 ",\n", M.pairs_bad);
        fprintf(out, "    \"triples_checked\": %" PRIu64 ",\n", M.triples_checked);
        fprintf(out, "    \"triples_bad\": %" PRIu64 ",\n", M.triples_bad);
        fprintf(out, "    \"elapsed_sec\": %.3f\n", M.elapsed_sec);
        fprintf(out, "  },\n");
    }
    fprintf(out, "  \"timings_sec\": {\n");
    fprintf(out, "    \"build\": %.3f,\n", build_sec);
    fprintf(out, "    \"w1_to_w4\": %.3f,\n", R.w1_4_sec);
    fprintf(out, "    \"w5\": %.3f,\n", R.w5_sec);
    fprintf(out, "    \"total\": %.3f\n", total_sec);
    fprintf(out, "  }\n");
    fprintf(out, "}\n");

    if (json_out) fclose(out);
    free_code(&C);
    free_design(&D);
    return moments_ok ? 0 : 1;
}
