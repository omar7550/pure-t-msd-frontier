/*
 * msd_phase5_verify_hash.c — Engine 2 (Algebraic Lagrange/B_Q Builder + Open-Addressing Hash MITM)
 *
 * Algorithmically independent exact C11 verifier for Phase 5 weighted Reed-Muller (u | u+v)
 * magic-state factories with quadratic B = RM(2, L) and s doubly-punctured points Q subset P.
 *
 * Differences from Engine 1 (msd_phase5_verify_mitm.c):
 *   1. Reconstructs [G_1; G_0] via the algebraic Lagrange basis of RM(r,L) on P and kernel B_Q
 *      of RM(2,L) on Q (plus cross-verification that G_1|_Pi = I_k, G_0|_Pi = 0, and rank(G_0) = r_chk).
 *   2. Exact w1..w4 via partitioned linear-probing OPEN-ADDRESSING HASH TABLES (zero sorting!),
 *      partitioned on mixed HIGH bits ((syn.hi ^ (syn.lo >> 32)) & (P-1)).
 *   3. Exact w5 (--max-weight 5) via MID-bit bucketing ((syn.lo >> 32) & (2^B - 1)), two independent
 *      2^21-bit multiplicative-hash Bloom bitmaps, and an open-addressing hash table per bucket.
 *   4. Raw-matrix witness verification (G_0 e == 0, G_1 e != 0) + --raw-bin regression mode.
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
    uint8_t *b = malloc((size_t)exp_len);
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
        (int)D->n_Q != D->s) {
        free(s); free_design(D); return -1;
    }
    if (json_val(s, "witness_3flat_F")) {
        if (json_u32_list(s, "witness_3flat_F", &D->F_pts, &D->n_F) != 0) {
            free(s); free_design(D); return -1;
        }
    }
    free(s);
    return 0;
}

/* ------------------------------------------------------------------------- Algebraic Lagrange + B_Q builder */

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
    uint64_t *A_on_P;
    uint64_t *evalA;
    size_t nwA;
    size_t nw_sz;
    uint32_t col;
    uint32_t r_start;
    uint32_t r_end;
    int completed;
} rref_job_t;

static void *rref_worker(void *arg) {
    rref_job_t *J = (rref_job_t *)arg;
    const uint64_t *pA = J->A_on_P + (size_t)J->col * J->nwA;
    const uint64_t *pE = J->evalA + (size_t)J->col * J->nw_sz;
    for (uint32_t r = J->r_start; r < J->r_end; r++) {
        if (r == J->col) continue;
        uint64_t *rA = J->A_on_P + (size_t)r * J->nwA;
        if (get_bit(rA, J->col)) {
            xor_words(rA, pA, J->nwA);
            xor_words(J->evalA + (size_t)r * J->nw_sz, pE, J->nw_sz);
        }
    }
    J->completed = 1;
    return NULL;
}

static int build_code_algebraic(const design_t *D, int n_threads, int tamper_w4, code_t *C) {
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

    /* Validate P and Q */
    uint8_t *in_P = calloc((size_t)size, 1);
    uint8_t *in_Q = calloc((size_t)size, 1);
    int32_t *p_pos = malloc((size_t)size * sizeof(int32_t));
    if (!in_P || !in_Q || !p_pos) { free(in_P); free(in_Q); free(p_pos); free(monsA); free(monsB); return -1; }
    for (uint32_t x = 0; x < size; x++) p_pos[x] = -1;
    for (uint32_t i = 0; i < dimA; i++) {
        uint32_t x = D->P_pts[i];
        if (x >= size || in_P[x]) { free(in_P); free(in_Q); free(p_pos); free(monsA); free(monsB); return -1; }
        in_P[x] = 1;
        p_pos[x] = (int32_t)i;
    }
    for (uint32_t i = 0; i < D->n_Q; i++) {
        uint32_t q = D->Q_pts[i];
        if (q >= size || !in_P[q] || in_Q[q]) { free(in_P); free(in_Q); free(p_pos); free(monsA); free(monsB); return -1; }
        in_Q[q] = 1;
    }

    uint32_t s = D->n_Q;
    uint32_t k = dimA + s;
    uint32_t r_chk = dimB - s;
    if (r_chk == 0 || r_chk > 128U) { free(in_P); free(in_Q); free(p_pos); free(monsA); free(monsB); return -1; }

    /* Evaluate RM(r,L) and RM(2,L) */
    uint64_t *evalA = calloc((size_t)dimA * nw_sz, sizeof(uint64_t));
    uint64_t *evalB = calloc((size_t)dimB * nw_sz, sizeof(uint64_t));
    uint64_t *cmask = calloc((size_t)D->L * nw_sz, sizeof(uint64_t));
    if (!evalA || !evalB || !cmask) {
        free(evalA); free(evalB); free(cmask); free(in_P); free(in_Q); free(p_pos); free(monsA); free(monsB);
        return -1;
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

    /* Step 1: RREF on evalA|_P to compute exact Lagrange polynomials a_0..a_{dimA-1} */
    size_t nwA = ((size_t)dimA + 63U) / 64U;
    uint64_t *A_on_P = calloc((size_t)dimA * nwA, sizeof(uint64_t));
    if (!A_on_P) { free(evalA); free(evalB); free(in_P); free(in_Q); free(p_pos); return -1; }
    for (uint32_t i = 0; i < dimA; i++) {
        const uint64_t *rf = evalA + (size_t)i * nw_sz;
        uint64_t *rp = A_on_P + (size_t)i * nwA;
        for (uint32_t j = 0; j < dimA; j++) if (get_bit(rf, D->P_pts[j])) set_bit(rp, j);
    }
    int nt = (n_threads > 1 && dimA >= 1000U) ? n_threads : 1;
    if (nt > 8) nt = 8;
    for (uint32_t col = 0; col < dimA; col++) {
        uint32_t found = dimA;
        for (uint32_t r = col; r < dimA; r++) {
            if (get_bit(A_on_P + (size_t)r * nwA, col)) { found = r; break; }
        }
        if (found == dimA) {
            fprintf(stderr, "ERROR: RM(r,L)|_P is singular at col %u\n", col);
            free(A_on_P); free(evalA); free(evalB); free(in_P); free(in_Q); free(p_pos); return -1;
        }
        if (found != col) {
            for (size_t w = 0; w < nwA; w++) {
                uint64_t t = A_on_P[(size_t)col * nwA + w];
                A_on_P[(size_t)col * nwA + w] = A_on_P[(size_t)found * nwA + w];
                A_on_P[(size_t)found * nwA + w] = t;
            }
            for (size_t w = 0; w < nw_sz; w++) {
                uint64_t t = evalA[(size_t)col * nw_sz + w];
                evalA[(size_t)col * nw_sz + w] = evalA[(size_t)found * nw_sz + w];
                evalA[(size_t)found * nw_sz + w] = t;
            }
        }
        if (nt == 1) {
            rref_job_t j0 = { A_on_P, evalA, nwA, nw_sz, col, 0, dimA, 0 };
            rref_worker(&j0);
            if (!j0.completed) {
                fprintf(stderr, "ERROR: rref_worker failed to complete\n");
                free(A_on_P); free(evalA); free(evalB); free(in_P); free(in_Q); free(p_pos); return -1;
            }
        } else {
            pthread_t th[8];
            rref_job_t jobs[8];
            int created = 0, thread_err = 0;
            for (int t = 0; t < nt; t++) {
                jobs[t] = (rref_job_t){
                    A_on_P, evalA, nwA, nw_sz, col,
                    (uint32_t)(((size_t)dimA * (size_t)t) / (size_t)nt),
                    (uint32_t)(((size_t)dimA * (size_t)(t + 1)) / (size_t)nt),
                    0
                };
                int rc = pthread_create(&th[t], NULL, rref_worker, &jobs[t]);
                if (rc != 0) {
                    fprintf(stderr, "ERROR: pthread_create failed for rref_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
                    thread_err = 1;
                    break;
                }
                created++;
            }
            for (int t = 0; t < created; t++) {
                int rc = pthread_join(th[t], NULL);
                if (rc != 0) {
                    fprintf(stderr, "ERROR: pthread_join failed for rref_worker[%d] (rc=%d: %s)\n", t, rc, strerror(rc));
                    thread_err = 1;
                } else if (!jobs[t].completed) {
                    fprintf(stderr, "ERROR: rref_worker[%d] did not complete\n", t);
                    thread_err = 1;
                }
            }
            if (thread_err || created != nt) {
                free(A_on_P); free(evalA); free(evalB); free(in_P); free(in_Q); free(p_pos); return -1;
            }
        }
    }
    free(A_on_P);

    /* Step 2: RREF on evalB|_Q to split evalB into s Lagrange dual rows B_Q_dual and r_chk kernel rows B_Q */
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
        for (uint32_t r = col; r < dimB; r++) {
            if ((B_on_Q[r] >> col) & 1ULL) { found = r; break; }
        }
        if (found == dimB) {
            fprintf(stderr, "ERROR: RM(2,L)|_Q is rank-deficient at col %u\n", col);
            free(B_on_Q); free(evalA); free(evalB); free(in_P); free(in_Q); free(p_pos); return -1;
        }
        if (found != col) {
            uint64_t tv = B_on_Q[col]; B_on_Q[col] = B_on_Q[found]; B_on_Q[found] = tv;
            for (size_t w = 0; w < nw_sz; w++) {
                uint64_t t = evalB[(size_t)col * nw_sz + w];
                evalB[(size_t)col * nw_sz + w] = evalB[(size_t)found * nw_sz + w];
                evalB[(size_t)found * nw_sz + w] = t;
            }
        }
        for (uint32_t r = 0; r < dimB; r++) {
            if (r != col && ((B_on_Q[r] >> col) & 1ULL)) {
                B_on_Q[r] ^= B_on_Q[col];
                xor_words(evalB + (size_t)r * nw_sz, evalB + (size_t)col * nw_sz, nw_sz);
            }
        }
    }
    free(B_on_Q);
    /* Now evalB[0..s-1] satisfy b_q(Q_pts[q']) = delta_{q, q'}, and evalB[s..dimB-1] form B_Q! */

    /* Step 3: Assemble G0_full (r_chk rows: (a_b, a_b + b) for b in B_Q)
     * and G1_full (k = dimA + s rows:
     *   For q in 0..s-1 (extra puncture (Q_pts[q], 1-h(q))):
     *     row g_{dimA+q} = (a_{b_q}, a_{b_q} + b_q) where a_{b_q}(p) = h(p) b_q(p) on P!
     *     Check on (p, h(p)): a_{b_q}(p) + h(p) b_q(p) = 0 for ALL p in P!
     *     Check on (q', 1-h(q')): a_{b_q}(q') + (1-h(q')) b_q(q') = b_q(q') = delta_{q, q'}!
     *   For j in 0..dimA-1 (puncture (P_pts[j], h(j))):
     *     If P_pts[j] not in Q: (a_j, a_j) vanishes on all other punctures and =1 on (P_pts[j], h(j)).
     *     If P_pts[j] == Q_pts[q]: (a_j, a_j) equals 1 on BOTH (q, h(q)) and (q, 1-h(q)), so XORing
     *       g_{dimA+q} sets (q, 1-h(q)) to 0 while keeping (q, h(q)) = 1!
     */
    uint64_t *G0_c0 = calloc((size_t)r_chk * nw_sz, sizeof(uint64_t));
    uint64_t *G0_c1 = calloc((size_t)r_chk * nw_sz, sizeof(uint64_t));
    uint64_t *G1_c0 = calloc((size_t)k * nw_sz, sizeof(uint64_t));
    uint64_t *G1_c1 = calloc((size_t)k * nw_sz, sizeof(uint64_t));
    if (!G0_c0 || !G0_c1 || !G1_c0 || !G1_c1) {
        free(G0_c0); free(G0_c1); free(G1_c0); free(G1_c1);
        free(evalA); free(evalB); free(in_P); free(in_Q); free(p_pos); return -1;
    }

    for (uint32_t c = 0; c < r_chk; c++) {
        const uint64_t *b = evalB + (size_t)(s + c) * nw_sz;
        uint64_t *g0 = G0_c0 + (size_t)c * nw_sz;
        uint64_t *g1 = G0_c1 + (size_t)c * nw_sz;
        for (uint32_t j = 0; j < dimA; j++) {
            if (D->h_bits[j] && get_bit(b, D->P_pts[j])) {
                xor_words(g0, evalA + (size_t)j * nw_sz, nw_sz);
            }
        }
        for (size_t w = 0; w < nw_sz; w++) g1[w] = g0[w] ^ b[w];
    }

    /* Extra s rows of G1 (indices dimA..dimA+s-1) */
    for (uint32_t q = 0; q < s; q++) {
        const uint64_t *bq = evalB + (size_t)q * nw_sz;
        uint64_t *g0 = G1_c0 + (size_t)(dimA + q) * nw_sz;
        uint64_t *g1 = G1_c1 + (size_t)(dimA + q) * nw_sz;
        for (uint32_t j = 0; j < dimA; j++) {
            if (D->h_bits[j] && get_bit(bq, D->P_pts[j])) {
                xor_words(g0, evalA + (size_t)j * nw_sz, nw_sz);
            }
        }
        for (size_t w = 0; w < nw_sz; w++) g1[w] = g0[w] ^ bq[w];
    }
    /* First dimA rows of G1 */
    for (uint32_t j = 0; j < dimA; j++) {
        uint64_t *g0 = G1_c0 + (size_t)j * nw_sz;
        uint64_t *g1 = G1_c1 + (size_t)j * nw_sz;
        memcpy(g0, evalA + (size_t)j * nw_sz, nw_sz * sizeof(uint64_t));
        memcpy(g1, evalA + (size_t)j * nw_sz, nw_sz * sizeof(uint64_t));
        if (in_Q[D->P_pts[j]]) {
            /* Find which q */
            for (uint32_t q = 0; q < s; q++) {
                if (D->Q_pts[q] == D->P_pts[j]) {
                    xor_words(g0, G1_c0 + (size_t)(dimA + q) * nw_sz, nw_sz);
                    xor_words(g1, G1_c1 + (size_t)(dimA + q) * nw_sz, nw_sz);
                    break;
                }
            }
        }
    }

    /* Independent boundary verification: G1|_Pi == I_k and G0|_Pi == 0! */
    uint32_t *Pi = malloc((size_t)k * sizeof(uint32_t));
    uint8_t *is_punc = calloc((size_t)N_parent, 1);
    if (!Pi || !is_punc) {
        free(Pi); free(is_punc); free(G0_c0); free(G0_c1); free(G1_c0); free(G1_c1);
        free(evalA); free(evalB); free(in_P); free(in_Q); free(p_pos); return -1;
    }
    for (uint32_t j = 0; j < dimA; j++) {
        Pi[j] = (uint32_t)D->h_bits[j] * size + D->P_pts[j];
        is_punc[Pi[j]] = 1;
    }
    for (uint32_t q = 0; q < s; q++) {
        uint32_t j = (uint32_t)p_pos[D->Q_pts[q]];
        Pi[dimA + q] = (uint32_t)(1U - D->h_bits[j]) * size + D->Q_pts[q];
        is_punc[Pi[dimA + q]] = 1;
    }

    for (uint32_t c = 0; c < r_chk; c++) {
        const uint64_t *g0 = G0_c0 + (size_t)c * nw_sz;
        const uint64_t *g1 = G0_c1 + (size_t)c * nw_sz;
        for (uint32_t j = 0; j < k; j++) {
            uint32_t y = Pi[j] >= size ? 1U : 0U;
            uint32_t x = y ? Pi[j] - size : Pi[j];
            if (get_bit(y ? g1 : g0, x) != 0) {
                fprintf(stderr, "ERROR: algebraic G0 nonzero on Pi[%u]\n", j);
                free(Pi); free(is_punc); free(G0_c0); free(G0_c1); free(G1_c0); free(G1_c1);
                free(evalA); free(evalB); free(in_P); free(in_Q); free(p_pos); return -1;
            }
        }
    }
    for (uint32_t i = 0; i < k; i++) {
        const uint64_t *g0 = G1_c0 + (size_t)i * nw_sz;
        const uint64_t *g1 = G1_c1 + (size_t)i * nw_sz;
        for (uint32_t j = 0; j < k; j++) {
            uint32_t y = Pi[j] >= size ? 1U : 0U;
            uint32_t x = y ? Pi[j] - size : Pi[j];
            int exp = (i == j) ? 1 : 0;
            if (get_bit(y ? g1 : g0, x) != exp) {
                fprintf(stderr, "ERROR: algebraic G1|_Pi != I_k at (%u, %u)\n", i, j);
                free(Pi); free(is_punc); free(G0_c0); free(G0_c1); free(G1_c0); free(G1_c1);
                free(evalA); free(evalB); free(in_P); free(in_Q); free(p_pos); return -1;
            }
        }
    }

    /* Extract kept columns, syndromes, G0_kept, G1_kept, col_labels */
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
    for (uint32_t coord = 0; coord < N_parent; coord++) {
        if (!is_punc[coord]) C->kept_coords[nk++] = coord;
    }
    if (nk != n) {
        free(Pi); free(is_punc); free(G0_c0); free(G0_c1); free(G1_c0); free(G1_c1);
        free(evalA); free(evalB); free(in_P); free(in_Q); free(p_pos); free_code(C); return -1;
    }

    for (uint32_t c = 0; c < r_chk; c++) {
        const uint64_t *g0 = G0_c0 + (size_t)c * nw_sz;
        const uint64_t *g1 = G0_c1 + (size_t)c * nw_sz;
        uint64_t *dst = C->G0_kept + (size_t)c * C->nw_kept;
        for (uint32_t j = 0; j < n; j++) {
            uint32_t coord = C->kept_coords[j];
            uint32_t y = coord >= size ? 1U : 0U;
            uint32_t x = y ? coord - size : coord;
            if (get_bit(y ? g1 : g0, x)) {
                set_bit(dst, j);
                if (c < 64U) C->syns[j].lo |= (1ULL << c);
                else C->syns[j].hi |= (1ULL << (c - 64U));
            }
        }
    }
    for (uint32_t i = 0; i < k; i++) {
        const uint64_t *g0 = G1_c0 + (size_t)i * nw_sz;
        const uint64_t *g1 = G1_c1 + (size_t)i * nw_sz;
        uint64_t *dst = C->G1_kept + (size_t)i * C->nw_kept;
        for (uint32_t j = 0; j < n; j++) {
            uint32_t coord = C->kept_coords[j];
            uint32_t y = coord >= size ? 1U : 0U;
            uint32_t x = y ? coord - size : coord;
            if (get_bit(y ? g1 : g0, x)) {
                set_bit(dst, j);
                set_bit(C->col_labels + (size_t)j * C->nw_lbl, i);
            }
        }
    }

    if (tamper_w4 && n >= 4U) {
        C->syns[3].lo = C->syns[0].lo ^ C->syns[1].lo ^ C->syns[2].lo;
        C->syns[3].hi = C->syns[0].hi ^ C->syns[1].hi ^ C->syns[2].hi;
        C->col_labels[3 * C->nw_lbl] ^= 1ULL;
    }

    free(Pi); free(is_punc); free(G0_c0); free(G0_c1); free(G1_c0); free(G1_c1);
    free(evalA); free(evalB); free(in_P); free(in_Q); free(p_pos);
    return 0;
}

/* ------------------------------------------------------------------------- Engine 2: Open-Addressing Hash MITM (w1..w4) */

typedef struct {
    uint64_t lo;
    uint64_t hi;
    uint32_t head;  /* 1-based index into node pool; 0 = empty */
} ht_slot_t;

typedef struct {
    uint32_t i;
    uint32_t j;
    uint32_t next;  /* 1-based next node; 0 = end */
} pair_node_t;

typedef struct {
    uint64_t lo;
    uint64_t hi;
    uint32_t idx;
    uint8_t used;
} s1_slot_t;

static int lbl_xor_nz3(const code_t *C, uint32_t a, uint32_t b, uint32_t c) {
    const uint64_t *la = C->col_labels + (size_t)a * C->nw_lbl;
    const uint64_t *lb = C->col_labels + (size_t)b * C->nw_lbl;
    const uint64_t *lc = C->col_labels + (size_t)c * C->nw_lbl;
    for (size_t w = 0; w < C->nw_lbl; w++) if (la[w] ^ lb[w] ^ lc[w]) return 1;
    return 0;
}
static int lbl_xor_nz4(const code_t *C, uint32_t a, uint32_t b, uint32_t c, uint32_t d) {
    const uint64_t *la = C->col_labels + (size_t)a * C->nw_lbl;
    const uint64_t *lb = C->col_labels + (size_t)b * C->nw_lbl;
    const uint64_t *lc = C->col_labels + (size_t)c * C->nw_lbl;
    const uint64_t *ld = C->col_labels + (size_t)d * C->nw_lbl;
    for (size_t w = 0; w < C->nw_lbl; w++) if (la[w] ^ lb[w] ^ lc[w] ^ ld[w]) return 1;
    return 0;
}
static int lbl_xor_nz5(const code_t *C, uint32_t a, uint32_t b, uint32_t c, uint32_t d, uint32_t e) {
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
    const s1_slot_t *s1_ht;
    uint32_t s1_mask;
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
} hash_w4_job_t;

static void *hash_w4_worker(void *arg) {
    hash_w4_job_t *J = (hash_w4_job_t *)arg;
    const code_t *C = J->C;
    uint32_t n = C->n;
    const syn128_t *syns = C->syns;
    uint32_t P = J->n_passes;
    uint32_t pmask = P - 1U;

    /* Pre-bucket singletons by pass_of_syn(lo, hi, pmask) */
    uint32_t *bcnt = calloc((size_t)P, sizeof(uint32_t));
    uint32_t *bstart = malloc((size_t)P * sizeof(uint32_t));
    uint32_t *bend = malloc((size_t)P * sizeof(uint32_t));
    uint32_t *bcur = malloc((size_t)P * sizeof(uint32_t));
    uint32_t *bidx = malloc((size_t)n * sizeof(uint32_t));
    syn128_t *bsyn = malloc((size_t)n * sizeof(syn128_t));
    if (!bcnt || !bstart || !bend || !bcur || !bidx || !bsyn) {
        free(bcnt); free(bstart); free(bend); free(bcur); free(bidx); free(bsyn);
        J->oom = 1; return NULL;
    }
    for (uint32_t i = 0; i < n; i++) bcnt[pass_of_syn(syns[i].lo, syns[i].hi, pmask)]++;
    uint32_t acc = 0;
    for (uint32_t p = 0; p < P; p++) { bstart[p] = acc; bcur[p] = acc; acc += bcnt[p]; bend[p] = acc; }
    for (uint32_t i = 0; i < n; i++) {
        uint32_t b = pass_of_syn(syns[i].lo, syns[i].hi, pmask);
        uint32_t pos = bcur[b]++;
        bidx[pos] = i;
        bsyn[pos] = syns[i];
    }
    free(bcnt); free(bcur);

    /* Size open-addressing hash table for one pass (load factor <= 0.5) */
    uint64_t approx_per_pass = ((uint64_t)n * (uint64_t)(n - 1U) / 2ULL) / (uint64_t)P + 4096ULL;
    size_t ht_sz = 1024U;
    while (ht_sz < (size_t)(approx_per_pass * 2ULL + 1024ULL)) ht_sz <<= 1;
    uint32_t ht_mask = (uint32_t)(ht_sz - 1U);
    size_t pool_cap = (size_t)(approx_per_pass * 3ULL / 2ULL + 65536ULL);
    ht_slot_t *ht = malloc(ht_sz * sizeof(ht_slot_t));
    pair_node_t *pool = malloc((pool_cap + 1U) * sizeof(pair_node_t));
    if (!ht || !pool) {
        free(ht); free(pool); free(bstart); free(bend); free(bidx); free(bsyn);
        J->oom = 1; return NULL;
    }

    for (uint32_t pass = J->p_start; pass < J->p_end; pass++) {
        memset(ht, 0, ht_sz * sizeof(ht_slot_t));
        uint32_t pool_used = 0;
        uint32_t unique_keys = 0;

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
                    uint64_t xlo = ulo ^ bsyn[v].lo;
                    uint64_t xhi = uhi ^ bsyn[v].hi;
                    uint32_t vi = bidx[v];

                    /* Check w3 against singleton open-addressing hash table */
                    uint64_t h = hash_syn(xlo, xhi);
                    uint32_t sslot = (uint32_t)h & J->s1_mask;
                    while (J->s1_ht[sslot].used) {
                        if (J->s1_ht[sslot].lo == xlo && J->s1_ht[sslot].hi == xhi) {
                            uint32_t c0 = J->s1_ht[sslot].idx;
                            if (c0 != ui && c0 != vi) {
                                J->w3_acc_raw++;
                                if (lbl_xor_nz3(C, c0, ui, vi)) J->w3_harm_raw++;
                            }
                        }
                        sslot = (sslot + 1U) & J->s1_mask;
                    }

                    /* Insert into pair open-addressing hash table */
                    if ((size_t)pool_used + 2U >= pool_cap) {
                        pool_cap = pool_cap * 3U / 2U + 65536U;
                        pair_node_t *np = realloc(pool, (pool_cap + 1U) * sizeof(pair_node_t));
                        if (!np) {
                            free(pool); free(ht); free(bstart); free(bend); free(bidx); free(bsyn);
                            J->oom = 1; return NULL;
                        }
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
                        ht[slot].lo = xlo;
                        ht[slot].hi = xhi;
                        unique_keys++;
                        if ((size_t)unique_keys * 4U >= ht_sz * 3U) {
                            /* Guard against unexpected high load */
                            fprintf(stderr, "ERROR: hash table load > 0.75; increase --passes\n");
                            free(pool); free(ht); free(bstart); free(bend); free(bidx); free(bsyn);
                            J->oom = 1; return NULL;
                        }
                    }
                    ht[slot].head = nid;
                }
            }
        }

        /* Sweep occupied hash slots with >= 2 pairs for exact w4 */
        for (size_t s = 0; s < ht_sz; s++) {
            uint32_t h0 = ht[s].head;
            if (h0 == 0U) continue;
            uint32_t h1 = pool[h0].next;
            if (h1 == 0U) continue;
            /* Collect chain */
            for (uint32_t a = h0; a != 0U; a = pool[a].next) {
                uint32_t ai = pool[a].i, aj = pool[a].j;
                for (uint32_t b = pool[a].next; b != 0U; b = pool[b].next) {
                    uint32_t bi = pool[b].i, bj = pool[b].j;
                    if (ai != bi && ai != bj && aj != bi && aj != bj) {
                        J->w4_acc_raw++;
                        if (lbl_xor_nz4(C, ai, aj, bi, bj)) {
                            J->w4_harm_raw++;
                            if (!J->has_w4_wit) {
                                J->has_w4_wit = 1;
                                J->w4_wit[0] = ai; J->w4_wit[1] = aj;
                                J->w4_wit[2] = bi; J->w4_wit[3] = bj;
                            }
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

static int run_w1_to_w4_hash(const code_t *C, uint32_t n_passes, int n_threads, dist_res_t *R) {
    double t0 = now_sec();
    uint32_t n = C->n;
    uint32_t s1_sz = 1024U;
    while (s1_sz < n * 4U) s1_sz <<= 1;
    uint32_t s1_mask = s1_sz - 1U;
    s1_slot_t *s1_ht = calloc((size_t)s1_sz, sizeof(s1_slot_t));
    if (!s1_ht) return -1;

    for (uint32_t i = 0; i < n; i++) {
        uint64_t lo = C->syns[i].lo, hi = C->syns[i].hi;
        if ((lo | hi) == 0ULL) {
            R->w1_acc++;
            const uint64_t *li = C->col_labels + (size_t)i * C->nw_lbl;
            for (size_t w = 0; w < C->nw_lbl; w++) if (li[w]) { R->w1_harm++; break; }
        }
        uint32_t slot = (uint32_t)hash_syn(lo, hi) & s1_mask;
        while (s1_ht[slot].used) {
            if (s1_ht[slot].lo == lo && s1_ht[slot].hi == hi) {
                R->w2_acc++;
                const uint64_t *li = C->col_labels + (size_t)i * C->nw_lbl;
                const uint64_t *lj = C->col_labels + (size_t)s1_ht[slot].idx * C->nw_lbl;
                for (size_t w = 0; w < C->nw_lbl; w++) if (li[w] ^ lj[w]) { R->w2_harm++; break; }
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
        jobs[t].C = C;
        jobs[t].s1_ht = s1_ht;
        jobs[t].s1_mask = s1_mask;
        jobs[t].n_passes = n_passes;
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
        w3a += jobs[t].w3_acc_raw;
        w3h += jobs[t].w3_harm_raw;
        w4a += jobs[t].w4_acc_raw;
        w4h += jobs[t].w4_harm_raw;
        if (!R->has_w4_wit && jobs[t].has_w4_wit) {
            R->has_w4_wit = 1;
            memcpy(R->w4_wit, jobs[t].w4_wit, sizeof(R->w4_wit));
        }
    }
    free(s1_ht);
    if (err || created != nt || total_completed_passes != n_passes) {
        fprintf(stderr, "ERROR: hash_w4_worker execution failed (created=%d/%d, passes=%u/%u)\n",
                created, nt, total_completed_passes, n_passes);
        return -1;
    }
    if ((w3a % 3ULL) != 0ULL || (w3h % 3ULL) != 0ULL || (w4a % 3ULL) != 0ULL || (w4h % 3ULL) != 0ULL) {
        fprintf(stderr, "ERROR: hash split counts not divisible by 3\n");
        return -1;
    }
    R->w3_acc = w3a / 3ULL;
    R->w3_harm = w3h / 3ULL;
    R->w4_acc = w4a / 3ULL;
    R->w4_harm = w4h / 3ULL;
    R->w1_4_sec = now_sec() - t0;
    return 0;
}

/* ------------------------------------------------------------------------- Engine 2: w5 Mid-Bit Dual-Bitmap Hash MITM */

typedef struct {
    uint64_t lo, hi;
    uint32_t u, v;
} w5_slot_t;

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
} hash_w5_job_t;

static void *hash_w5_worker(void *arg) {
    hash_w5_job_t *J = (hash_w5_job_t *)arg;
    const code_t *C = J->C;
    uint32_t n = C->n;
    uint32_t NB = J->n_buckets;
    uint32_t bmask = NB - 1U;
    const uint64_t *slo = J->slo;
    const uint64_t *shi = J->shi;
    const uint32_t *orig_idx = J->orig_idx;
    const uint32_t *blk_start = J->blk_start;
    const uint32_t *blk_end = J->blk_end;

    /* Two independent 2^21-bit (256 KiB each) bitmaps + open-addressing hash table per bucket */
    const uint32_t BM_BITS = 21U;
    const uint32_t BM_MASK = (1U << BM_BITS) - 1U;
    uint64_t *bm1 = malloc((1ULL << (BM_BITS - 6U)) * sizeof(uint64_t));
    uint64_t *bm2 = malloc((1ULL << (BM_BITS - 6U)) * sizeof(uint64_t));

    uint64_t approx = ((uint64_t)n * (uint64_t)(n - 1U) / 2ULL) / (uint64_t)NB + 1024ULL;
    uint32_t ht_sz = 1024U;
    while (ht_sz < approx * 3ULL) ht_sz <<= 1;
    uint32_t ht_mask = ht_sz - 1U;
    w5_slot_t *ht = malloc((size_t)ht_sz * sizeof(w5_slot_t));
    uint8_t *ht_used = malloc((size_t)ht_sz);
    if (!bm1 || !bm2 || !ht || !ht_used) {
        free(bm1); free(bm2); free(ht); free(ht_used);
        J->oom = 1; return NULL;
    }

    for (uint32_t b = J->b_start; b < J->b_end; b++) {
        memset(bm1, 0, (1ULL << (BM_BITS - 6U)) * sizeof(uint64_t));
        memset(bm2, 0, (1ULL << (BM_BITS - 6U)) * sizeof(uint64_t));
        memset(ht_used, 0, (size_t)ht_sz);

        for (uint32_t p = 0; p < NB; p++) {
            uint32_t q = p ^ b;
            if (q < p) continue;
            uint32_t ps = blk_start[p], pe = blk_end[p];
            uint32_t qs = blk_start[q], qe = blk_end[q];
            for (uint32_t u = ps; u < pe; u++) {
                uint32_t v0 = (p == q) ? (u + 1U) : qs;
                uint64_t ulo = slo[u], uhi = shi[u];
                for (uint32_t v = v0; v < qe; v++) {
                    uint64_t xlo = ulo ^ slo[v];
                    uint64_t xhi = uhi ^ shi[v];
                    uint32_t h1 = (uint32_t)(xlo & (uint64_t)BM_MASK);
                    uint32_t h2 = (uint32_t)(((xlo >> 11) ^ (xhi * 0x9e3779b97f4a7c15ULL)) & (uint64_t)BM_MASK);
                    bm1[h1 >> 6] |= (1ULL << (h1 & 63U));
                    bm2[h2 >> 6] |= (1ULL << (h2 & 63U));
                    uint32_t slot = (uint32_t)(hash_syn(xlo, xhi) >> 32) & ht_mask;
                    while (ht_used[slot]) slot = (slot + 1U) & ht_mask;
                    ht_used[slot] = 1U;
                    ht[slot] = (w5_slot_t){ xlo, xhi, u, v };
                }
            }
        }

        /* Scan triples (i < j < k) landing in bucket b via bits 32..32+B-1 of slo! */
        for (uint32_t i = 0; i < n; i++) {
            uint64_t ilo = slo[i], ihi = shi[i];
            for (uint32_t j = i + 1U; j < n; j++) {
                uint64_t ijlo = ilo ^ slo[j];
                uint32_t q = ((uint32_t)(ijlo >> 32) & bmask) ^ b;
                uint32_t ke = blk_end[q];
                if (ke <= j + 1U) continue;
                uint32_t ks = blk_start[q];
                if (ks <= j) ks = j + 1U;
                uint64_t ijhi = ihi ^ shi[j];
                for (uint32_t k = ks; k < ke; k++) {
                    uint64_t xlo = ijlo ^ slo[k];
                    uint32_t h1 = (uint32_t)(xlo & (uint64_t)BM_MASK);
                    if (!((bm1[h1 >> 6] >> (h1 & 63U)) & 1ULL)) continue;
                    uint64_t xhi = ijhi ^ shi[k];
                    uint32_t h2 = (uint32_t)(((xlo >> 11) ^ (xhi * 0x9e3779b97f4a7c15ULL)) & (uint64_t)BM_MASK);
                    if (!((bm2[h2 >> 6] >> (h2 & 63U)) & 1ULL)) continue;
                    uint32_t slot = (uint32_t)(hash_syn(xlo, xhi) >> 32) & ht_mask;
                    while (ht_used[slot]) {
                        if (ht[slot].lo == xlo && ht[slot].hi == xhi) {
                            uint32_t u = ht[slot].u, v = ht[slot].v;
                            if (u != i && u != j && u != k && v != i && v != j && v != k) {
                                J->w5_acc_raw++;
                                uint32_t oi = orig_idx[i], oj = orig_idx[j], ok = orig_idx[k];
                                uint32_t ou = orig_idx[u], ov = orig_idx[v];
                                if (lbl_xor_nz5(C, oi, oj, ok, ou, ov)) {
                                    J->w5_harm_raw++;
                                    if (!J->has_w5_wit) {
                                        J->has_w5_wit = 1;
                                        J->w5_wit[0] = oi; J->w5_wit[1] = oj; J->w5_wit[2] = ok;
                                        J->w5_wit[3] = ou; J->w5_wit[4] = ov;
                                    }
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
    for (uint32_t i = 0; i < n; i++) cnt[(C->syns[i].lo >> 32) & bmask]++;
    uint32_t acc = 0;
    for (uint32_t b = 0; b < NB; b++) { blk_start[b] = acc; cur[b] = acc; acc += cnt[b]; blk_end[b] = acc; }
    for (uint32_t i = 0; i < n; i++) {
        uint32_t b = (uint32_t)((C->syns[i].lo >> 32) & bmask);
        uint32_t pos = cur[b]++;
        slo[pos] = C->syns[i].lo;
        shi[pos] = C->syns[i].hi;
        orig_idx[pos] = i;
    }
    free(cnt); free(cur);

    int nt = n_threads > 1 ? n_threads : 1;
    if (nt > 8) nt = 8;
    pthread_t th[8];
    hash_w5_job_t jobs[8];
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
        a5 += jobs[t].w5_acc_raw;
        h5 += jobs[t].w5_harm_raw;
        if (!R->has_w5_wit && jobs[t].has_w5_wit) {
            R->has_w5_wit = 1;
            memcpy(R->w5_wit, jobs[t].w5_wit, sizeof(R->w5_wit));
        }
    }
    free(slo); free(shi); free(orig_idx); free(blk_start); free(blk_end);
    if (err || created != nt || total_completed_buckets != NB) {
        fprintf(stderr, "ERROR: hash_w5_worker execution failed (created=%d/%d, buckets=%u/%u)\n",
                created, nt, total_completed_buckets, NB);
        return -1;
    }
    if ((a5 % 10ULL) != 0ULL || (h5 % 10ULL) != 0ULL) {
        fprintf(stderr, "ERROR: hash w5 counts not divisible by 10\n");
        return -1;
    }
    R->w5_acc = a5 / 10ULL;
    R->w5_harm = h5 / 10ULL;
    R->w5_sec = now_sec() - t0;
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

int main(int argc, char **argv) {
    const char *design_path = NULL;
    const char *raw_bin_path = NULL;
    const char *json_out = NULL;
    int max_weight = 4;
    int n_threads = 3;
    uint32_t n_passes = 16U;
    uint32_t w5_bits = 9U;
    int tamper_w4 = 0;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--design") == 0 && i + 1 < argc) design_path = argv[++i];
        else if (strcmp(argv[i], "--raw-bin") == 0 && i + 1 < argc) raw_bin_path = argv[++i];
        else if (strcmp(argv[i], "--json-out") == 0 && i + 1 < argc) json_out = argv[++i];
        else if (strcmp(argv[i], "--max-weight") == 0 && i + 1 < argc) max_weight = atoi(argv[++i]);
        else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) n_threads = atoi(argv[++i]);
        else if (strcmp(argv[i], "--passes") == 0 && i + 1 < argc) n_passes = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--w5-bits") == 0 && i + 1 < argc) w5_bits = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--tamper-w4") == 0) tamper_w4 = 1;
        else { fprintf(stderr, "ERROR: unknown arg %s\n", argv[i]); return 2; }
    }
    if ((!design_path && !raw_bin_path) || (design_path && raw_bin_path)) {
        fprintf(stderr, "Usage: %s (--design file.json | --raw-bin file.bin) [--max-weight 4|5] [--threads 3] [--passes 16] [--w5-bits 9] [--tamper-w4] [--json-out out.json]\n", argv[0]);
        return 2;
    }
    if (n_threads < 1 || n_threads > 8 || n_passes == 0 || (n_passes & (n_passes - 1U)) != 0U) {
        fprintf(stderr, "ERROR: invalid threads or passes\n");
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
        if (build_code_algebraic(&D, n_threads, tamper_w4, &C) != 0) { free_design(&D); return 1; }
        build_sec = now_sec() - tb;
    } else {
        if (load_raw_bin(raw_bin_path, &C) != 0) return 1;
    }

    dist_res_t R;
    memset(&R, 0, sizeof(R));
    if (run_w1_to_w4_hash(&C, n_passes, n_threads, &R) != 0) {
        free_code(&C); free_design(&D); return 1;
    }

    int ran_w5 = 0;
    if (max_weight >= 5 && R.w1_harm == 0 && R.w2_harm == 0 && R.w3_harm == 0 && R.w4_harm == 0) {
        if (run_w5_hash(&C, w5_bits, n_threads, &R) != 0) {
            free_code(&C); free_design(&D); return 1;
        }
        ran_w5 = 1;
    }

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
    if (!out) { free_code(&C); free_design(&D); return 1; }

    fprintf(out, "{\n");
    fprintf(out, "  \"engine\": \"msd_phase5_verify_hash\",\n");
    fprintf(out, "  \"algorithm\": \"algebraic_lagrange_bq_plus_open_addressing_hash_mitm\",\n");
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
    return 0;
}
