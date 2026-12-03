/*
 * msd_phase5_gen.c — Deterministic generator for Phase 5 weighted RM (u | u+v) designs
 * with quadratic B = RM(2, L) and s doubly-punctured points Q subset F subset P.
 *
 * Not part of the verification trust base: both independent C11 verifiers rebuild [G_1; G_0]
 * from scratch solely from the saved design JSON.
 */

#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint64_t g_rng;
static uint64_t next_u64(void) {
    uint64_t z = (g_rng += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline void set_bit(uint64_t *w, uint32_t idx) { w[idx >> 6] |= (1ULL << (idx & 63U)); }
static inline void xor_words(uint64_t *dst, const uint64_t *src, size_t nw) {
    for (size_t i = 0; i < nw; i++) dst[i] ^= src[i];
}
static int first_bit(const uint64_t *w, size_t nw) {
    for (size_t i = 0; i < nw; i++) {
        if (w[i]) return (int)((i << 6) + (size_t)__builtin_ctzll(w[i]));
    }
    return -1;
}

static int cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

int main(int argc, char **argv) {
    if (argc != 6) {
        fprintf(stderr, "Usage: %s <L> <r> <s> <seed> <out.json>\n", argv[0]);
        return 2;
    }
    int L = atoi(argv[1]);
    int r = atoi(argv[2]);
    int s = atoi(argv[3]);
    uint64_t seed = strtoull(argv[4], NULL, 10);
    const char *out_path = argv[5];

    if (L < 5 || L > 17 || r < 2 || 2 * r + 2 >= L || s < 0 || s > 8) {
        fprintf(stderr, "ERROR: invalid L=%d r=%d s=%d\n", L, r, s);
        return 2;
    }
    uint32_t size = 1U << (uint32_t)L;
    uint32_t N_parent = 2U * size;
    uint32_t *monsA = malloc((size_t)size * sizeof(uint32_t));
    if (!monsA) return 1;
    uint32_t dimA = 0, dimB = 0;
    for (uint32_t m = 0; m < size; m++) {
        int pc = __builtin_popcount(m);
        if (pc <= r) monsA[dimA++] = m;
        if (pc <= 2) dimB++;
    }

    g_rng = seed;
    /* Random 3-flat F = x0 + span(v1, v2, v3) */
    uint32_t mask = size - 1U;
    uint32_t x0 = (uint32_t)(next_u64() & mask);
    uint32_t v1 = 0, v2 = 0, v3 = 0;
    while (v1 == 0) v1 = (uint32_t)(next_u64() & mask);
    while (v2 == 0 || v2 == v1) v2 = (uint32_t)(next_u64() & mask);
    while (v3 == 0 || v3 == v1 || v3 == v2 || v3 == (v1 ^ v2)) v3 = (uint32_t)(next_u64() & mask);
    uint32_t F_pts[8];
    for (uint32_t m = 0; m < 8U; m++) {
        F_pts[m] = x0 ^ ((m & 1U) ? v1 : 0U) ^ ((m & 2U) ? v2 : 0U) ^ ((m & 4U) ? v3 : 0U);
    }

    /* Random permutation of F_2^L with F_pts first */
    uint32_t *order = malloc((size_t)size * sizeof(uint32_t));
    uint8_t *inF = calloc((size_t)size, 1);
    if (!order || !inF) { free(monsA); free(order); free(inF); return 1; }
    for (uint32_t i = 0; i < 8U; i++) { order[i] = F_pts[i]; inF[F_pts[i]] = 1; }
    uint32_t pos = 8U;
    for (uint32_t x = 0; x < size; x++) if (!inF[x]) order[pos++] = x;
    for (uint32_t i = size - 1U; i > 8U; i--) {
        uint32_t j = 8U + (uint32_t)(next_u64() % (uint64_t)(i - 8U + 1U));
        uint32_t t = order[i]; order[i] = order[j]; order[j] = t;
    }
    free(inF);

    /* Fast greedy full-rank selection of dimA points P_pts where RM(r,L)|_P has rank dimA */
    size_t nwA = ((size_t)dimA + 63U) / 64U;
    uint64_t **piv = calloc((size_t)dimA, sizeof(uint64_t *));
    uint64_t *cur = malloc(nwA * sizeof(uint64_t));
    uint32_t *P_pts = malloc((size_t)dimA * sizeof(uint32_t));
    if (!piv || !cur || !P_pts) return 1;

    uint32_t nP = 0;
    for (uint32_t oi = 0; oi < size && nP < dimA; oi++) {
        uint32_t x = order[oi];
        memset(cur, 0, nwA * sizeof(uint64_t));
        for (uint32_t i = 0; i < dimA; i++) {
            if ((x & monsA[i]) == monsA[i]) set_bit(cur, i);
        }
        while (1) {
            int b = first_bit(cur, nwA);
            if (b < 0) break;
            if (piv[b]) {
                xor_words(cur, piv[b], nwA);
            } else {
                piv[b] = malloc(nwA * sizeof(uint64_t));
                if (!piv[b]) return 1;
                memcpy(piv[b], cur, nwA * sizeof(uint64_t));
                P_pts[nP++] = x;
                break;
            }
        }
    }
    for (uint32_t i = 0; i < dimA; i++) free(piv[i]);
    free(piv); free(cur); free(order); free(monsA);
    if (nP != dimA) { fprintf(stderr, "ERROR: only found %u / %u points\n", nP, dimA); free(P_pts); return 1; }

    /* Sort P_pts canonically */
    qsort(P_pts, (size_t)dimA, sizeof(uint32_t), cmp_u32);

    /* Q_pts = first s points of F_pts, sorted */
    uint32_t Q_pts[8];
    for (int i = 0; i < s; i++) Q_pts[i] = F_pts[i];
    if (s > 1) qsort(Q_pts, (size_t)s, sizeof(uint32_t), cmp_u32);
    qsort(F_pts, 8U, sizeof(uint32_t), cmp_u32);

    /* Random h_bits on P_pts */
    char *h_str = malloc((size_t)dimA + 1U);
    if (!h_str) { free(P_pts); return 1; }
    for (uint32_t i = 0; i < dimA; i++) h_str[i] = (char)('0' + (next_u64() & 1ULL));
    h_str[dimA] = '\0';

    uint32_t k = dimA + (uint32_t)s;
    uint32_t n = N_parent - k;
    uint32_t r_chk = dimB - (uint32_t)s;
    int target_d = 8 - s;

    FILE *fp = fopen(out_path, "wb");
    if (!fp) { fprintf(stderr, "ERROR: cannot write %s: %s\n", out_path, strerror(errno)); free(P_pts); free(h_str); return 1; }
    fprintf(fp, "{\n");
    fprintf(fp, "  \"schema\": \"msd_phase5_uuv_rm2_design_v1\",\n");
    fprintf(fp, "  \"L\": %d,\n", L);
    fprintf(fp, "  \"r\": %d,\n", r);
    fprintf(fp, "  \"s\": %d,\n", s);
    fprintf(fp, "  \"seed\": %" PRIu64 ",\n", seed);
    fprintf(fp, "  \"n_parent\": %u,\n", N_parent);
    fprintf(fp, "  \"dim_A\": %u,\n", dimA);
    fprintf(fp, "  \"dim_B\": %u,\n", dimB);
    fprintf(fp, "  \"k\": %u,\n", k);
    fprintf(fp, "  \"n\": %u,\n", n);
    fprintf(fp, "  \"r_chk\": %u,\n", r_chk);
    fprintf(fp, "  \"target_d\": %d,\n", target_d);
    fprintf(fp, "  \"points_P\": [");
    for (uint32_t i = 0; i < dimA; i++) fprintf(fp, "%s%u", i ? "," : "", P_pts[i]);
    fprintf(fp, "],\n");
    fprintf(fp, "  \"copies_h_bits\": \"%s\",\n", h_str);
    fprintf(fp, "  \"double_puncture_Q\": [");
    for (int i = 0; i < s; i++) fprintf(fp, "%s%u", i ? "," : "", Q_pts[i]);
    fprintf(fp, "],\n");
    fprintf(fp, "  \"witness_3flat_F\": [");
    for (uint32_t i = 0; i < 8U; i++) fprintf(fp, "%s%u", i ? "," : "", F_pts[i]);
    fprintf(fp, "]\n");
    fprintf(fp, "}\n");
    fclose(fp);
    free(P_pts);
    free(h_str);
    printf("Generated %s: [[%u, %u, <=%d]] r_chk=%u\n", out_path, n, k, target_d, r_chk);
    return 0;
}
