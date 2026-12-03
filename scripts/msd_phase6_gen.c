/*
 * msd_phase6_gen.c — Deterministic generator for Phase 6 weighted RM (u | u+v) designs
 * with quadratic B = RM(2, L), 2r + 2 < L, supporting:
 *   - Mode "standard": full-rank P subset F_2^L (|P| = dim RM(r, L)) containing an 8-point
 *     3-flat F, random copy bits h: P -> {0, 1}, and s double-punctured points Q subset F.
 *   - Mode "c253": C_23 : C_11 (order 253) automorphism-invariant designs on L = 11, r = 4
 *     over GF(2^11) mod (x^11 + x^2 + 1), choosing two 253-orbits (one on copy 0, one on copy 1)
 *     plus optional fixed-point punctures at x = 0 (copy 0 and/or copy 1) and an explicit 8-point
 *     3-flat F subset P.
 *
 * Not part of the verification trust base: both independent C11 verifiers reconstruct [G_1; G_0]
 * (and independently verify any declared automorphism directly on G_0 and G_1) from scratch
 * solely from the saved design JSON.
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

static uint32_t mul11(uint32_t a, uint32_t b) {
    uint32_t r = 0;
    for (int i = 0; i < 11; i++) {
        if (b & 1U) r ^= a;
        a <<= 1;
        if (a & 2048U) a ^= 0x805U;
        b >>= 1;
    }
    return r;
}

static uint32_t pow11(uint32_t a, int e) {
    uint32_t r = 1;
    for (int i = 0; i < e; i++) r = mul11(r, a);
    return r;
}

static int gen_standard(int L, int r, int s, uint64_t seed, const char *out_path) {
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

    qsort(P_pts, (size_t)dimA, sizeof(uint32_t), cmp_u32);
    uint32_t Q_pts[8];
    for (int i = 0; i < s; i++) Q_pts[i] = F_pts[i];
    if (s > 1) qsort(Q_pts, (size_t)s, sizeof(uint32_t), cmp_u32);
    qsort(F_pts, 8U, sizeof(uint32_t), cmp_u32);

    char *h_str = malloc((size_t)dimA + 1U);
    if (!h_str) { free(P_pts); return 1; }
    for (uint32_t i = 0; i < dimA; i++) h_str[i] = (char)('0' + (next_u64() & 1ULL));
    h_str[dimA] = '\0';

    uint32_t k = dimA + (uint32_t)s;
    uint32_t n = N_parent - k;
    uint32_t r_chk = dimA + dimB - k;
    int target_d = 8 - s;

    FILE *fp = fopen(out_path, "wb");
    if (!fp) { fprintf(stderr, "ERROR: cannot write %s: %s\n", out_path, strerror(errno)); free(P_pts); free(h_str); return 1; }
    fprintf(fp, "{\n");
    fprintf(fp, "  \"schema\": \"msd_phase6_uuv_rm2_design_v1\",\n");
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

static int gen_c253(int orb0, int orb1, int add0_c0, int add0_c1, const char *out_path) {
    if (orb0 < 0 || orb0 >= 8 || orb1 < 0 || orb1 >= 8 || orb0 == orb1) {
        fprintf(stderr, "ERROR: need distinct orb0, orb1 in 0..7\n");
        return 2;
    }
    const int L = 11, r = 4;
    const uint32_t size = 2048U, N_parent = 4096U;
    const uint32_t dimA = 562U, dimB = 67U;
    uint32_t g23 = pow11(2U, 89);

    uint8_t seen[2048] = {0};
    uint32_t orbs[16][300], n_orbs = 0;
    uint32_t o253_idx[8], n253 = 0;
    for (uint32_t x = 0; x < size; x++) {
        if (seen[x]) continue;
        uint32_t q[300], qs = 0, qe = 0, len = 0;
        q[qe++] = x; seen[x] = 1;
        while (qs < qe) {
            uint32_t u = q[qs++];
            orbs[n_orbs][len++] = u;
            uint32_t v1 = mul11(u, g23), v2 = mul11(u, u);
            if (!seen[v1]) { seen[v1] = 1; q[qe++] = v1; }
            if (!seen[v2]) { seen[v2] = 1; q[qe++] = v2; }
        }
        qsort(orbs[n_orbs], len, sizeof(uint32_t), cmp_u32);
        if (len == 253U) o253_idx[n253++] = n_orbs;
        n_orbs++;
    }

    uint8_t inP[2048] = {0};
    uint8_t hmap[2048] = {0};
    uint32_t P_pts[600], nP = 0;
    for (uint32_t t = 0; t < 253U; t++) {
        uint32_t x = orbs[o253_idx[orb0]][t];
        inP[x] = 1; hmap[x] = 0; P_pts[nP++] = x;
    }
    for (uint32_t t = 0; t < 253U; t++) {
        uint32_t x = orbs[o253_idx[orb1]][t];
        inP[x] = 1; hmap[x] = 1; P_pts[nP++] = x;
    }
    int s = 0;
    uint32_t Q_pts[2];
    if (add0_c0 && add0_c1) {
        inP[0] = 1; hmap[0] = 0; P_pts[nP++] = 0;
        Q_pts[0] = 0; s = 1;
    } else if (add0_c0) {
        inP[0] = 1; hmap[0] = 0; P_pts[nP++] = 0;
    } else if (add0_c1) {
        inP[0] = 1; hmap[0] = 1; P_pts[nP++] = 0;
    }
    qsort(P_pts, nP, sizeof(uint32_t), cmp_u32);

    /* Find lexicographically first 8-point 3-flat F subset P (containing 0 if s == 1) */
    uint32_t F_pts[8];
    int foundF = 0;
    if (s == 1) {
        for (uint32_t i = 1; i < nP && !foundF; i++) {
            uint32_t v1 = P_pts[i];
            for (uint32_t j = i + 1; j < nP && !foundF; j++) {
                uint32_t v2 = P_pts[j];
                if (!inP[v1 ^ v2]) continue;
                for (uint32_t k = j + 1; k < nP && !foundF; k++) {
                    uint32_t v3 = P_pts[k];
                    if (v3 == (v1 ^ v2)) continue;
                    if (inP[v1 ^ v3] && inP[v2 ^ v3] && inP[v1 ^ v2 ^ v3]) {
                        F_pts[0] = 0; F_pts[1] = v1; F_pts[2] = v2; F_pts[3] = v1 ^ v2;
                        F_pts[4] = v3; F_pts[5] = v1 ^ v3; F_pts[6] = v2 ^ v3; F_pts[7] = v1 ^ v2 ^ v3;
                        foundF = 1;
                    }
                }
            }
        }
    } else {
        for (uint32_t i = 0; i < nP && !foundF; i++) {
            uint32_t x0 = P_pts[i];
            for (uint32_t j = i + 1; j < nP && !foundF; j++) {
                uint32_t v1 = P_pts[j] ^ x0;
                for (uint32_t k = j + 1; k < nP && !foundF; k++) {
                    uint32_t v2 = P_pts[k] ^ x0;
                    if (!inP[x0 ^ v1 ^ v2]) continue;
                    for (uint32_t l = k + 1; l < nP && !foundF; l++) {
                        uint32_t v3 = P_pts[l] ^ x0;
                        if (v3 == (v1 ^ v2)) continue;
                        if (inP[x0 ^ v1 ^ v3] && inP[x0 ^ v2 ^ v3] && inP[x0 ^ v1 ^ v2 ^ v3]) {
                            F_pts[0] = x0; F_pts[1] = x0 ^ v1; F_pts[2] = x0 ^ v2; F_pts[3] = x0 ^ v1 ^ v2;
                            F_pts[4] = x0 ^ v3; F_pts[5] = x0 ^ v1 ^ v3; F_pts[6] = x0 ^ v2 ^ v3; F_pts[7] = x0 ^ v1 ^ v2 ^ v3;
                            foundF = 1;
                        }
                    }
                }
            }
        }
    }
    if (!foundF) { fprintf(stderr, "ERROR: no 3-flat found in P\n"); return 1; }
    qsort(F_pts, 8U, sizeof(uint32_t), cmp_u32);

    uint32_t k = nP + (uint32_t)s;
    uint32_t n = N_parent - k;
    uint32_t r_chk = dimA + dimB - k;
    int target_d = 8 - s;

    FILE *fp = fopen(out_path, "wb");
    if (!fp) { fprintf(stderr, "ERROR: cannot write %s\n", out_path); return 1; }
    fprintf(fp, "{\n");
    fprintf(fp, "  \"schema\": \"msd_phase6_uuv_rm2_design_v1\",\n");
    fprintf(fp, "  \"L\": %d,\n", L);
    fprintf(fp, "  \"r\": %d,\n", r);
    fprintf(fp, "  \"s\": %d,\n", s);
    fprintf(fp, "  \"symmetry\": \"C23_semidirect_C11\",\n");
    fprintf(fp, "  \"gf_poly\": 2053,\n");
    fprintf(fp, "  \"aut_mul_g\": %u,\n", g23);
    fprintf(fp, "  \"aut_frobenius\": 1,\n");
    fprintf(fp, "  \"n_parent\": %u,\n", N_parent);
    fprintf(fp, "  \"dim_A\": %u,\n", dimA);
    fprintf(fp, "  \"dim_B\": %u,\n", dimB);
    fprintf(fp, "  \"k\": %u,\n", k);
    fprintf(fp, "  \"n\": %u,\n", n);
    fprintf(fp, "  \"r_chk\": %u,\n", r_chk);
    fprintf(fp, "  \"target_d\": %d,\n", target_d);
    fprintf(fp, "  \"points_P\": [");
    for (uint32_t i = 0; i < nP; i++) fprintf(fp, "%s%u", i ? "," : "", P_pts[i]);
    fprintf(fp, "],\n");
    fprintf(fp, "  \"copies_h_bits\": \"");
    for (uint32_t i = 0; i < nP; i++) fputc('0' + hmap[P_pts[i]], fp);
    fprintf(fp, "\",\n");
    fprintf(fp, "  \"double_puncture_Q\": [");
    for (int i = 0; i < s; i++) fprintf(fp, "%s%u", i ? "," : "", Q_pts[i]);
    fprintf(fp, "],\n");
    fprintf(fp, "  \"witness_3flat_F\": [");
    for (uint32_t i = 0; i < 8U; i++) fprintf(fp, "%s%u", i ? "," : "", F_pts[i]);
    fprintf(fp, "]\n");
    fprintf(fp, "}\n");
    fclose(fp);
    printf("Generated %s: [[%u, %u, <=%d]] r_chk=%u (C23:C11 orb0=%d orb1=%d add0=(%d,%d))\n",
           out_path, n, k, target_d, r_chk, orb0, orb1, add0_c0, add0_c1);
    return 0;
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "standard") == 0 && argc == 7) {
        return gen_standard(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]),
                            strtoull(argv[5], NULL, 10), argv[6]);
    }
    if (argc >= 2 && strcmp(argv[1], "c253") == 0 && argc == 7) {
        return gen_c253(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]), argv[6]);
    }
    fprintf(stderr, "Usage:\n  %s standard <L> <r> <s> <seed> <out.json>\n  %s c253 <orb0> <orb1> <add0_c0> <add0_c1> <out.json>\n",
            argv[0], argv[0]);
    return 2;
}
