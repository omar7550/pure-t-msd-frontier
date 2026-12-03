/*
 * msd_phase7_gen.c — Deterministic generator for Phase 7 weighted Reed-Muller (u | u+v)
 * magic-state factories with quadratic B = RM(2, L), 2r + 2 < L, using hyperplane
 * C_11 : C_10 (order 110) symmetry acting on GF(2^10) mod (x^10 + x^3 + 1) inside F_2^11.
 *
 * For L = 11, r = 4:
 *   RM(4, 11) = {(f, f + g) : f in RM(4, 10), g in RM(3, 10)},
 *   dim RM(4, 10) = 386, dim RM(3, 10) = 176, dim RM(4, 11) = 562.
 * Selecting C_11 : C_10-invariant full-rank subsets P_0 subset F_2^10 (on x_10 = 0, |P_0| <= 386)
 * and P_1 subset F_2^10 (on x_10 = 1, |P_1| <= 176) with orbit-constant copy bits h: P -> {0, 1}
 * and optional fixed-point double-puncture Q = {0} (s in {0, 1}) produces C_11 : C_10-invariant
 * designs up to the exact theoretical maximum k = 562 ([[3534, 562, <=8]], gamma = 0.8842 < 0.90).
 *
 * Not part of the verification trust base: both independent C11 verifiers reconstruct [G_1; G_0]
 * and directly matrix-verify the automorphism group on G_0_kept and [G_1_kept; G_0_kept] solely
 * from the saved design JSON.
 */

#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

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

static uint32_t gf_mul10(uint32_t a, uint32_t b) {
    uint32_t r = 0;
    for (int i = 0; i < 10; i++) {
        if (b & 1U) r ^= a;
        a <<= 1;
        if (a & 1024U) a ^= 0x409U; /* x^10 + x^3 + 1 */
        b >>= 1;
    }
    return r;
}

static uint32_t gf_pow10(uint32_t a, uint32_t e) {
    uint32_t r = 1;
    while (e) {
        if (e & 1U) r = gf_mul10(r, a);
        a = gf_mul10(a, a);
        e >>= 1;
    }
    return r;
}

static int parse_u32_list(const char *s, uint32_t *out, int max_n) {
    if (!s || !*s || strcmp(s, "none") == 0) return 0;
    int n = 0;
    const char *p = s;
    while (*p) {
        if (n >= max_n) return -1;
        char *end = NULL;
        unsigned long v = strtoul(p, &end, 10);
        if (end == p) return -1;
        out[n++] = (uint32_t)v;
        if (*end == ',') p = end + 1;
        else if (*end == '\0') break;
        else return -1;
    }
    return n;
}

static int check_rm_full_rank(int L, int r, const uint32_t *P, uint32_t nP) {
    uint32_t size = 1U << (uint32_t)L;
    uint32_t *mons = malloc((size_t)size * sizeof(uint32_t));
    if (!mons) return -1;
    uint32_t dim = 0;
    for (uint32_t m = 0; m < size; m++) {
        if (__builtin_popcount(m) <= r) mons[dim++] = m;
    }
    if (nP > dim) { free(mons); return 0; }
    size_t nw = ((size_t)dim + 63U) / 64U;
    uint64_t **piv = calloc((size_t)dim, sizeof(uint64_t *));
    uint64_t *cur = malloc(nw * sizeof(uint64_t));
    if (!piv || !cur) { free(mons); free(piv); free(cur); return -1; }
    uint32_t rank = 0;
    for (uint32_t idx = 0; idx < nP; idx++) {
        uint32_t x = P[idx];
        memset(cur, 0, nw * sizeof(uint64_t));
        for (uint32_t i = 0; i < dim; i++) {
            if ((x & mons[i]) == mons[i]) set_bit(cur, i);
        }
        while (1) {
            int b = first_bit(cur, nw);
            if (b < 0) break;
            if (piv[b]) xor_words(cur, piv[b], nw);
            else {
                piv[b] = malloc(nw * sizeof(uint64_t));
                if (!piv[b]) { rank = 0; break; }
                memcpy(piv[b], cur, nw * sizeof(uint64_t));
                rank++;
                break;
            }
        }
    }
    for (uint32_t i = 0; i < dim; i++) free(piv[i]);
    free(piv); free(cur); free(mons);
    return (rank == nP) ? 1 : 0;
}

static int gen_hyper10_c110(const char *p0_spec, const char *p1_spec,
                            uint32_t h0_mask, uint32_t h1_mask, int s,
                            const char *out_path) {
    if (s != 0 && s != 1) {
        fprintf(stderr, "ERROR: s must be 0 or 1\n");
        return 2;
    }
    const int L = 11, r = 4;
    const uint32_t size = 1U << (uint32_t)L;
    const uint32_t N_parent = 2U * size;
    const uint32_t g11 = gf_pow10(2U, 1023U / 11U);
    if (gf_pow10(g11, 11U) != 1U || g11 == 1U) {
        fprintf(stderr, "ERROR: internal g11 check failed\n");
        return 1;
    }

    /* Partition F_2^10 (0..1023) into canonical C_11 : C_10 orbits in increasing min-element order */
    uint8_t vis[1024] = {0};
    uint32_t orb_pts[32][128];
    uint32_t orb_len[32] = {0};
    uint32_t n_orbs = 0;
    for (uint32_t x = 0; x < 1024U; x++) {
        if (vis[x]) continue;
        uint32_t q[128], qs = 0, qe = 0;
        q[qe++] = x;
        vis[x] = 1;
        while (qs < qe) {
            uint32_t u = q[qs++];
            orb_pts[n_orbs][orb_len[n_orbs]++] = u;
            uint32_t v1 = gf_mul10(u, g11);
            uint32_t v2 = gf_mul10(u, u);
            if (!vis[v1]) { vis[v1] = 1; q[qe++] = v1; }
            if (!vis[v2]) { vis[v2] = 1; q[qe++] = v2; }
        }
        qsort(orb_pts[n_orbs], orb_len[n_orbs], sizeof(uint32_t), cmp_u32);
        n_orbs++;
    }

    uint32_t p0_orbs[32], p1_orbs[32];
    int n_p0 = parse_u32_list(p0_spec, p0_orbs, 32);
    int n_p1 = parse_u32_list(p1_spec, p1_orbs, 32);
    if (n_p0 < 0 || n_p1 < 0) {
        fprintf(stderr, "ERROR: invalid orbit list\n");
        return 2;
    }

    uint8_t inP[2048] = {0};
    uint8_t hmap[2048] = {0};
    uint32_t P_pts[2048];
    uint32_t nP = 0;

    for (int i = 0; i < n_p0; i++) {
        uint32_t oi = p0_orbs[i];
        if (oi >= n_orbs) { fprintf(stderr, "ERROR: p0 orbit %u out of range\n", oi); return 2; }
        uint8_t hb = (uint8_t)((h0_mask >> (uint32_t)i) & 1U);
        for (uint32_t t = 0; t < orb_len[oi]; t++) {
            uint32_t pt = orb_pts[oi][t];
            if (inP[pt]) { fprintf(stderr, "ERROR: duplicate point %u\n", pt); return 2; }
            inP[pt] = 1;
            hmap[pt] = hb;
            P_pts[nP++] = pt;
        }
    }
    for (int i = 0; i < n_p1; i++) {
        uint32_t oi = p1_orbs[i];
        if (oi >= n_orbs) { fprintf(stderr, "ERROR: p1 orbit %u out of range\n", oi); return 2; }
        uint8_t hb = (uint8_t)((h1_mask >> (uint32_t)i) & 1U);
        for (uint32_t t = 0; t < orb_len[oi]; t++) {
            uint32_t pt = orb_pts[oi][t] | 1024U;
            if (inP[pt]) { fprintf(stderr, "ERROR: duplicate point %u\n", pt); return 2; }
            inP[pt] = 1;
            hmap[pt] = hb;
            P_pts[nP++] = pt;
        }
    }
    qsort(P_pts, nP, sizeof(uint32_t), cmp_u32);

    if (s == 1 && !inP[0]) {
        fprintf(stderr, "ERROR: s=1 requires fixed point 0 in P\n");
        return 2;
    }

    int full = check_rm_full_rank(L, r, P_pts, nP);
    if (full != 1) {
        fprintf(stderr, "ERROR: P (|P|=%u) is NOT full rank in RM(%d,%d)\n", nP, r, L);
        return 1;
    }

    /* Find lexicographically first 8-point 3-flat F subset P (containing 0 when 0 in P) */
    uint32_t F_pts[8];
    int foundF = 0;
    if (inP[0]) {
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
    if (!foundF) {
        fprintf(stderr, "ERROR: no 3-flat found in P\n");
        return 1;
    }
    qsort(F_pts, 8U, sizeof(uint32_t), cmp_u32);

    uint32_t dimA = 0, dimB = 0;
    for (uint32_t m = 0; m < size; m++) {
        int pc = __builtin_popcount(m);
        if (pc <= r) dimA++;
        if (pc <= 2) dimB++;
    }
    uint32_t k = nP + (uint32_t)s;
    uint32_t n = N_parent - k;
    uint32_t r_chk = dimA + dimB - k;
    int target_d = 8 - s;

    FILE *fp = fopen(out_path, "wb");
    if (!fp) { fprintf(stderr, "ERROR: cannot write %s: %s\n", out_path, strerror(errno)); return 1; }
    fprintf(fp, "{\n");
    fprintf(fp, "  \"schema\": \"msd_phase7_uuv_rm2_design_v1\",\n");
    fprintf(fp, "  \"L\": %d,\n", L);
    fprintf(fp, "  \"r\": %d,\n", r);
    fprintf(fp, "  \"s\": %d,\n", s);
    fprintf(fp, "  \"symmetry\": \"hyperplane_C11_semidirect_C10\",\n");
    fprintf(fp, "  \"aut_field_bits\": 10,\n");
    fprintf(fp, "  \"gf_poly\": 1033,\n");
    fprintf(fp, "  \"aut_mul_g\": %u,\n", g11);
    fprintf(fp, "  \"aut_frobenius\": 1,\n");
    fprintf(fp, "  \"p0_orbs\": [%s],\n", p0_spec);
    fprintf(fp, "  \"p1_orbs\": [%s],\n", p1_spec);
    fprintf(fp, "  \"h0_mask\": %u,\n", h0_mask);
    fprintf(fp, "  \"h1_mask\": %u,\n", h1_mask);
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
    if (s == 1) fprintf(fp, "0");
    fprintf(fp, "],\n");
    fprintf(fp, "  \"witness_3flat_F\": [");
    for (uint32_t i = 0; i < 8U; i++) fprintf(fp, "%s%u", i ? "," : "", F_pts[i]);
    fprintf(fp, "]\n");
    fprintf(fp, "}\n");
    fclose(fp);
    printf("Generated %s: [[%u, %u, <=%d]] r_chk=%u (hyper10 C11:C10 h0=%u h1=%u s=%d)\n",
           out_path, n, k, target_d, r_chk, h0_mask, h1_mask, s);
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 8 && strcmp(argv[1], "hyper10_c110") == 0) {
        return gen_hyper10_c110(argv[2], argv[3],
                                (uint32_t)strtoul(argv[4], NULL, 10),
                                (uint32_t)strtoul(argv[5], NULL, 10),
                                atoi(argv[6]), argv[7]);
    }
    fprintf(stderr, "Usage:\n  %s hyper10_c110 <p0_orbs> <p1_orbs> <h0_mask> <h1_mask> <s:0|1> <out.json>\n",
            argv[0]);
    return 2;
}
