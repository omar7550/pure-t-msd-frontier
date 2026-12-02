/*
 * msd_phase4_engine.c -- Bitpacked C11 search, canonical parent/puncture builder,
 * exact moment & rank certifier, and raw-matrix witness checker for Phase 4
 * distance-3 pure-T four-block magic-state factories (L in 4..13).
 *
 * Subcommands:
 *   search L FLATS EXTRA SEED TRIALS ZSAMPLES OUT_JSON
 *   build  DESIGN_JSON [--cols-out PATH] [--triples full|stratified] [--threads 1..3]
 *          [--witness i,j,l] [--rows-out PATH]
 *
 * Build:
 *   cc -std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined \
 *      -fno-sanitize-recover=all -pthread -o msd_phase4_engine msd_phase4_engine.c
 */
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_L 13
#define MAX_M (1u << MAX_L)       /* 8192 */
#define MAX_WM (MAX_M / 64u)      /* 128 */
#define MAX_D (1 + MAX_L + (MAX_L * (MAX_L - 1)) / 2) /* 92 */
#define MAX_U 256                 /* >= 2 * max wz (160) */

/* ---------------------------------------------------------------- utilities */

static void die(const char *msg) {
    fprintf(stderr, "error: %s\n", msg);
    exit(2);
}

static void *xcalloc(size_t count, size_t size) {
    if (count == 0) {
        count = 1;
    }
    if (size != 0 && count > SIZE_MAX / size) {
        die("allocation overflow");
    }
    void *p = calloc(count, size);
    if (p == NULL) {
        die("out of memory");
    }
    return p;
}

static void *xrealloc(void *ptr, size_t count, size_t size) {
    if (count == 0) {
        count = 1;
    }
    if (size != 0 && count > SIZE_MAX / size) {
        die("allocation overflow");
    }
    void *p = realloc(ptr, count * size);
    if (p == NULL) {
        die("out of memory");
    }
    return p;
}

static long long parse_ll(const char *tok, long long lo, long long hi, const char *what) {
    char *end = NULL;
    errno = 0;
    long long v = strtoll(tok, &end, 10);
    if (errno != 0 || end == tok || *end != '\0' || v < lo || v > hi) {
        fprintf(stderr, "error: bad %s: '%s'\n", what, tok);
        exit(2);
    }
    return v;
}

static double now_sec(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return 0.0;
    }
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

/* xoshiro256** deterministic PRNG seeded via splitmix64 */
typedef struct {
    uint64_t s[4];
} rng_t;

static uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ull);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
    return z ^ (z >> 31);
}

static void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed;
    for (int i = 0; i < 4; i++) {
        r->s[i] = splitmix64(&x);
    }
}

static inline uint64_t rotl64(uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t rng_next(rng_t *r) {
    uint64_t result = rotl64(r->s[1] * 5ull, 7) * 9ull;
    uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0];
    r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2];
    r->s[0] ^= r->s[3];
    r->s[2] ^= t;
    r->s[3] = rotl64(r->s[3], 45);
    return result;
}

static inline uint32_t rng_range(rng_t *r, uint32_t bound) {
    if (bound <= 1) {
        return 0;
    }
    uint64_t threshold = (0ull - (uint64_t)bound) % (uint64_t)bound;
    for (;;) {
        uint64_t x = rng_next(r);
        if (x >= threshold) {
            return (uint32_t)(x % (uint64_t)bound);
        }
    }
}

/* ---------------------------------------------------------------- SHA-256 */

typedef struct {
    uint32_t state[8];
    uint64_t count;
    uint8_t buf[64];
} sha256_ctx_t;

static const uint32_t SHA256_K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static inline uint32_t rotr32(uint32_t x, int n) {
    return (x >> n) | (x << (32 - n));
}

static void sha256_transform(sha256_ctx_t *ctx, const uint8_t block[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) {
        w[i] = ((uint32_t)block[4 * i] << 24) | ((uint32_t)block[4 * i + 1] << 16) |
               ((uint32_t)block[4 * i + 2] << 8) | (uint32_t)block[4 * i + 3];
    }
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = ctx->state[0], b = ctx->state[1], c = ctx->state[2], d = ctx->state[3];
    uint32_t e = ctx->state[4], f = ctx->state[5], g = ctx->state[6], h = ctx->state[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + SHA256_K[i] + w[i];
        uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h = g;
        g = f;
        f = e;
        e = d + t1;
        d = c;
        c = b;
        b = a;
        a = t1 + t2;
    }
    ctx->state[0] += a;
    ctx->state[1] += b;
    ctx->state[2] += c;
    ctx->state[3] += d;
    ctx->state[4] += e;
    ctx->state[5] += f;
    ctx->state[6] += g;
    ctx->state[7] += h;
}

static void sha256_init(sha256_ctx_t *ctx) {
    ctx->state[0] = 0x6a09e667u;
    ctx->state[1] = 0xbb67ae85u;
    ctx->state[2] = 0x3c6ef372u;
    ctx->state[3] = 0xa54ff53au;
    ctx->state[4] = 0x510e527fu;
    ctx->state[5] = 0x9b05688cu;
    ctx->state[6] = 0x1f83d9abu;
    ctx->state[7] = 0x5be0cd19u;
    ctx->count = 0;
}

static void sha256_update(sha256_ctx_t *ctx, const void *data, size_t len) {
    const uint8_t *p = data;
    size_t idx = (size_t)(ctx->count & 63u);
    ctx->count += len;
    if (idx > 0 && idx + len >= 64) {
        memcpy(ctx->buf + idx, p, 64 - idx);
        sha256_transform(ctx, ctx->buf);
        p += 64 - idx;
        len -= 64 - idx;
        idx = 0;
    }
    while (len >= 64) {
        sha256_transform(ctx, p);
        p += 64;
        len -= 64;
    }
    if (len > 0) {
        memcpy(ctx->buf + idx, p, len);
    }
}

static void sha256_final_hex(sha256_ctx_t *ctx, char out_hex[65]) {
    uint64_t total_bits = ctx->count * 8ull;
    uint8_t pad = 0x80u;
    sha256_update(ctx, &pad, 1);
    uint8_t zero = 0;
    while ((ctx->count & 63u) != 56u) {
        sha256_update(ctx, &zero, 1);
    }
    uint8_t len_be[8];
    for (int i = 0; i < 8; i++) {
        len_be[i] = (uint8_t)(total_bits >> (56 - 8 * i));
    }
    sha256_update(ctx, len_be, 8);
    static const char HEX[] = "0123456789abcdef";
    for (int i = 0; i < 8; i++) {
        for (int j = 7; j >= 0; j--) {
            out_hex[i * 8 + (7 - j)] = HEX[(ctx->state[i] >> (4 * j)) & 0xFu];
        }
    }
    out_hex[64] = '\0';
}

/* ---------------------------------------------------------------- bit-vector helpers */

static inline int bit_get(const uint64_t *v, size_t pos) {
    return (int)((v[pos >> 6] >> (pos & 63u)) & 1ull);
}

static inline void bit_set(uint64_t *v, size_t pos) {
    v[pos >> 6] |= 1ull << (pos & 63u);
}

static inline void bit_xor(uint64_t *v, size_t pos) {
    v[pos >> 6] ^= 1ull << (pos & 63u);
}

static inline void vec_xor(uint64_t *dst, const uint64_t *src, size_t nw) {
    for (size_t w = 0; w < nw; w++) {
        dst[w] ^= src[w];
    }
}

static inline int vec_and_parity(const uint64_t *a, const uint64_t *b, size_t nw) {
    uint64_t acc = 0;
    for (size_t w = 0; w < nw; w++) {
        acc ^= (a[w] & b[w]);
    }
    return __builtin_parityll(acc);
}

static inline int vec_weight_parity(const uint64_t *a, size_t nw) {
    uint64_t acc = 0;
    for (size_t w = 0; w < nw; w++) {
        acc ^= a[w];
    }
    return __builtin_parityll(acc);
}

static inline int vec_highest_bit(const uint64_t *v, size_t nw) {
    for (size_t w = nw; w > 0; w--) {
        uint64_t x = v[w - 1];
        if (x != 0) {
            return (int)((w - 1) * 64 + (63 - (size_t)__builtin_clzll(x)));
        }
    }
    return -1;
}

static size_t gf2_rank_u32(const uint32_t *vecs, size_t count) {
    uint32_t basis[32];
    memset(basis, 0, sizeof(basis));
    size_t rank = 0;
    for (size_t i = 0; i < count; i++) {
        uint32_t v = vecs[i];
        while (v != 0) {
            int top = 31 - __builtin_clz(v);
            if (basis[top] != 0) {
                v ^= basis[top];
            } else {
                basis[top] = v;
                rank++;
                break;
            }
        }
    }
    return rank;
}

/* Exact GF(2) rank of `nrows` bit-vectors each `nw` uint64 words wide (does not mutate input). */
static size_t gf2_rank_rows(const uint64_t *rows, size_t nrows, size_t nbits) {
    size_t nw = (nbits + 63) / 64;
    int *piv_idx = xcalloc(nbits, sizeof(int));
    for (size_t c = 0; c < nbits; c++) {
        piv_idx[c] = -1;
    }
    uint64_t *basis = xcalloc(nrows * nw, sizeof(uint64_t));
    uint64_t *tmp = xcalloc(nw, sizeof(uint64_t));
    size_t rank = 0;
    for (size_t r = 0; r < nrows; r++) {
        memcpy(tmp, &rows[r * nw], nw * sizeof(uint64_t));
        for (;;) {
            int top = vec_highest_bit(tmp, nw);
            if (top < 0) {
                break;
            }
            int pi = piv_idx[top];
            if (pi >= 0) {
                vec_xor(tmp, &basis[(size_t)pi * nw], nw);
            } else {
                piv_idx[top] = (int)rank;
                memcpy(&basis[rank * nw], tmp, nw * sizeof(uint64_t));
                rank++;
                break;
            }
        }
    }
    free(tmp);
    free(basis);
    free(piv_idx);
    return rank;
}

/* ---------------------------------------------------------------- four-block geometry */

typedef struct {
    int L;
    size_t nflats;
    uint32_t flats[256][5];
    size_t M;
    uint32_t pts[MAX_M];
    int pt_to_idx[MAX_M]; /* -1 if removed */
    size_t D;
    size_t wm;            /* (M + 63) / 64 */
    uint64_t *quad;       /* D * wm */
    size_t quad_rank;
    int piv_col[MAX_D];   /* pivot column in 0..M-1 for each RREF row of quad */
    uint64_t *piv_row;    /* quad_rank * wm */
    int col_is_piv[MAX_M];
    int col_to_piv_row[MAX_M];
    uint64_t piv_mask[MAX_WM];
} fb_geom_t;

static void fb_init_geom(fb_geom_t *g, int L, size_t nflats, const uint32_t (*flats)[5]) {
    if (L < 4 || L > MAX_L) {
        die("L must be in 4..13");
    }
    if (nflats > 256) {
        die("too many flats");
    }
    memset(g, 0, sizeof(*g));
    g->L = L;
    g->nflats = nflats;
    size_t V = (size_t)1 << L;
    uint8_t gone[MAX_M];
    memset(gone, 0, V);

    for (size_t f = 0; f < nflats; f++) {
        for (int t = 0; t < 5; t++) {
            if (flats[f][t] >= V) {
                die("flat entry out of range");
            }
            g->flats[f][t] = flats[f][t];
        }
        uint32_t dirs[4] = {flats[f][1], flats[f][2], flats[f][3], flats[f][4]};
        if (gf2_rank_u32(dirs, 4) != 4) {
            die("flat directions are not 4-dimensional");
        }
        uint32_t fpts[16];
        fpts[0] = flats[f][0];
        size_t cnt = 1;
        for (int d = 0; d < 4; d++) {
            for (size_t t = 0; t < cnt; t++) {
                fpts[cnt + t] = fpts[t] ^ dirs[d];
            }
            cnt *= 2;
        }
        for (size_t t = 0; t < 16; t++) {
            if (gone[fpts[t]]) {
                die("removed flats overlap");
            }
            gone[fpts[t]] = 1;
        }
    }

    size_t m = 0;
    for (size_t p = 0; p < V; p++) {
        if (!gone[p]) {
            g->pts[m] = (uint32_t)p;
            g->pt_to_idx[p] = (int)m;
            m++;
        } else {
            g->pt_to_idx[p] = -1;
        }
    }
    g->M = m;
    g->wm = (m + 63) / 64;
    g->D = (size_t)(1 + L + (L * (L - 1)) / 2);
    g->quad = xcalloc(g->D * g->wm, sizeof(uint64_t));

    /* quad[0] = 1 */
    for (size_t i = 0; i < m; i++) {
        bit_set(&g->quad[0], i);
    }
    /* quad[1..L] = x_0..x_{L-1} */
    for (int t = 0; t < L; t++) {
        uint64_t *row = &g->quad[(size_t)(1 + t) * g->wm];
        for (size_t i = 0; i < m; i++) {
            if ((g->pts[i] >> t) & 1u) {
                bit_set(row, i);
            }
        }
    }
    /* quad[L+1..D-1] = x_a & x_b, a < b */
    size_t idx = (size_t)(1 + L);
    for (int a = 0; a < L; a++) {
        const uint64_t *ra = &g->quad[(size_t)(1 + a) * g->wm];
        for (int b = a + 1; b < L; b++) {
            const uint64_t *rb = &g->quad[(size_t)(1 + b) * g->wm];
            uint64_t *dst = &g->quad[idx * g->wm];
            for (size_t w = 0; w < g->wm; w++) {
                dst[w] = ra[w] & rb[w];
            }
            idx++;
        }
    }

    /* RREF of quad with highest-bit pivots (matches four_block_parent exactly). */
    g->piv_row = xcalloc(g->D * g->wm, sizeof(uint64_t));
    for (size_t i = 0; i < m; i++) {
        g->col_is_piv[i] = 0;
        g->col_to_piv_row[i] = -1;
    }
    uint64_t *vec = xcalloc(g->wm, sizeof(uint64_t));
    size_t pr = 0;
    for (size_t r = 0; r < g->D; r++) {
        memcpy(vec, &g->quad[r * g->wm], g->wm * sizeof(uint64_t));
        for (size_t p = 0; p < pr; p++) {
            if (bit_get(vec, (size_t)g->piv_col[p])) {
                vec_xor(vec, &g->piv_row[p * g->wm], g->wm);
            }
        }
        int col = vec_highest_bit(vec, g->wm);
        if (col >= 0) {
            for (size_t p = 0; p < pr; p++) {
                if (bit_get(&g->piv_row[p * g->wm], (size_t)col)) {
                    vec_xor(&g->piv_row[p * g->wm], vec, g->wm);
                }
            }
            g->piv_col[pr] = col;
            g->col_is_piv[col] = 1;
            g->col_to_piv_row[col] = (int)pr;
            bit_set(g->piv_mask, (size_t)col);
            memcpy(&g->piv_row[pr * g->wm], vec, g->wm * sizeof(uint64_t));
            pr++;
        }
    }
    free(vec);
    g->quad_rank = pr;
}

static void fb_free_geom(fb_geom_t *g) {
    free(g->quad);
    free(g->piv_row);
}

/* Sample a uniformly random h in F = Q_S^perp in O(D * wm) bit operations. */
static void fb_sample_h(const fb_geom_t *g, rng_t *rng, uint64_t *h) {
    size_t wm = g->wm;
    for (size_t w = 0; w < wm; w++) {
        h[w] = rng_next(rng);
    }
    /* Clear padding bits beyond M - 1 */
    if ((g->M & 63u) != 0) {
        h[wm - 1] &= (1ull << (g->M & 63u)) - 1ull;
    }
    /* Clear pivot bits; non-pivot bits are free i.i.d. uniform bits */
    for (size_t w = 0; w < wm; w++) {
        h[w] &= ~g->piv_mask[w];
    }
    /* Determine each pivot bit so <h, piv_row[p]> = 0 */
    for (size_t p = 0; p < g->quad_rank; p++) {
        if (vec_and_parity(h, &g->piv_row[p * wm], wm)) {
            bit_set(h, (size_t)g->piv_col[p]);
        }
    }
}

/* ---------------------------------------------------------------- SEARCH subcommand */

/* 2L-bit Phi image rank <= 1 test */
static inline int rank_le_one(uint32_t m, int L, uint32_t maskL) {
    uint32_t u1 = m & maskL;
    uint32_t u2 = m >> L;
    return (u1 == 0u || u2 == 0u || u1 == u2);
}

/* Build orthogonal parity-check lookup tables syn_lo[1<<L], syn_hi[1<<L] for an L-dim subspace of F_2^{2L}.
 * coset_id(v) = syn_lo[v & maskL] ^ syn_hi[v >> L] is 0 iff v is in span(basis[0..L-1]). */
static int build_coset_tables(const uint32_t *basis, int L, uint16_t *syn_lo, uint16_t *syn_hi) {
    uint32_t rref[MAX_L];
    int pbit[MAX_L];
    int is_piv[2 * MAX_L];
    memset(is_piv, 0, sizeof(is_piv));
    int dim = 0;

    for (int i = 0; i < L; i++) {
        uint32_t v = basis[i];
        for (int p = 0; p < dim; p++) {
            if ((v >> pbit[p]) & 1u) {
                v ^= rref[p];
            }
        }
        if (v == 0u) {
            return 0; /* rank < L */
        }
        int col = __builtin_ctz(v);
        for (int p = 0; p < dim; p++) {
            if ((rref[p] >> col) & 1u) {
                rref[p] ^= v;
            }
        }
        rref[dim] = v;
        pbit[dim] = col;
        is_piv[col] = 1;
        dim++;
    }

    /* Parity-check matrix H (L rows of 2L bits): for each non-pivot bit f, row is (1<<f) ^ sum_{p: rref[p][f]=1} (1<<pbit[p]) */
    uint32_t chk[MAX_L];
    int nr = 0;
    for (int f = 0; f < 2 * L; f++) {
        if (is_piv[f]) {
            continue;
        }
        uint32_t row = 1u << f;
        for (int p = 0; p < L; p++) {
            if ((rref[p] >> f) & 1u) {
                row |= 1u << pbit[p];
            }
        }
        chk[nr++] = row;
    }

    /* Column signatures of H: col_sig[bit] is the L-bit syndrome of unit vector e_bit */
    uint16_t col_sig[2 * MAX_L];
    for (int b = 0; b < 2 * L; b++) {
        uint16_t s = 0;
        for (int r = 0; r < L; r++) {
            if ((chk[r] >> b) & 1u) {
                s |= (uint16_t)(1u << r);
            }
        }
        col_sig[b] = s;
    }

    size_t sz = (size_t)1 << L;
    syn_lo[0] = 0;
    syn_hi[0] = 0;
    for (size_t v = 1; v < sz; v++) {
        int lsb = __builtin_ctz((unsigned)v);
        size_t prev = v & (v - 1);
        syn_lo[v] = (uint16_t)(syn_lo[prev] ^ col_sig[lsb]);
        syn_hi[v] = (uint16_t)(syn_hi[prev] ^ col_sig[L + lsb]);
    }
    return 1;
}

typedef struct {
    uint64_t w[2]; /* up to 128 bits, covers D <= 92 */
} comb128_t;

static inline void comb_xor(comb128_t *dst, const comb128_t *src) {
    dst->w[0] ^= src->w[0];
    dst->w[1] ^= src->w[1];
}

static inline int comb_get(const comb128_t *c, size_t bit) {
    return (int)((c->w[bit >> 6] >> (bit & 63u)) & 1ull);
}

static inline void comb_set(comb128_t *c, size_t bit) {
    c->w[bit >> 6] |= 1ull << (bit & 63u);
}

static inline int comb_and_parity(const comb128_t *a, const comb128_t *b) {
    return __builtin_parityll((a->w[0] & b->w[0]) ^ (a->w[1] & b->w[1]));
}

/* Sample a weight-wz codeword of F = Q_S^perp with a = 1 (rank(Q_S|_supp) == wz - 1). */
static void sample_codeword_support(const fb_geom_t *g, size_t wz, rng_t *rng, uint32_t *zidx_out) {
    size_t D = g->D;
    size_t u = 2 * wz;
    if (u > g->M) {
        u = g->M;
    }
    if (u > MAX_U) {
        die("u exceeds MAX_U");
    }
    size_t nw_u = (u + 63) / 64; /* <= 4 */
    uint32_t perm[MAX_M];
    for (size_t i = 0; i < g->M; i++) {
        perm[i] = (uint32_t)i;
    }

    for (;;) {
        /* Random subset U of size u */
        for (size_t i = 0; i < u; i++) {
            size_t j = i + rng_range(rng, (uint32_t)(g->M - i));
            uint32_t tmp = perm[i];
            perm[i] = perm[j];
            perm[j] = tmp;
        }
        /* Build restricted matrix R (D rows of u bits) and find kernel basis of R */
        uint64_t rref[MAX_D][4];
        int pcol[MAX_D];
        int is_p[MAX_U];
        memset(is_p, 0, sizeof(is_p));
        size_t rk = 0;
        for (size_t m = 0; m < D; m++) {
            uint64_t row[4] = {0, 0, 0, 0};
            const uint64_t *qm = &g->quad[m * g->wm];
            for (size_t t = 0; t < u; t++) {
                if (bit_get(qm, perm[t])) {
                    row[t >> 6] |= 1ull << (t & 63u);
                }
            }
            for (size_t p = 0; p < rk; p++) {
                int c = pcol[p];
                if ((row[c >> 6] >> (c & 63u)) & 1ull) {
                    for (size_t w = 0; w < nw_u; w++) {
                        row[w] ^= rref[p][w];
                    }
                }
            }
            int col = -1;
            for (size_t w = 0; w < nw_u; w++) {
                if (row[w] != 0) {
                    col = (int)(w * 64 + (size_t)__builtin_ctzll(row[w]));
                    break;
                }
            }
            if (col >= 0) {
                for (size_t p = 0; p < rk; p++) {
                    if ((rref[p][col >> 6] >> (col & 63u)) & 1ull) {
                        for (size_t w = 0; w < nw_u; w++) {
                            rref[p][w] ^= row[w];
                        }
                    }
                }
                for (size_t w = 0; w < nw_u; w++) {
                    rref[rk][w] = row[w];
                }
                pcol[rk] = col;
                is_p[col] = 1;
                rk++;
            }
        }
        size_t kdim = u - rk;
        if (kdim == 0) {
            continue;
        }
        uint64_t kbasis[MAX_U][4];
        size_t kb = 0;
        for (size_t f = 0; f < u; f++) {
            if (is_p[f]) {
                continue;
            }
            uint64_t v[4] = {0, 0, 0, 0};
            v[f >> 6] |= 1ull << (f & 63u);
            for (size_t p = 0; p < rk; p++) {
                if ((rref[p][f >> 6] >> (f & 63u)) & 1ull) {
                    int c = pcol[p];
                    v[c >> 6] |= 1ull << (c & 63u);
                }
            }
            for (size_t w = 0; w < nw_u; w++) {
                kbasis[kb][w] = v[w];
            }
            kb++;
        }

        /* Draw up to 256 random combinations looking for weight == wz with a == 1 */
        for (int attempt = 0; attempt < 256; attempt++) {
            uint64_t c[4] = {0, 0, 0, 0};
            for (size_t b = 0; b < kb; b++) {
                if (rng_next(rng) & 1ull) {
                    for (size_t w = 0; w < nw_u; w++) {
                        c[w] ^= kbasis[b][w];
                    }
                }
            }
            size_t wt = 0;
            for (size_t w = 0; w < nw_u; w++) {
                wt += (size_t)__builtin_popcountll(c[w]);
            }
            if (wt != wz) {
                continue;
            }
            /* Extract sorted zidx */
            size_t cnt = 0;
            for (size_t t = 0; t < u; t++) {
                if ((c[t >> 6] >> (t & 63u)) & 1ull) {
                    zidx_out[cnt++] = perm[t];
                }
            }
            /* Insertion sort zidx_out */
            for (size_t a = 1; a < wz; a++) {
                uint32_t key = zidx_out[a];
                size_t b = a;
                while (b > 0 && zidx_out[b - 1] > key) {
                    zidx_out[b] = zidx_out[b - 1];
                    b--;
                }
                zidx_out[b] = key;
            }
            /* Check rank(Q_S |_{zidx}) == wz - 1 */
            uint64_t zrows[MAX_D][2];
            for (size_t m = 0; m < D; m++) {
                zrows[m][0] = 0;
                zrows[m][1] = 0;
                const uint64_t *qm = &g->quad[m * g->wm];
                for (size_t t = 0; t < wz; t++) {
                    if (bit_get(qm, zidx_out[t])) {
                        zrows[m][t >> 6] |= 1ull << (t & 63u);
                    }
                }
            }
            /* Rank of D rows of wz bits */
            uint64_t zb[MAX_D][2];
            int zp[MAX_D];
            size_t zrk = 0;
            for (size_t m = 0; m < D; m++) {
                uint64_t r0 = zrows[m][0], r1 = zrows[m][1];
                for (size_t p = 0; p < zrk; p++) {
                    int bit = zp[p];
                    if (((bit < 64 ? r0 >> bit : r1 >> (bit - 64)) & 1ull) != 0) {
                        r0 ^= zb[p][0];
                        r1 ^= zb[p][1];
                    }
                }
                int top = -1;
                if (r1 != 0) {
                    top = 64 + (63 - __builtin_clzll(r1));
                } else if (r0 != 0) {
                    top = 63 - __builtin_clzll(r0);
                }
                if (top >= 0) {
                    zb[zrk][0] = r0;
                    zb[zrk][1] = r1;
                    zp[zrk] = top;
                    zrk++;
                }
            }
            if (zrk == wz - 1) {
                return;
            }
        }
    }
}

/* Random pairwise disjoint 4-flats in F_2^L */
static void sample_random_flats(int L, size_t nflats, rng_t *rng, uint32_t (*flats_out)[5]) {
    size_t V = (size_t)1 << L;
    uint8_t gone[MAX_M];
    memset(gone, 0, V);
    size_t got = 0;
    while (got < nflats) {
        uint32_t dirs[4];
        for (int d = 0; d < 4; d++) {
            dirs[d] = 1u + rng_range(rng, (uint32_t)(V - 1));
        }
        if (gf2_rank_u32(dirs, 4) != 4) {
            continue;
        }
        uint32_t offset = rng_range(rng, (uint32_t)V);
        uint32_t fpts[16];
        fpts[0] = offset;
        size_t cnt = 1;
        for (int d = 0; d < 4; d++) {
            for (size_t t = 0; t < cnt; t++) {
                fpts[cnt + t] = fpts[t] ^ dirs[d];
            }
            cnt *= 2;
        }
        int ok = 1;
        uint32_t minp = fpts[0];
        for (size_t t = 0; t < 16; t++) {
            if (gone[fpts[t]]) {
                ok = 0;
                break;
            }
            if (fpts[t] < minp) {
                minp = fpts[t];
            }
        }
        if (!ok) {
            continue;
        }
        for (size_t t = 0; t < 16; t++) {
            gone[fpts[t]] = 1;
        }
        flats_out[got][0] = minp;
        for (int d = 0; d < 4; d++) {
            flats_out[got][1 + d] = dirs[d];
        }
        got++;
    }
}

static void write_design_json(const char *path, const fb_geom_t *g,
                              const uint32_t *zpts, size_t zlen,
                              const uint32_t *zsup, size_t zsuplen,
                              const uint64_t *h1, const uint64_t *h2,
                              int extra, uint64_t seed, size_t zi, uint64_t trial) {
    FILE *f = fopen(path, "wb");
    if (f == NULL) {
        die("cannot open output design json");
    }
    fprintf(f, "{\n");
    fprintf(f, " \"L\": %d,\n", g->L);
    fprintf(f, " \"removed_flats\": [");
    for (size_t i = 0; i < g->nflats; i++) {
        fprintf(f, "%s[%" PRIu32 ", %" PRIu32 ", %" PRIu32 ", %" PRIu32 ", %" PRIu32 "]",
                i ? ", " : "", g->flats[i][0], g->flats[i][1], g->flats[i][2], g->flats[i][3], g->flats[i][4]);
    }
    fprintf(f, "],\n");

    fprintf(f, " \"Z\": [");
    for (size_t i = 0; i < zlen; i++) {
        fprintf(f, "%s%" PRIu32, i ? ", " : "", zpts[i]);
    }
    fprintf(f, "],\n");

    fprintf(f, " \"z_support\": [");
    for (size_t i = 0; i < zsuplen; i++) {
        fprintf(f, "%s%" PRIu32, i ? ", " : "", zsup[i]);
    }
    fprintf(f, "],\n");

    fprintf(f, " \"extra_points\": [");
    int first = 1;
    for (size_t i = 0; i < zlen; i++) {
        int in_sup = 0;
        for (size_t j = 0; j < zsuplen; j++) {
            if (zpts[i] == zsup[j]) {
                in_sup = 1;
                break;
            }
        }
        if (!in_sup) {
            fprintf(f, "%s%" PRIu32, first ? "" : ", ", zpts[i]);
            first = 0;
        }
    }
    fprintf(f, "],\n");

    fprintf(f, " \"h1_points\": [");
    first = 1;
    for (size_t i = 0; i < g->M; i++) {
        if (bit_get(h1, i)) {
            fprintf(f, "%s%" PRIu32, first ? "" : ", ", g->pts[i]);
            first = 0;
        }
    }
    fprintf(f, "],\n");

    fprintf(f, " \"h2_points\": [");
    first = 1;
    for (size_t i = 0; i < g->M; i++) {
        if (bit_get(h2, i)) {
            fprintf(f, "%s%" PRIu32, first ? "" : ", ", g->pts[i]);
            first = 0;
        }
    }
    fprintf(f, "],\n");

    /* J = [b(p)*M + i(p) for p in S \ Z] */
    uint8_t in_z[MAX_M];
    memset(in_z, 0, sizeof(in_z));
    for (size_t i = 0; i < zlen; i++) {
        in_z[zpts[i]] = 1;
    }
    fprintf(f, " \"J\": [");
    first = 1;
    for (size_t i = 0; i < g->M; i++) {
        if (!in_z[g->pts[i]]) {
            uint32_t b = (uint32_t)bit_get(h1, i) + 2u * (uint32_t)bit_get(h2, i);
            size_t coord = (size_t)b * g->M + i;
            fprintf(f, "%s%zu", first ? "" : ", ", coord);
            first = 0;
        }
    }
    fprintf(f, "],\n");

    fprintf(f, " \"search\": {\"engine\": \"scripts/msd_phase4_engine.c\", \"seed\": %" PRIu64
               ", \"flats\": %zu, \"extra\": %d, \"z_sample\": %zu, \"trial\": %" PRIu64 "}\n",
            seed, g->nflats, extra, zi, trial);
    fprintf(f, "}\n");
    fclose(f);
}

static int cmd_search(int argc, char **argv) {
    if (argc != 8) {
        fprintf(stderr, "usage: search L FLATS EXTRA SEED TRIALS ZSAMPLES OUT_JSON\n");
        return 2;
    }
    int L = (int)parse_ll(argv[1], 6, MAX_L, "L");
    size_t nflats = (size_t)parse_ll(argv[2], 0, 256, "FLATS");
    int extra = (int)parse_ll(argv[3], 0, 1, "EXTRA");
    uint64_t seed = (uint64_t)parse_ll(argv[4], 0, LLONG_MAX, "SEED");
    uint64_t trials = (uint64_t)parse_ll(argv[5], 1, 1000000000LL, "TRIALS");
    size_t zsamples = (size_t)parse_ll(argv[6], 1, 100000, "ZSAMPLES");
    const char *out_path = argv[7];

    size_t zsize = (size_t)(2 + (L * (L - 1)) / 2);
    size_t wz = zsize - (size_t)extra;
    if ((wz & 1u) != 0) {
        die("codeword weight wz must be even; toggle EXTRA between 0 and 1");
    }

    rng_t rng;
    rng_seed(&rng, seed);

    uint32_t flats[256][5];
    if (nflats > 0) {
        sample_random_flats(L, nflats, &rng, flats);
    }
    fb_geom_t g;
    fb_init_geom(&g, L, nflats, flats);
    if (g.quad_rank != g.D) {
        die("quadratics are dependent on S; choose fewer flats or another seed");
    }

    size_t D = g.D;
    size_t wm = g.wm;
    uint32_t maskL = (1u << L) - 1u;
    size_t d0 = (size_t)(L + extra);
    size_t npairs = (wz * (wz - 1)) / 2;

    /* Precompute quad_x[m * L + i] = quad[m] & x_i */
    uint64_t *quad_x = xcalloc(D * (size_t)L * wm, sizeof(uint64_t));
    for (size_t m = 0; m < D; m++) {
        const uint64_t *qm = &g.quad[m * wm];
        for (int i = 0; i < L; i++) {
            const uint64_t *xi = &g.quad[(size_t)(1 + i) * wm];
            uint64_t *dst = &quad_x[(m * (size_t)L + (size_t)i) * wm];
            for (size_t w = 0; w < wm; w++) {
                dst[w] = qm[w] & xi[w];
            }
        }
    }

    /* Precompute quad_at_pt[pt_idx] as comb128_t (which quadratics are 1 at pt_idx) */
    comb128_t *quad_at_pt = xcalloc(g.M, sizeof(comb128_t));
    for (size_t i = 0; i < g.M; i++) {
        for (size_t m = 0; m < D; m++) {
            if (bit_get(&g.quad[m * wm], i)) {
                comb_set(&quad_at_pt[i], m);
            }
        }
    }

    uint64_t *k0_vec = xcalloc(d0 * wm, sizeof(uint64_t));
    uint64_t *k0_x = xcalloc(d0 * (size_t)L * wm, sizeof(uint64_t));
    comb128_t *pair_comb = xcalloc(npairs, sizeof(comb128_t));
    uint32_t *pair_u = xcalloc(npairs, sizeof(uint32_t));
    uint16_t *syn_lo = xcalloc((size_t)1 << L, sizeof(uint16_t));
    uint16_t *syn_hi = xcalloc((size_t)1 << L, sizeof(uint16_t));
    uint32_t *img = xcalloc((size_t)1 << (L + 1), sizeof(uint32_t));
    uint32_t *bad_combos = xcalloc((size_t)1 << (L + 1), sizeof(uint32_t));

    double t0 = now_sec();
    for (size_t zi = 0; zi < zsamples; zi++) {
        uint32_t zidx[MAX_D];
        sample_codeword_support(&g, wz, &rng, zidx);

        /* Solve Q_S |_{zidx}: basis of combinations and kernel (K_0) */
        uint64_t piv_vec[MAX_D][2];
        comb128_t piv_comb[MAX_D];
        int piv_top[MAX_D];
        size_t n_piv = 0;
        comb128_t k0_comb[MAX_L + 2];
        size_t n_ker = 0;

        for (size_t m = 0; m < D; m++) {
            uint64_t v0 = 0, v1 = 0;
            const uint64_t *qm = &g.quad[m * wm];
            for (size_t t = 0; t < wz; t++) {
                if (bit_get(qm, zidx[t])) {
                    if (t < 64) {
                        v0 |= 1ull << t;
                    } else {
                        v1 |= 1ull << (t - 64);
                    }
                }
            }
            comb128_t c = {{0, 0}};
            comb_set(&c, m);
            for (size_t p = 0; p < n_piv; p++) {
                int bit = piv_top[p];
                if (((bit < 64 ? v0 >> bit : v1 >> (bit - 64)) & 1ull) != 0) {
                    v0 ^= piv_vec[p][0];
                    v1 ^= piv_vec[p][1];
                    comb_xor(&c, &piv_comb[p]);
                }
            }
            int top = -1;
            if (v1 != 0) {
                top = 64 + (63 - __builtin_clzll(v1));
            } else if (v0 != 0) {
                top = 63 - __builtin_clzll(v0);
            }
            if (top >= 0) {
                piv_vec[n_piv][0] = v0;
                piv_vec[n_piv][1] = v1;
                piv_comb[n_piv] = c;
                piv_top[n_piv] = top;
                n_piv++;
            } else {
                k0_comb[n_ker++] = c;
            }
        }
        if (n_piv != wz - 1 || n_ker != d0) {
            continue;
        }

        /* Build k0_vec and k0_x */
        for (size_t t = 0; t < d0; t++) {
            uint64_t *dst = &k0_vec[t * wm];
            memset(dst, 0, wm * sizeof(uint64_t));
            for (size_t m = 0; m < D; m++) {
                if (comb_get(&k0_comb[t], m)) {
                    vec_xor(dst, &g.quad[m * wm], wm);
                }
            }
            for (int i = 0; i < L; i++) {
                const uint64_t *xi = &g.quad[(size_t)(1 + i) * wm];
                uint64_t *dx = &k0_x[(t * (size_t)L + (size_t)i) * wm];
                for (size_t w = 0; w < wm; w++) {
                    dx[w] = dst[w] & xi[w];
                }
            }
        }

        /* Solve pair_comb for all pairs a < b in 0..wz-1 */
        size_t pi = 0;
        for (size_t a = 0; a < wz; a++) {
            for (size_t b = a + 1; b < wz; b++) {
                uint64_t v0 = 0, v1 = 0;
                if (a < 64) v0 ^= 1ull << a; else v1 ^= 1ull << (a - 64);
                if (b < 64) v0 ^= 1ull << b; else v1 ^= 1ull << (b - 64);
                comb128_t c = {{0, 0}};
                for (size_t p = 0; p < n_piv; p++) {
                    int bit = piv_top[p];
                    if (((bit < 64 ? v0 >> bit : v1 >> (bit - 64)) & 1ull) != 0) {
                        v0 ^= piv_vec[p][0];
                        v1 ^= piv_vec[p][1];
                        comb_xor(&c, &piv_comb[p]);
                    }
                }
                if (v0 != 0 || v1 != 0) {
                    die("internal: pair target not in span of restricted quadratics");
                }
                pair_comb[pi] = c;
                pair_u[pi] = g.pts[zidx[a]] ^ g.pts[zidx[b]];
                pi++;
            }
        }

        /* Candidate extra points x outside zidx */
        uint8_t in_zidx[MAX_M];
        memset(in_zidx, 0, g.M);
        for (size_t t = 0; t < wz; t++) {
            in_zidx[zidx[t]] = 1;
        }
        uint32_t cand[MAX_M];
        uint32_t cand_vmask[MAX_M];
        size_t ncand = 0;
        if (extra == 1) {
            for (size_t i = 0; i < g.M; i++) {
                if (in_zidx[i]) {
                    continue;
                }
                uint32_t vm = 0;
                for (size_t t = 0; t < d0; t++) {
                    if (bit_get(&k0_vec[t * wm], i)) {
                        vm |= 1u << t;
                    }
                }
                if (vm != 0u) {
                    cand[ncand] = (uint32_t)i;
                    cand_vmask[ncand] = vm;
                    ncand++;
                }
            }
        }

        uint64_t h1[MAX_WM], h2[MAX_WM];
        uint32_t phik0[MAX_L + 2];
        uint32_t phi_quad[MAX_D];
        uint16_t c_quad[MAX_D];
        /* 12-byte chunk lookup table for fast coset evaluation of pair_comb (96 bits >= MAX_D=92) */
        uint16_t chunk_tbl[12][256];

        for (uint64_t tr = 0; tr < trials; tr++) {
            fb_sample_h(&g, &rng, h1);
            fb_sample_h(&g, &rng, h2);

            for (size_t t = 0; t < d0; t++) {
                uint32_t v = 0;
                for (int i = 0; i < L; i++) {
                    const uint64_t *qx = &k0_x[(t * (size_t)L + (size_t)i) * wm];
                    if (vec_and_parity(qx, h1, wm)) {
                        v |= 1u << i;
                    }
                    if (vec_and_parity(qx, h2, wm)) {
                        v |= 1u << (L + i);
                    }
                }
                phik0[t] = v;
            }

            if (extra == 0) {
                /* Check (0) and (i): no zero or rank-1 in span(phik0[0..L-1]) */
                size_t span_sz = (size_t)1 << L;
                img[0] = 0;
                int ok01 = 1;
                for (size_t c = 1; c < span_sz; c++) {
                    int lsb = __builtin_ctz((unsigned)c);
                    uint32_t val = img[c & (c - 1)] ^ phik0[lsb];
                    img[c] = val;
                    if (rank_le_one(val, L, maskL)) {
                        ok01 = 0;
                        break;
                    }
                }
                if (!ok01) {
                    continue;
                }
                if (!build_coset_tables(phik0, L, syn_lo, syn_hi)) {
                    continue;
                }
                /* Compute phi_quad and c_quad */
                for (size_t m = 0; m < D; m++) {
                    uint32_t v = 0;
                    for (int i = 0; i < L; i++) {
                        const uint64_t *qx = &quad_x[(m * (size_t)L + (size_t)i) * wm];
                        if (vec_and_parity(qx, h1, wm)) {
                            v |= 1u << i;
                        }
                        if (vec_and_parity(qx, h2, wm)) {
                            v |= 1u << (L + i);
                        }
                    }
                    phi_quad[m] = v;
                    c_quad[m] = (uint16_t)(syn_lo[v & maskL] ^ syn_hi[v >> L]);
                }
                /* Build byte-chunk XOR table for c_quad */
                size_t nbytes = (D + 7) / 8;
                for (size_t bi = 0; bi < nbytes; bi++) {
                    chunk_tbl[bi][0] = 0;
                    for (size_t mask = 1; mask < 256; mask++) {
                        int b = __builtin_ctz((unsigned)mask);
                        size_t m_idx = bi * 8 + (size_t)b;
                        uint16_t add = (m_idx < D) ? c_quad[m_idx] : 0u;
                        chunk_tbl[bi][mask] = (uint16_t)(chunk_tbl[bi][mask & (mask - 1)] ^ add);
                    }
                }
                /* Check condition (iii) on all pairs */
                int ok_pairs = 1;
                for (size_t p = 0; p < npairs; p++) {
                    uint64_t w0 = pair_comb[p].w[0];
                    uint64_t w1 = pair_comb[p].w[1];
                    uint16_t bc = 0;
                    for (size_t bi = 0; bi < nbytes; bi++) {
                        uint8_t byte_val = (bi < 8) ? (uint8_t)(w0 >> (8 * bi))
                                                    : (uint8_t)(w1 >> (8 * (bi - 8)));
                        bc ^= chunk_tbl[bi][byte_val];
                    }
                    uint32_t u = pair_u[p];
                    uint16_t slo = syn_lo[u];
                    uint16_t shi = syn_hi[u];
                    if (bc == 0u || bc == slo || bc == shi || bc == (uint16_t)(slo ^ shi)) {
                        ok_pairs = 0;
                        break;
                    }
                }
                if (ok_pairs) {
                    uint32_t zpts[MAX_D];
                    for (size_t t = 0; t < wz; t++) {
                        zpts[t] = g.pts[zidx[t]];
                    }
                    write_design_json(out_path, &g, zpts, wz, zpts, wz, h1, h2, extra, seed, zi, tr);
                    printf("{\"status\": \"hit\", \"L\": %d, \"flats\": %zu, \"extra\": %d, "
                           "\"n\": %zu, \"k\": %zu, \"r\": %zu, \"z_sample\": %zu, \"trial\": %" PRIu64
                           ", \"seconds\": %.3f, \"out\": \"%s\"}\n",
                           L, nflats, extra, 3 * g.M + wz, g.M - wz, (size_t)(L + 3),
                           zi, tr, now_sec() - t0, out_path);
                    goto cleanup_hit;
                }
            } else {
                /* extra == 1: collect bad combinations in span(phik0[0..L]) */
                size_t span_sz = (size_t)1 << (L + 1);
                img[0] = 0;
                size_t nbad = 0;
                for (size_t c = 1; c < span_sz; c++) {
                    int lsb = __builtin_ctz((unsigned)c);
                    uint32_t val = img[c & (c - 1)] ^ phik0[lsb];
                    img[c] = val;
                    if (rank_le_one(val, L, maskL)) {
                        bad_combos[nbad++] = (uint32_t)c;
                    }
                }
                int phi_quad_ready = 0;
                for (size_t ci = 0; ci < ncand; ci++) {
                    uint32_t vm = cand_vmask[ci];
                    int ok_x = 1;
                    for (size_t b = 0; b < nbad; b++) {
                        if ((__builtin_parity(bad_combos[b] & vm)) == 0) {
                            ok_x = 0;
                            break;
                        }
                    }
                    if (!ok_x) {
                        continue;
                    }
                    uint32_t x = cand[ci];
                    int piv = __builtin_ctz(vm);
                    uint32_t kphi[MAX_L];
                    int ki = 0;
                    for (size_t t = 0; t < d0; t++) {
                        if ((int)t == piv) {
                            continue;
                        }
                        kphi[ki++] = phik0[t] ^ (((vm >> t) & 1u) ? phik0[piv] : 0u);
                    }
                    if (!build_coset_tables(kphi, L, syn_lo, syn_hi)) {
                        continue;
                    }
                    /* Check (ii) and (iv) for extra point x */
                    uint32_t base_v = phik0[piv];
                    uint16_t base_c = (uint16_t)(syn_lo[base_v & maskL] ^ syn_hi[base_v >> L]);
                    if (base_c == 0u) {
                        continue;
                    }
                    uint32_t xp = g.pts[x];
                    int ok_iv = 1;
                    for (size_t pi2 = 0; pi2 < g.M; pi2++) {
                        if (in_zidx[pi2] || pi2 == x) {
                            continue;
                        }
                        uint32_t u = xp ^ g.pts[pi2];
                        uint16_t slo = syn_lo[u];
                        uint16_t shi = syn_hi[u];
                        if (base_c == slo || base_c == shi || base_c == (uint16_t)(slo ^ shi)) {
                            ok_iv = 0;
                            break;
                        }
                    }
                    if (!ok_iv) {
                        continue;
                    }
                    /* Lazy-compute phi_quad once per (h1, h2) */
                    if (!phi_quad_ready) {
                        for (size_t m = 0; m < D; m++) {
                            uint32_t v = 0;
                            for (int i = 0; i < L; i++) {
                                const uint64_t *qx = &quad_x[(m * (size_t)L + (size_t)i) * wm];
                                if (vec_and_parity(qx, h1, wm)) {
                                    v |= 1u << i;
                                }
                                if (vec_and_parity(qx, h2, wm)) {
                                    v |= 1u << (L + i);
                                }
                            }
                            phi_quad[m] = v;
                        }
                        phi_quad_ready = 1;
                    }
                    for (size_t m = 0; m < D; m++) {
                        uint32_t v = phi_quad[m];
                        c_quad[m] = (uint16_t)(syn_lo[v & maskL] ^ syn_hi[v >> L]);
                    }
                    size_t nbytes = (D + 7) / 8;
                    for (size_t bi = 0; bi < nbytes; bi++) {
                        chunk_tbl[bi][0] = 0;
                        for (size_t mask = 1; mask < 256; mask++) {
                            int b = __builtin_ctz((unsigned)mask);
                            size_t m_idx = bi * 8 + (size_t)b;
                            uint16_t add = (m_idx < D) ? c_quad[m_idx] : 0u;
                            chunk_tbl[bi][mask] = (uint16_t)(chunk_tbl[bi][mask & (mask - 1)] ^ add);
                        }
                    }
                    const comb128_t *qx_pt = &quad_at_pt[x];
                    int ok_pairs = 1;
                    for (size_t p = 0; p < npairs; p++) {
                        uint64_t w0 = pair_comb[p].w[0];
                        uint64_t w1 = pair_comb[p].w[1];
                        uint16_t bc = 0;
                        for (size_t bi = 0; bi < nbytes; bi++) {
                            uint8_t byte_val = (bi < 8) ? (uint8_t)(w0 >> (8 * bi))
                                                        : (uint8_t)(w1 >> (8 * (bi - 8)));
                            bc ^= chunk_tbl[bi][byte_val];
                        }
                        if (comb_and_parity(&pair_comb[p], qx_pt)) {
                            bc ^= base_c;
                        }
                        uint32_t u = pair_u[p];
                        uint16_t slo = syn_lo[u];
                        uint16_t shi = syn_hi[u];
                        if (bc == 0u || bc == slo || bc == shi || bc == (uint16_t)(slo ^ shi)) {
                            ok_pairs = 0;
                            break;
                        }
                    }
                    if (ok_pairs) {
                        uint32_t zsup[MAX_D];
                        uint32_t zpts[MAX_D];
                        for (size_t t = 0; t < wz; t++) {
                            zsup[t] = g.pts[zidx[t]];
                            zpts[t] = zsup[t];
                        }
                        zpts[wz] = xp;
                        /* Insertion sort zpts */
                        for (size_t a = 1; a < wz + 1; a++) {
                            uint32_t key = zpts[a];
                            size_t b = a;
                            while (b > 0 && zpts[b - 1] > key) {
                                zpts[b] = zpts[b - 1];
                                b--;
                            }
                            zpts[b] = key;
                        }
                        write_design_json(out_path, &g, zpts, wz + 1, zsup, wz, h1, h2, extra, seed, zi, tr);
                        printf("{\"status\": \"hit\", \"L\": %d, \"flats\": %zu, \"extra\": %d, "
                               "\"n\": %zu, \"k\": %zu, \"r\": %zu, \"z_sample\": %zu, \"trial\": %" PRIu64
                               ", \"seconds\": %.3f, \"out\": \"%s\"}\n",
                               L, nflats, extra, 3 * g.M + wz + 1, g.M - wz - 1, (size_t)(L + 3),
                               zi, tr, now_sec() - t0, out_path);
                        goto cleanup_hit;
                    }
                }
            }
        }
    }

    printf("{\"status\": \"none\", \"L\": %d, \"flats\": %zu, \"extra\": %d, \"seconds\": %.3f}\n",
           L, nflats, extra, now_sec() - t0);
    free(bad_combos);
    free(img);
    free(syn_hi);
    free(syn_lo);
    free(pair_u);
    free(pair_comb);
    free(k0_x);
    free(k0_vec);
    free(quad_at_pt);
    free(quad_x);
    fb_free_geom(&g);
    return 1;

cleanup_hit:
    free(bad_combos);
    free(img);
    free(syn_hi);
    free(syn_lo);
    free(pair_u);
    free(pair_comb);
    free(k0_x);
    free(k0_vec);
    free(quad_at_pt);
    free(quad_x);
    fb_free_geom(&g);
    return 0;
}

/* ---------------------------------------------------------------- minimal JSON parser for design files */

typedef struct {
    int L;
    size_t nflats;
    uint32_t flats[256][5];
    uint32_t *Z;
    size_t nZ;
    uint32_t *h1;
    size_t nh1;
    uint32_t *h2;
    size_t nh2;
    uint32_t *J;
    size_t nJ;
    int has_J;
} design_t;

static uint32_t *cubic_to_points(int L, const uint32_t *cubic, size_t ncubic, size_t *out_len) {
    uint32_t full = (1u << L) - 1u;
    size_t V = (size_t)1 << L;
    uint8_t *val = xcalloc(V, 1);
    for (size_t i = 0; i < ncubic; i++) {
        uint32_t t = cubic[i];
        if (__builtin_popcount(t) != 3 || (t >> L) != 0) {
            die("bad cubic triple in design JSON");
        }
        uint32_t mono = full ^ t;
        for (size_t p = 0; p < V; p++) {
            if (((uint32_t)p & mono) == mono) {
                val[p] ^= 1u;
            }
        }
    }
    size_t cnt = 0;
    for (size_t p = 0; p < V; p++) {
        if (val[p]) cnt++;
    }
    uint32_t *pts = xcalloc(cnt > 0 ? cnt : 1, sizeof(uint32_t));
    size_t idx = 0;
    for (size_t p = 0; p < V; p++) {
        if (val[p]) pts[idx++] = (uint32_t)p;
    }
    free(val);
    *out_len = cnt;
    return pts;
}

static void skip_ws(const char **p) {
    while (**p == ' ' || **p == '\t' || **p == '\n' || **p == '\r') {
        (*p)++;
    }
}

static long long json_parse_int(const char **p, long long lo, long long hi) {
    skip_ws(p);
    const char *start = *p;
    char *end = NULL;
    errno = 0;
    long long v = strtoll(start, &end, 10);
    if (errno != 0 || end == start || v < lo || v > hi) {
        die("bad integer in design JSON");
    }
    *p = end;
    return v;
}

static uint32_t *json_parse_u32_array(const char **p, size_t *out_len, uint32_t max_val) {
    skip_ws(p);
    if (**p != '[') {
        die("expected '[' in design JSON");
    }
    (*p)++;
    size_t cap = 64, len = 0;
    uint32_t *arr = xcalloc(cap, sizeof(uint32_t));
    skip_ws(p);
    if (**p == ']') {
        (*p)++;
        *out_len = 0;
        return arr;
    }
    for (;;) {
        long long v = json_parse_int(p, 0, (long long)max_val);
        if (len == cap) {
            cap *= 2;
            arr = xrealloc(arr, cap, sizeof(uint32_t));
        }
        arr[len++] = (uint32_t)v;
        skip_ws(p);
        if (**p == ',') {
            (*p)++;
            continue;
        }
        if (**p == ']') {
            (*p)++;
            break;
        }
        die("expected ',' or ']' in JSON int array");
    }
    *out_len = len;
    return arr;
}

static void json_skip_value(const char **p);

static void json_skip_string(const char **p) {
    skip_ws(p);
    if (**p != '"') {
        die("expected '\"'");
    }
    (*p)++;
    while (**p != '\0') {
        if (**p == '\\') {
            (*p)++;
            if (**p == '\0') {
                die("unterminated escape");
            }
            (*p)++;
            continue;
        }
        if (**p == '"') {
            (*p)++;
            return;
        }
        (*p)++;
    }
    die("unterminated string");
}

static void json_skip_value(const char **p) {
    skip_ws(p);
    if (**p == '"') {
        json_skip_string(p);
    } else if (**p == '[') {
        (*p)++;
        skip_ws(p);
        if (**p == ']') {
            (*p)++;
            return;
        }
        for (;;) {
            json_skip_value(p);
            skip_ws(p);
            if (**p == ',') {
                (*p)++;
                continue;
            }
            if (**p == ']') {
                (*p)++;
                return;
            }
            die("bad array in JSON");
        }
    } else if (**p == '{') {
        (*p)++;
        skip_ws(p);
        if (**p == '}') {
            (*p)++;
            return;
        }
        for (;;) {
            json_skip_string(p);
            skip_ws(p);
            if (**p != ':') {
                die("expected ':' in JSON object");
            }
            (*p)++;
            json_skip_value(p);
            skip_ws(p);
            if (**p == ',') {
                (*p)++;
                continue;
            }
            if (**p == '}') {
                (*p)++;
                return;
            }
            die("bad object in JSON");
        }
    } else {
        while (**p != '\0' && **p != ',' && **p != '}' && **p != ']' &&
               **p != ' ' && **p != '\t' && **p != '\n' && **p != '\r') {
            (*p)++;
        }
    }
}

static void parse_design_json(const char *path, design_t *d) {
    memset(d, 0, sizeof(*d));
    FILE *f = fopen(path, "rb");
    if (f == NULL) {
        die("cannot open design JSON");
    }
    if (fseek(f, 0, SEEK_END) != 0) die("seek failed");
    long sz = ftell(f);
    if (sz < 0) die("tell failed");
    if (fseek(f, 0, SEEK_SET) != 0) die("seek failed");
    char *buf = xcalloc((size_t)sz + 1, 1);
    if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) die("read failed");
    fclose(f);
    if (memchr(buf, '\0', (size_t)sz) != NULL) die("NUL byte in design JSON");
    buf[sz] = '\0';

    const char *p = buf;
    skip_ws(&p);
    if (*p != '{') die("expected '{'");
    p++;
    int has_L = 0, has_Z = 0, has_h1 = 0, has_h2 = 0, has_C1 = 0, has_C2 = 0;
    uint32_t *C1 = NULL, *C2 = NULL;
    size_t nC1 = 0, nC2 = 0;

    skip_ws(&p);
    while (*p != '}') {
        skip_ws(&p);
        if (*p != '"') die("expected key string");
        p++;
        const char *kstart = p;
        while (*p != '"' && *p != '\0') p++;
        if (*p != '"') die("unterminated key");
        size_t klen = (size_t)(p - kstart);
        p++;
        skip_ws(&p);
        if (*p != ':') die("expected ':'");
        p++;

        if (klen == 1 && memcmp(kstart, "L", 1) == 0) {
            d->L = (int)json_parse_int(&p, 4, MAX_L);
            has_L = 1;
        } else if (klen == 13 && memcmp(kstart, "removed_flats", 13) == 0) {
            skip_ws(&p);
            if (*p != '[') die("expected '[' for removed_flats");
            p++;
            skip_ws(&p);
            if (*p == ']') {
                p++;
            } else {
                for (;;) {
                    size_t flen = 0;
                    uint32_t *fl = json_parse_u32_array(&p, &flen, MAX_M - 1);
                    if (flen != 5 || d->nflats >= 256) {
                        die("bad flat in removed_flats");
                    }
                    for (int t = 0; t < 5; t++) {
                        d->flats[d->nflats][t] = fl[t];
                    }
                    d->nflats++;
                    free(fl);
                    skip_ws(&p);
                    if (*p == ',') {
                        p++;
                        continue;
                    }
                    if (*p == ']') {
                        p++;
                        break;
                    }
                    die("expected ',' or ']' in removed_flats");
                }
            }
        } else if (klen == 1 && memcmp(kstart, "Z", 1) == 0) {
            d->Z = json_parse_u32_array(&p, &d->nZ, MAX_M - 1);
            has_Z = 1;
        } else if (klen == 9 && memcmp(kstart, "h1_points", 9) == 0) {
            d->h1 = json_parse_u32_array(&p, &d->nh1, MAX_M - 1);
            has_h1 = 1;
        } else if (klen == 9 && memcmp(kstart, "h2_points", 9) == 0) {
            d->h2 = json_parse_u32_array(&p, &d->nh2, MAX_M - 1);
            has_h2 = 1;
        } else if (klen == 2 && memcmp(kstart, "C1", 2) == 0) {
            C1 = json_parse_u32_array(&p, &nC1, MAX_M - 1);
            has_C1 = 1;
        } else if (klen == 2 && memcmp(kstart, "C2", 2) == 0) {
            C2 = json_parse_u32_array(&p, &nC2, MAX_M - 1);
            has_C2 = 1;
        } else if (klen == 1 && memcmp(kstart, "J", 1) == 0) {
            d->J = json_parse_u32_array(&p, &d->nJ, 4 * MAX_M - 1);
            d->has_J = 1;
        } else {
            json_skip_value(&p);
        }
        skip_ws(&p);
        if (*p == ',') {
            p++;
        } else if (*p != '}') {
            die("expected ',' or '}' in design JSON");
        }
    }
    free(buf);
    if (!has_L || !has_Z) {
        die("design JSON missing L or Z");
    }
    if (!has_h1 && has_C1 && !has_h2 && has_C2) {
        if (d->nflats != 0) die("cubic-form designs require no removed_flats");
        d->h1 = cubic_to_points(d->L, C1, nC1, &d->nh1);
        d->h2 = cubic_to_points(d->L, C2, nC2, &d->nh2);
        has_h1 = 1;
        has_h2 = 1;
    }
    free(C1);
    free(C2);
    if (!has_h1 || !has_h2) {
        die("design JSON missing h1_points/h2_points or C1/C2");
    }
}

static void free_design(design_t *d) {
    free(d->Z);
    free(d->h1);
    free(d->h2);
    free(d->J);
}

/* ---------------------------------------------------------------- BUILD / CERTIFY subcommand */

/* Parallel pair-moment checker */
typedef struct {
    const uint64_t *G;
    size_t N;
    size_t nw;
    size_t tid;
    size_t nthreads;
    uint64_t checked;
    uint64_t violations;
} pair_task_t;

static void *pair_worker(void *arg) {
    pair_task_t *t = arg;
    const uint64_t *G = t->G;
    size_t N = t->N;
    size_t nw = t->nw;
    uint64_t checked = 0, viol = 0;
    for (size_t a = t->tid; a < N; a += t->nthreads) {
        const uint64_t *ra = &G[a * nw];
        for (size_t b = a + 1; b < N; b++) {
            checked++;
            if (vec_and_parity(ra, &G[b * nw], nw)) {
                viol++;
            }
        }
    }
    t->checked = checked;
    t->violations = viol;
    return NULL;
}

/* Parallel triple-moment checker */
typedef struct {
    const uint64_t *G;
    size_t N;
    size_t nw;
    size_t tid;
    size_t nthreads;
    int full_mode;
    size_t k;
    uint64_t checked;
    uint64_t violations;
    size_t first_bad[3];
} triple_task_t;

static void *triple_worker(void *arg) {
    triple_task_t *t = arg;
    const uint64_t *G = t->G;
    size_t N = t->N;
    size_t nw = t->nw;
    uint64_t *ab = xcalloc(nw, sizeof(uint64_t));
    uint64_t checked = 0;
    uint64_t viol = 0;

    if (t->full_mode) {
        /* Dynamic-stride cyclic over outer row a for balanced load */
        for (size_t a = t->tid; a < N; a += t->nthreads) {
            const uint64_t *ra = &G[a * nw];
            for (size_t b = a + 1; b < N; b++) {
                const uint64_t *rb = &G[b * nw];
                for (size_t w = 0; w < nw; w++) {
                    ab[w] = ra[w] & rb[w];
                }
                for (size_t c = b + 1; c < N; c++) {
                    const uint64_t *rc = &G[c * nw];
                    uint64_t acc = 0;
                    for (size_t w = 0; w < nw; w++) {
                        acc ^= (ab[w] & rc[w]);
                    }
                    checked++;
                    if (__builtin_parityll(acc)) {
                        if (viol == 0) {
                            t->first_bad[0] = a;
                            t->first_bad[1] = b;
                            t->first_bad[2] = c;
                        }
                        viol++;
                    }
                }
            }
        }
    } else {
        /* Stratified mode:
         * 100% of ALL triples touching at least one check row (c >= k),
         * PLUS deterministic seeded (G_1, G_1, G_1) triples (1,000,000 total across threads).
         */
        size_t k = t->k;
        for (size_t a = t->tid; a < N; a += t->nthreads) {
            const uint64_t *ra = &G[a * nw];
            for (size_t b = a + 1; b < N; b++) {
                size_t c_start = (b + 1 > k) ? (b + 1) : k;
                if (c_start >= N) {
                    continue;
                }
                const uint64_t *rb = &G[b * nw];
                for (size_t w = 0; w < nw; w++) {
                    ab[w] = ra[w] & rb[w];
                }
                for (size_t c = c_start; c < N; c++) {
                    const uint64_t *rc = &G[c * nw];
                    uint64_t acc = 0;
                    for (size_t w = 0; w < nw; w++) {
                        acc ^= (ab[w] & rc[w]);
                    }
                    checked++;
                    if (__builtin_parityll(acc)) {
                        if (viol == 0) {
                            t->first_bad[0] = a;
                            t->first_bad[1] = b;
                            t->first_bad[2] = c;
                        }
                        viol++;
                    }
                }
            }
        }
        /* Deterministic stratified (G_1, G_1, G_1) triples */
        rng_t rng;
        rng_seed(&rng, 0x20261202ull + (uint64_t)t->tid * 0x9e3779b97f4a7c15ull);
        size_t samples = (1000000u + t->nthreads - 1) / t->nthreads;
        if (k >= 3) {
            for (size_t s = 0; s < samples; s++) {
                size_t a = rng_range(&rng, (uint32_t)k);
                size_t b = rng_range(&rng, (uint32_t)(k - 1));
                if (b >= a) b++;
                size_t c = rng_range(&rng, (uint32_t)(k - 2));
                size_t lo = a < b ? a : b;
                size_t hi = a < b ? b : a;
                if (c >= lo) c++;
                if (c >= hi) c++;
                const uint64_t *ra = &G[a * nw];
                const uint64_t *rb = &G[b * nw];
                const uint64_t *rc = &G[c * nw];
                uint64_t acc = 0;
                for (size_t w = 0; w < nw; w++) {
                    acc ^= (ra[w] & rb[w] & rc[w]);
                }
                checked++;
                if (__builtin_parityll(acc)) {
                    if (viol == 0) {
                        t->first_bad[0] = a;
                        t->first_bad[1] = b;
                        t->first_bad[2] = c;
                    }
                    viol++;
                }
            }
        }
    }

    free(ab);
    t->checked = checked;
    t->violations = viol;
    return NULL;
}

/* Column wire list sorting for exact catalogue columns_sha256 */
typedef struct {
    uint32_t *wires;
    size_t len;
} col_wires_t;

static int cmp_col_wires(const void *a, const void *b) {
    const col_wires_t *x = a;
    const col_wires_t *y = b;
    size_t m = x->len < y->len ? x->len : y->len;
    for (size_t i = 0; i < m; i++) {
        if (x->wires[i] != y->wires[i]) {
            return x->wires[i] < y->wires[i] ? -1 : 1;
        }
    }
    return x->len < y->len ? -1 : (x->len > y->len ? 1 : 0);
}

static void compute_columns_sha256(const uint64_t *G, size_t N, size_t n, size_t nw,
                                   char out_hex[65], int *out_reduced) {
    /* Count nonzeros per column */
    size_t *col_cnt = xcalloc(n, sizeof(size_t));
    size_t total_nz = 0;
    for (size_t a = 0; a < N; a++) {
        const uint64_t *row = &G[a * nw];
        for (size_t w = 0; w < nw; w++) {
            uint64_t x = row[w];
            while (x != 0) {
                int bit = __builtin_ctzll(x);
                size_t j = w * 64 + (size_t)bit;
                if (j < n) {
                    col_cnt[j]++;
                    total_nz++;
                }
                x &= x - 1;
            }
        }
    }
    uint32_t *pool = xcalloc(total_nz > 0 ? total_nz : 1, sizeof(uint32_t));
    col_wires_t *cols = xcalloc(n, sizeof(col_wires_t));
    size_t off = 0;
    for (size_t j = 0; j < n; j++) {
        cols[j].wires = &pool[off];
        cols[j].len = 0;
        off += col_cnt[j];
    }
    for (size_t a = 0; a < N; a++) {
        const uint64_t *row = &G[a * nw];
        for (size_t w = 0; w < nw; w++) {
            uint64_t x = row[w];
            while (x != 0) {
                int bit = __builtin_ctzll(x);
                size_t j = w * 64 + (size_t)bit;
                if (j < n) {
                    cols[j].wires[cols[j].len++] = (uint32_t)a;
                }
                x &= x - 1;
            }
        }
    }
    free(col_cnt);
    qsort(cols, n, sizeof(col_wires_t), cmp_col_wires);

    int reduced = 1;
    for (size_t j = 0; j < n; j++) {
        if (cols[j].len == 0) {
            reduced = 0;
        }
        if (j > 0 && cmp_col_wires(&cols[j - 1], &cols[j]) == 0) {
            reduced = 0;
        }
    }
    *out_reduced = reduced;

    sha256_ctx_t ctx;
    sha256_init(&ctx);
    char numbuf[32];
    sha256_update(&ctx, "[", 1);
    for (size_t j = 0; j < n; j++) {
        if (j > 0) {
            sha256_update(&ctx, ",", 1);
        }
        sha256_update(&ctx, "[", 1);
        for (size_t t = 0; t < cols[j].len; t++) {
            if (t > 0) {
                sha256_update(&ctx, ",", 1);
            }
            int slen = snprintf(numbuf, sizeof(numbuf), "%" PRIu32, cols[j].wires[t]);
            if (slen <= 0) die("snprintf failed");
            sha256_update(&ctx, numbuf, (size_t)slen);
        }
        sha256_update(&ctx, "]", 1);
    }
    sha256_update(&ctx, "]", 1);
    sha256_final_hex(&ctx, out_hex);

    free(cols);
    free(pool);
}

static void write_hex_bits(FILE *f, const uint64_t *words, size_t nw) {
    size_t top = nw;
    while (top > 0 && words[top - 1] == 0) {
        top--;
    }
    if (top == 0) {
        fputc('0', f);
        return;
    }
    fprintf(f, "%" PRIx64, words[top - 1]);
    for (size_t w = top - 1; w > 0; w--) {
        fprintf(f, "%016" PRIx64, words[w - 1]);
    }
}

static int cmd_build(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: build DESIGN_JSON [--cols-out PATH] [--triples full|stratified] "
                        "[--threads 1..3] [--witness i,j,l]\n");
        return 2;
    }
    const char *design_path = argv[1];
    const char *cols_out = NULL;
    int full_triples = 0;
    size_t nthreads = 1;
    int check_wit = 0;
    size_t wit_idx[3] = {0, 0, 0};

    for (int i = 2; i < argc; i++) {
        if (strcmp(argv[i], "--cols-out") == 0 && i + 1 < argc) {
            cols_out = argv[++i];
        } else if (strcmp(argv[i], "--triples") == 0 && i + 1 < argc) {
            const char *mode = argv[++i];
            if (strcmp(mode, "full") == 0) {
                full_triples = 1;
            } else if (strcmp(mode, "stratified") == 0) {
                full_triples = 0;
            } else if (strcmp(mode, "none") == 0) {
                full_triples = -1;
            } else {
                die("bad --triples mode (expected full, stratified, or none)");
            }
        } else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) {
            nthreads = (size_t)parse_ll(argv[++i], 1, 3, "threads");
        } else if (strcmp(argv[i], "--witness") == 0 && i + 1 < argc) {
            const char *ws = argv[++i];
            char copy[128];
            if (strlen(ws) >= sizeof(copy)) die("witness string too long");
            strcpy(copy, ws);
            char *p1 = strchr(copy, ',');
            if (!p1) die("bad witness format");
            *p1++ = '\0';
            char *p2 = strchr(p1, ',');
            if (!p2) die("bad witness format");
            *p2++ = '\0';
            wit_idx[0] = (size_t)parse_ll(copy, 0, 2000000, "w0");
            wit_idx[1] = (size_t)parse_ll(p1, 0, 2000000, "w1");
            wit_idx[2] = (size_t)parse_ll(p2, 0, 2000000, "w2");
            check_wit = 1;
        } else {
            fprintf(stderr, "error: unknown option '%s'\n", argv[i]);
            return 2;
        }
    }

    double t_start = now_sec();
    design_t des;
    parse_design_json(design_path, &des);

    fb_geom_t g;
    fb_init_geom(&g, des.L, des.nflats, des.flats);
    size_t M = g.M;
    size_t wm = g.wm;
    size_t ncoord = 4 * M;
    size_t nw_parent = (ncoord + 63) / 64;

    /* Validate Z, h1, h2 inside S, check h1, h2 in F = Q_S^perp */
    uint8_t in_z[MAX_M];
    memset(in_z, 0, M);
    for (size_t i = 0; i < des.nZ; i++) {
        int idx = g.pt_to_idx[des.Z[i]];
        if (idx < 0) die("Z contains point outside S");
        in_z[idx] = 1;
    }
    uint64_t h1_vec[MAX_WM], h2_vec[MAX_WM];
    memset(h1_vec, 0, sizeof(h1_vec));
    memset(h2_vec, 0, sizeof(h2_vec));
    for (size_t i = 0; i < des.nh1; i++) {
        int idx = g.pt_to_idx[des.h1[i]];
        if (idx < 0) die("h1_points contains point outside S");
        bit_set(h1_vec, (size_t)idx);
    }
    for (size_t i = 0; i < des.nh2; i++) {
        int idx = g.pt_to_idx[des.h2[i]];
        if (idx < 0) die("h2_points contains point outside S");
        bit_set(h2_vec, (size_t)idx);
    }
    int h1_in_F = 1, h2_in_F = 1;
    for (size_t m = 0; m < g.D; m++) {
        if (vec_and_parity(&g.quad[m * wm], h1_vec, wm)) h1_in_F = 0;
        if (vec_and_parity(&g.quad[m * wm], h2_vec, wm)) h2_in_F = 0;
    }

    /* Rebuild J */
    uint32_t *J = xcalloc(M, sizeof(uint32_t));
    size_t k = 0;
    for (size_t i = 0; i < M; i++) {
        if (!in_z[i]) {
            uint32_t b = (uint32_t)bit_get(h1_vec, i) + 2u * (uint32_t)bit_get(h2_vec, i);
            J[k++] = (uint32_t)(b * M + i);
        }
    }
    int J_matches_design = 1;
    if (des.has_J) {
        if (des.nJ != k) {
            J_matches_design = 0;
        } else {
            for (size_t t = 0; t < k; t++) {
                if (des.J[t] != J[t]) {
                    J_matches_design = 0;
                    break;
                }
            }
        }
    }

    /* Build four_block_parent rows (exact catalogue convention) */
    size_t dim_F = M - g.quad_rank;
    size_t N = dim_F + 2 * (size_t)(des.L + 1);
    uint64_t *parent = xcalloc(N * nw_parent, sizeof(uint64_t));

    /* Verify Lemma 1 hypothesis on EVERY basis vector of F: <f, q> == 0 for all q in Q_S */
    int lemma1_f_ortho_quad = 1;
    uint64_t fvec[MAX_WM];
    size_t row_idx = 0;
    for (size_t j = 0; j < M; j++) {
        if (g.col_is_piv[j]) {
            continue;
        }
        memset(fvec, 0, wm * sizeof(uint64_t));
        bit_set(fvec, j);
        for (size_t p = 0; p < g.quad_rank; p++) {
            if (bit_get(&g.piv_row[p * wm], j)) {
                bit_set(fvec, (size_t)g.piv_col[p]);
            }
        }
        for (size_t m = 0; m < g.D; m++) {
            if (vec_and_parity(fvec, &g.quad[m * wm], wm)) {
                lemma1_f_ortho_quad = 0;
            }
        }
        uint64_t *dst = &parent[row_idx * nw_parent];
        for (size_t i = 0; i < M; i++) {
            if (bit_get(fvec, i)) {
                bit_set(dst, i);
                bit_set(dst, M + i);
                bit_set(dst, 2 * M + i);
                bit_set(dst, 3 * M + i);
            }
        }
        row_idx++;
    }
    /* (0, a, 0, a) for a = quad[0..L] */
    for (int a = 0; a <= des.L; a++) {
        const uint64_t *qa = &g.quad[(size_t)a * wm];
        uint64_t *dst = &parent[row_idx * nw_parent];
        for (size_t i = 0; i < M; i++) {
            if (bit_get(qa, i)) {
                bit_set(dst, M + i);
                bit_set(dst, 3 * M + i);
            }
        }
        row_idx++;
    }
    /* (0, 0, a, a) for a = quad[0..L] */
    for (int a = 0; a <= des.L; a++) {
        const uint64_t *qa = &g.quad[(size_t)a * wm];
        uint64_t *dst = &parent[row_idx * nw_parent];
        for (size_t i = 0; i < M; i++) {
            if (bit_get(qa, i)) {
                bit_set(dst, 2 * M + i);
                bit_set(dst, 3 * M + i);
            }
        }
        row_idx++;
    }

    double t_punc0 = now_sec();
    /* Exact canonical puncture(parent, 4*M, J) */
    uint8_t *used = xcalloc(N, sizeof(uint8_t));
    size_t *chosen = xcalloc(k, sizeof(size_t));
    for (size_t t = 0; t < k; t++) {
        size_t j = J[t];
        size_t piv = N;
        for (size_t i = 0; i < N; i++) {
            if (!used[i] && bit_get(&parent[i * nw_parent], j)) {
                piv = i;
                break;
            }
        }
        if (piv == N) {
            die("puncture coordinate is dependent on earlier ones");
        }
        used[piv] = 1;
        chosen[t] = piv;
        const uint64_t *prow = &parent[piv * nw_parent];
        for (size_t i = 0; i < N; i++) {
            if (i != piv && bit_get(&parent[i * nw_parent], j)) {
                vec_xor(&parent[i * nw_parent], prow, nw_parent);
            }
        }
    }

    /* Verify G_1|_J == I_k and G_0|_J == 0 explicitly before restricting to kept */
    int puncture_identity_ok = 1;
    size_t r = N - k;
    size_t *order = xcalloc(N, sizeof(size_t));
    for (size_t t = 0; t < k; t++) {
        order[t] = chosen[t];
    }
    size_t ri = 0;
    for (size_t i = 0; i < N; i++) {
        if (!used[i]) {
            order[k + ri++] = i;
        }
    }
    for (size_t a = 0; a < N; a++) {
        const uint64_t *row = &parent[order[a] * nw_parent];
        for (size_t t = 0; t < k; t++) {
            int expected = (a == t) ? 1 : 0;
            if (bit_get(row, J[t]) != expected) {
                puncture_identity_ok = 0;
            }
        }
    }

    /* Build kept coordinates and restrict rows to kept */
    uint8_t *is_punct = xcalloc(ncoord, sizeof(uint8_t));
    for (size_t t = 0; t < k; t++) {
        is_punct[J[t]] = 1;
    }
    size_t n = ncoord - k;
    uint32_t *kept = xcalloc(n, sizeof(uint32_t));
    size_t ki = 0;
    for (size_t c = 0; c < ncoord; c++) {
        if (!is_punct[c]) {
            kept[ki++] = (uint32_t)c;
        }
    }
    free(is_punct);

    size_t nw_kept = (n + 63) / 64;
    uint64_t *G = xcalloc(N * nw_kept, sizeof(uint64_t));
    for (size_t a = 0; a < N; a++) {
        const uint64_t *src = &parent[order[a] * nw_parent];
        uint64_t *dst = &G[a * nw_kept];
        for (size_t t = 0; t < n; t++) {
            if (bit_get(src, kept[t])) {
                bit_set(dst, t);
            }
        }
    }
    double t_punc = now_sec() - t_punc0;
    free(parent);
    free(used);
    free(chosen);
    free(order);
    free(kept);
    free(J);

    /* Exact GF(2) ranks */
    double t_rank0 = now_sec();
    size_t check_rank = gf2_rank_rows(&G[k * nw_kept], r, n);
    size_t full_rank = gf2_rank_rows(G, N, n);
    double t_rank = now_sec() - t_rank0;

    /* 100% single moments */
    double t_mom0 = now_sec();
    uint64_t single_viol = 0;
    for (size_t a = 0; a < N; a++) {
        int par = vec_weight_parity(&G[a * nw_kept], nw_kept);
        int want = (a < k) ? 1 : 0;
        if (par != want) {
            single_viol++;
        }
    }

    /* 100% pair moments (parallelized across 1..3 threads) */
    uint64_t pair_checked = 0, pair_viol = 0;
    pair_task_t ptasks[3];
    pthread_t pthreads[3];
    for (size_t t = 0; t < nthreads; t++) {
        ptasks[t].G = G;
        ptasks[t].N = N;
        ptasks[t].nw = nw_kept;
        ptasks[t].tid = t;
        ptasks[t].nthreads = nthreads;
        ptasks[t].checked = 0;
        ptasks[t].violations = 0;
    }
    if (nthreads == 1) {
        pair_worker(&ptasks[0]);
    } else {
        for (size_t t = 0; t < nthreads; t++) {
            if (pthread_create(&pthreads[t], NULL, pair_worker, &ptasks[t]) != 0) {
                die("pthread_create failed");
            }
        }
        for (size_t t = 0; t < nthreads; t++) {
            if (pthread_join(pthreads[t], NULL) != 0) {
                die("pthread_join failed");
            }
        }
    }
    for (size_t t = 0; t < nthreads; t++) {
        pair_checked += ptasks[t].checked;
        pair_viol += ptasks[t].violations;
    }
    double t_pairs = now_sec() - t_mom0;

    /* Triple moments (full, stratified, or none) */
    double t_trip0 = now_sec();
    uint64_t triple_checked = 0, triple_viol = 0;
    if (full_triples >= 0) {
        triple_task_t ttasks[3];
        pthread_t threads[3];
        for (size_t t = 0; t < nthreads; t++) {
            ttasks[t].G = G;
            ttasks[t].N = N;
            ttasks[t].nw = nw_kept;
            ttasks[t].tid = t;
            ttasks[t].nthreads = nthreads;
            ttasks[t].full_mode = full_triples;
            ttasks[t].k = k;
            ttasks[t].checked = 0;
            ttasks[t].violations = 0;
        }
        if (nthreads == 1) {
            triple_worker(&ttasks[0]);
        } else {
            for (size_t t = 0; t < nthreads; t++) {
                if (pthread_create(&threads[t], NULL, triple_worker, &ttasks[t]) != 0) {
                    die("pthread_create failed");
                }
            }
            for (size_t t = 0; t < nthreads; t++) {
                if (pthread_join(threads[t], NULL) != 0) {
                    die("pthread_join failed");
                }
            }
        }
        for (size_t t = 0; t < nthreads; t++) {
            triple_checked += ttasks[t].checked;
            triple_viol += ttasks[t].violations;
        }
    }
    double t_triples = now_sec() - t_trip0;

    /* Exact columns_sha256 & reducedness */
    double t_sha0 = now_sec();
    char col_sha[65];
    int reduced = 0;
    compute_columns_sha256(G, N, n, nw_kept, col_sha, &reduced);
    double t_sha = now_sec() - t_sha0;

    /* Raw row-major witness verification if requested */
    int wit_accepted = -1, wit_harmful = -1;
    size_t wit_flips = 0;
    if (check_wit) {
        if (wit_idx[0] >= n || wit_idx[1] >= n || wit_idx[2] >= n ||
            wit_idx[0] == wit_idx[1] || wit_idx[0] == wit_idx[2] || wit_idx[1] == wit_idx[2]) {
            die("invalid witness column indices");
        }
        wit_accepted = 1;
        for (size_t a = k; a < N; a++) {
            const uint64_t *row = &G[a * nw_kept];
            int par = bit_get(row, wit_idx[0]) ^ bit_get(row, wit_idx[1]) ^ bit_get(row, wit_idx[2]);
            if (par != 0) {
                wit_accepted = 0;
                break;
            }
        }
        wit_flips = 0;
        for (size_t a = 0; a < k; a++) {
            const uint64_t *row = &G[a * nw_kept];
            int par = bit_get(row, wit_idx[0]) ^ bit_get(row, wit_idx[1]) ^ bit_get(row, wit_idx[2]);
            if (par != 0) {
                wit_flips++;
            }
        }
        wit_harmful = (wit_flips > 0) ? 1 : 0;
    }

    /* Export standard column file for independent verifiers if requested */
    if (cols_out != NULL) {
        FILE *cf = fopen(cols_out, "wb");
        if (cf == NULL) {
            die("cannot open --cols-out");
        }
        fprintf(cf, "%zu %zu %zu\n", n, k, r);
        size_t kw = (k + 63) / 64;
        uint64_t *lab = xcalloc(n * kw, sizeof(uint64_t));
        uint64_t *syn = xcalloc(n, sizeof(uint64_t));
        for (size_t a = 0; a < k; a++) {
            const uint64_t *row = &G[a * nw_kept];
            uint64_t bitmask = 1ull << (a & 63u);
            size_t aw = a >> 6;
            for (size_t w = 0; w < nw_kept; w++) {
                uint64_t x = row[w];
                while (x != 0) {
                    int b = __builtin_ctzll(x);
                    size_t j = w * 64 + (size_t)b;
                    if (j < n) {
                        lab[j * kw + aw] |= bitmask;
                    }
                    x &= x - 1;
                }
            }
        }
        for (size_t b = 0; b < r; b++) {
            const uint64_t *row = &G[(k + b) * nw_kept];
            uint64_t bitmask = 1ull << b;
            for (size_t w = 0; w < nw_kept; w++) {
                uint64_t x = row[w];
                while (x != 0) {
                    int bit = __builtin_ctzll(x);
                    size_t j = w * 64 + (size_t)bit;
                    if (j < n) {
                        syn[j] |= bitmask;
                    }
                    x &= x - 1;
                }
            }
        }
        for (size_t j = 0; j < n; j++) {
            write_hex_bits(cf, &lab[j * kw], kw);
            fputc(' ', cf);
            fprintf(cf, "%" PRIx64 "\n", syn[j]);
        }
        fclose(cf);
        free(lab);
        free(syn);
    }

    printf("{\"L\": %d, \"flats\": %zu, \"M\": %zu, \"n\": %zu, \"k\": %zu, \"r\": %zu, \"N\": %zu, "
           "\"quad_rank\": %zu, \"D\": %zu, \"h1_in_F\": %s, \"h2_in_F\": %s, "
           "\"J_matches_design\": %s, \"lemma1_f_ortho_quad\": %s, \"puncture_identity_ok\": %s, "
           "\"check_rank\": %zu, \"full_rank\": %zu, \"checks_independent\": %s, "
           "\"outputs_independent_mod_checks\": %s, \"reduced\": %s, "
           "\"single_checked\": %zu, \"single_violations\": %" PRIu64 ", "
           "\"pair_checked\": %" PRIu64 ", \"pair_violations\": %" PRIu64 ", "
           "\"triple_mode\": \"%s\", \"triple_checked\": %" PRIu64 ", \"triple_violations\": %" PRIu64 ", "
           "\"columns_sha256\": \"%s\", "
           "\"timings\": {\"puncture_s\": %.3f, \"rank_s\": %.3f, \"pairs_s\": %.3f, "
           "\"triples_s\": %.3f, \"sha_s\": %.3f, \"total_s\": %.3f}",
           des.L, des.nflats, M, n, k, r, N,
           g.quad_rank, g.D, h1_in_F ? "true" : "false", h2_in_F ? "true" : "false",
           J_matches_design ? "true" : "false", lemma1_f_ortho_quad ? "true" : "false",
           puncture_identity_ok ? "true" : "false",
           check_rank, full_rank, (check_rank == r) ? "true" : "false",
           (full_rank == N) ? "true" : "false", reduced ? "true" : "false",
           N, single_viol, pair_checked, pair_viol,
           full_triples == 1 ? "full" : (full_triples == 0 ? "stratified" : "none"), triple_checked, triple_viol,
           col_sha, t_punc, t_rank, t_pairs, t_triples, t_sha, now_sec() - t_start);
    if (check_wit) {
        printf(", \"raw_witness_check\": {\"support\": [%zu, %zu, %zu], \"accepted\": %s, "
               "\"harmful\": %s, \"flipped_outputs\": %zu}",
               wit_idx[0], wit_idx[1], wit_idx[2],
               wit_accepted ? "true" : "false", wit_harmful ? "true" : "false", wit_flips);
    }
    printf("}\n");

    free(G);
    fb_free_geom(&g);
    free_design(&des);
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: %s <search|build> ...\n", argv[0]);
        return 2;
    }
    if (strcmp(argv[1], "search") == 0) {
        return cmd_search(argc - 1, argv + 1);
    }
    if (strcmp(argv[1], "build") == 0) {
        return cmd_build(argc - 1, argv + 1);
    }
    fprintf(stderr, "error: unknown subcommand '%s'\n", argv[1]);
    return 2;
}
