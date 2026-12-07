/*
 * msd_phase10_verify_hash.c -- Engine 2 (reverse-order RREF builder + union-find automorphisms +
 * mirrored anchor-last column order + blocked Bloom filter, hit-twice duplicate bitmap, open-addressing
 * hash tables, and separated P_rest / P_anch Mirrored Anchor-Annihilator Hash Self-Join up to weight 9).
 *
 * Independently written exact C11 verifier for Phase 10 punctured RM(r, L) pure-T factories.
 *
 * Algorithmic differences from Engine 1 (msd_phase10_verify_mitm.c):
 *   1. Builder: monomials in reverse mask order; punctures eliminated from last to first taking pivots
 *      from the bottom (different G_0 basis and different G_1 representatives).
 *   2. Automorphisms: highest-bit fully reduced RREF row-space check + union-find orbits + plain list
 *      group closure.  Columns are ordered in the exact mirror of Engine 1's anchor-first order:
 *      P_rest = {0 .. R - 1} followed by P_anch = {R .. n - 1}.  A set S is canonical iff |S cap P_anch| >= 1.
 *   3. Kept-column moments: column-major accumulation checking triples (l, i, j) with l < i < j.
 *   4. Weights 1..4: chained open-addressing hash tables for singles and pairs (zero sorting).
 *   5. Weights 5..W (W <= 9): top-bit pass partitioning on a differently seeded invertible basis;
 *      2-pass blocked Bloom filter + hit-twice duplicate bitmap + open-addressing hash tables.
 *      For W == 9: t = 3 Bloom + candidate hash for weights 5..7, then Mirrored Separated
 *      Anchor-Annihilator Hash Self-Join for weights 8..9 (nullspace rows placed at the TOP of M_2;
 *      P_rest-only 4-set pass with chained open-addressing hash tables AnchHash[1..4] on P_anch).
 *   6. Every reported zero-syndrome set (outside tamper controls) is rechecked on raw G_0 check rows.
 *
 * Fail-closed threading: every pthread_create and pthread_join is checked; no output is written on error.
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

#define ENGINE_NAME "msd_phase10_verify_hash"
#define ENGINE_ALGO "reverse_rref_union_find_plus_blocked_bloom_and_mirrored_separated_annihilator_hash"
#define THREADS_MAX 8
#define NOIDX 0xFFFFFFFFU
#define WMAX 9
#define SBITS_MAX 192
#define GENS_MAX 8

typedef struct {
    uint64_t v[3];
} s192;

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
static inline uint64_t hash192(s192 s) {
    return mix64(s.v[0] ^ mix64(s.v[1] + 0x9e3779b97f4a7c15ULL) ^ mix64(s.v[2] + 0xbf58476d1ce4e5b9ULL));
}
static inline int s192_zero(s192 a) { return (a.v[0] | a.v[1] | a.v[2]) == 0ULL; }
static inline int s192_eq(s192 a, s192 b) { return a.v[0] == b.v[0] && a.v[1] == b.v[1] && a.v[2] == b.v[2]; }
static inline s192 s192_xor(s192 a, s192 b) { return (s192){{a.v[0] ^ b.v[0], a.v[1] ^ b.v[1], a.v[2] ^ b.v[2]}}; }
static inline int s192_bit(s192 a, uint32_t b) { return (int)((a.v[b / 64U] >> (b % 64U)) & 1ULL); }
static inline void s192_set(s192 *a, uint32_t b) { a->v[b / 64U] |= 1ULL << (b % 64U); }
static inline int s192_dot(s192 a, s192 b) {
    return __builtin_parityll(a.v[0] & b.v[0]) ^ __builtin_parityll(a.v[1] & b.v[1]) ^ __builtin_parityll(a.v[2] & b.v[2]);
}
static inline uint64_t s192_slice(s192 a, uint32_t off, uint32_t nbits) {
    if (nbits == 0U) return 0ULL;
    if (nbits > 64U || off >= SBITS_MAX || off + nbits > SBITS_MAX)
        fatal("s192_slice out of bounds (off=%u, nbits=%u)", off, nbits);
    uint32_t wi = off / 64U, sh = off % 64U;
    uint64_t x = a.v[wi] >> sh;
    if (sh > 0U && wi + 1U < 3U) x |= a.v[wi + 1U] << (64U - sh);
    if (nbits < 64U) x &= (1ULL << nbits) - 1ULL;
    return x;
}

static uint64_t choose_u64(uint64_t n, uint32_t k) {
    if ((uint64_t)k > n) return 0;
    unsigned __int128 r = 1;
    for (uint32_t i = 1; i <= k; i++) r = r * (unsigned __int128)(n - k + i) / (unsigned __int128)i;
    if (r > (unsigned __int128)UINT64_MAX) fatal("choose overflow");
    return (uint64_t)r;
}

static uint32_t clog2_u64(uint64_t x) {
    uint32_t b = 0;
    while (b < 63U && (1ULL << b) < x) b++;
    return b;
}

static uint64_t next_pow2(uint64_t x) {
    if (x > (1ULL << 62)) fatal("hash table size %" PRIu64 " exceeds power-of-two limit", x);
    uint64_t p = 16;
    while (p < x) p <<= 1;
    return p;
}

static uint64_t prng_step(uint64_t *s) {
    *s += 0x9e3779b97f4a7c15ULL;
    return mix64(*s);
}

static int launch_pool(void *(*fn)(void *), void *arr, size_t stride, int nt, const char *name) {
    pthread_t th[THREADS_MAX];
    int started = 0, err = 0;
    for (int i = 0; i < nt; i++) {
        int rc = pthread_create(&th[i], NULL, fn, (char *)arr + (size_t)i * stride);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_create failed for %s[%d]: %s\n", name, i, strerror(rc));
            err = 1;
            break;
        }
        started++;
    }
    for (int i = 0; i < started; i++) {
        int rc = pthread_join(th[i], NULL);
        if (rc != 0) {
            fprintf(stderr, "ERROR: pthread_join failed for %s[%d]: %s\n", name, i, strerror(rc));
            err = 1;
        }
    }
    return err ? -1 : 0;
}

/* ------------------------------------------------------------------------------------ JSON input */

static char *slurp(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) fatal("cannot open %s", path);
    if (fseek(fp, 0, SEEK_END) != 0) fatal("fseek failed");
    long n = ftell(fp);
    if (n < 0 || fseek(fp, 0, SEEK_SET) != 0) fatal("ftell/fseek failed");
    char *s = zalloc((size_t)n + 1U, 1);
    if (n > 0 && fread(s, 1, (size_t)n, fp) != (size_t)n) fatal("fread failed");
    fclose(fp);
    return s;
}

static const char *ws(const char *p) {
    while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n') p++;
    return p;
}

static const char *jfind(const char *js, const char *key) {
    char pat[128];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *p = js;
    while ((p = strstr(p, pat)) != NULL) {
        const char *q = ws(p + strlen(pat));
        if (*q == ':') return ws(q + 1);
        p += strlen(pat);
    }
    return NULL;
}

static int jint(const char *js, const char *key) {
    const char *p = jfind(js, key);
    if (!p) fatal("missing field %s", key);
    char *e = NULL;
    long v = strtol(p, &e, 10);
    if (e == p) fatal("bad int %s", key);
    return (int)v;
}

static void jstr(const char *js, const char *key, char *buf, size_t cap) {
    const char *p = jfind(js, key);
    if (!p || *p != '"') fatal("missing string %s", key);
    p++;
    size_t i = 0;
    while (*p && *p != '"') {
        if (i + 1U >= cap) fatal("string %s too long", key);
        buf[i++] = *p++;
    }
    if (*p != '"') fatal("unterminated string %s", key);
    buf[i] = '\0';
}

static uint32_t *jarr(const char *p, uint32_t *nout, const char **endp) {
    p = ws(p);
    if (*p != '[') fatal("expected '['");
    p = ws(p + 1);
    size_t cap = 64, n = 0;
    uint32_t *a = zalloc(cap, sizeof(uint32_t));
    if (*p == ']') {
        *nout = 0;
        if (endp) *endp = p + 1;
        return a;
    }
    for (;;) {
        p = ws(p);
        char *e = NULL;
        unsigned long v = strtoul(p, &e, 10);
        if (e == p) fatal("bad uint in array");
        if (n == cap) {
            cap *= 2U;
            a = realloc(a, cap * sizeof(uint32_t));
            if (!a) fatal("out of memory");
        }
        a[n++] = (uint32_t)v;
        p = ws(e);
        if (*p == ',') {
            p++;
            continue;
        }
        if (*p == ']') {
            p++;
            break;
        }
        fatal("bad array delimiter");
    }
    *nout = (uint32_t)n;
    if (endp) *endp = p;
    return a;
}

typedef struct {
    int L, r, s;
    uint32_t n_P, *P;
    uint32_t n_F, *F;
    int aut_declared;
    uint32_t n_gens;
    uint32_t gens[GENS_MAX][16];
} spec_t;

static void read_spec(const char *path, spec_t *D) {
    memset(D, 0, sizeof(*D));
    char *js = slurp(path);
    char fam[64];
    jstr(js, "family", fam, sizeof(fam));
    if (strcmp(fam, "punctured_rm") != 0) fatal("expected punctured_rm, got %s", fam);
    D->L = jint(js, "L");
    D->r = jint(js, "r");
    D->s = jfind(js, "s") ? jint(js, "s") : 0;
    if (D->L < 4 || D->L > 12 || D->r < 1 || 3 * D->r >= D->L || D->s != 0)
        fatal("invalid RM parameters L=%d r=%d s=%d", D->L, D->r, D->s);
    const char *pp = jfind(js, "points_P");
    if (!pp) fatal("missing points_P");
    D->P = jarr(pp, &D->n_P, NULL);
    uint32_t N = 1U << (uint32_t)D->L;
    uint8_t *seen = zalloc(N, 1);
    for (uint32_t i = 0; i < D->n_P; i++) {
        if (D->P[i] >= N || seen[D->P[i]]) fatal("bad or duplicate point %u", D->P[i]);
        seen[D->P[i]] = 1;
    }
    free(seen);
    const char *pf = jfind(js, "witness_flat_F");
    if (pf) {
        D->F = jarr(pf, &D->n_F, NULL);
        uint8_t *wseen = zalloc(N, 1);
        for (uint32_t i = 0; i < D->n_F; i++) {
            if (D->F[i] >= N) fatal("witness point out of range");
            if (wseen[D->F[i]]) fatal("duplicate witness point %u", D->F[i]);
            wseen[D->F[i]] = 1;
        }
        free(wseen);
    }
    const char *pg = jfind(js, "aut_generators");
    if (pg) {
        pg = ws(pg);
        if (*pg != '[') fatal("aut_generators must be list");
        pg = ws(pg + 1);
        if (*pg != ']') {
            D->aut_declared = 1;
            for (;;) {
                if (D->n_gens >= GENS_MAX) fatal("too many aut_generators");
                uint32_t gn = 0;
                const char *nxt = NULL;
                uint32_t *arr = jarr(pg, &gn, &nxt);
                if (gn != (uint32_t)D->L) fatal("generator length mismatch");
                for (uint32_t b = 0; b < (uint32_t)D->L; b++) {
                    if (arr[b] >= N) fatal("generator image out of range");
                    D->gens[D->n_gens][b] = arr[b];
                }
                free(arr);
                D->n_gens++;
                pg = ws(nxt);
                if (*pg == ',') {
                    pg++;
                    continue;
                }
                if (*pg == ']') break;
                fatal("bad aut_generators syntax");
            }
        }
    }
    free(js);
}

/* ------------------------------------------------------------------------------------ reverse-RREF builder */

typedef struct {
    uint32_t N, dim_A, k, n, r_chk;
    size_t nw;
    uint32_t *kept;
    int32_t *coord2col;
    uint64_t *G1, *G0;
} code_t;

static void build_code_reverse(const spec_t *D, code_t *C) {
    memset(C, 0, sizeof(*C));
    uint32_t N = 1U << (uint32_t)D->L;
    C->N = N;
    uint32_t *mons = zalloc(N, sizeof(uint32_t));
    uint32_t dim_A = 0;
    for (uint32_t m = N; m-- > 0U;)
        if (__builtin_popcount(m) <= D->r) mons[dim_A++] = m;
    C->dim_A = dim_A;
    if (D->n_P == 0U || D->n_P >= dim_A) fatal("k = %u out of range", D->n_P);

    size_t nwf = ((size_t)N + 63U) / 64U;
    uint64_t *mat = zalloc((size_t)dim_A * nwf, sizeof(uint64_t));
    for (uint32_t row = 0; row < dim_A; row++) {
        uint32_t m = mons[row];
        uint64_t *dst = mat + (size_t)row * nwf;
        for (uint32_t x = 0; x < N; x++)
            if ((x & m) == m) sbit(dst, x);
    }
    free(mons);

    uint32_t k = D->n_P;
    uint32_t *piv_of = zalloc(k, sizeof(uint32_t));
    uint8_t *used = zalloc(dim_A, 1);
    for (uint32_t idx = k; idx-- > 0U;) {
        uint32_t p = D->P[idx];
        uint32_t piv = NOIDX;
        for (uint32_t r = dim_A; r-- > 0U;) {
            if (!used[r] && tbit(mat + (size_t)r * nwf, p)) {
                piv = r;
                break;
            }
        }
        if (piv == NOIDX) fatal("RM(%d,%d) rank deficient on P at index %u", D->r, D->L, idx);
        used[piv] = 1;
        piv_of[idx] = piv;
        const uint64_t *pr = mat + (size_t)piv * nwf;
        for (uint32_t r = 0; r < dim_A; r++) {
            if (r != piv && tbit(mat + (size_t)r * nwf, p)) {
                uint64_t *dst = mat + (size_t)r * nwf;
                for (size_t w = 0; w < nwf; w++) dst[w] ^= pr[w];
            }
        }
    }

    for (uint32_t i = 0; i < k; i++) {
        uint32_t r = piv_of[i];
        for (uint32_t j = 0; j < k; j++)
            if (tbit(mat + (size_t)r * nwf, D->P[j]) != (i == j ? 1 : 0)) fatal("reverse-RREF G1 check failed");
    }
    for (uint32_t r = 0; r < dim_A; r++) {
        if (used[r]) continue;
        for (uint32_t j = 0; j < k; j++)
            if (tbit(mat + (size_t)r * nwf, D->P[j]) != 0) fatal("reverse-RREF G0 check failed");
    }

    uint8_t *isP = zalloc(N, 1);
    for (uint32_t i = 0; i < k; i++) isP[D->P[i]] = 1;
    C->k = k;
    C->n = N - k;
    C->r_chk = dim_A - k;
    C->nw = ((size_t)C->n + 63U) / 64U;
    C->kept = zalloc(C->n, sizeof(uint32_t));
    C->coord2col = zalloc(N, sizeof(int32_t));
    uint32_t pos = 0;
    for (uint32_t x = 0; x < N; x++) {
        if (isP[x]) C->coord2col[x] = -1;
        else {
            C->coord2col[x] = (int32_t)pos;
            C->kept[pos++] = x;
        }
    }
    free(isP);

    C->G1 = zalloc((size_t)C->k * C->nw, sizeof(uint64_t));
    C->G0 = zalloc((size_t)C->r_chk * C->nw, sizeof(uint64_t));
    for (uint32_t i = 0; i < k; i++) {
        const uint64_t *src = mat + (size_t)piv_of[i] * nwf;
        for (uint32_t j = 0; j < C->n; j++)
            if (tbit(src, C->kept[j])) sbit(C->G1 + (size_t)i * C->nw, j);
    }
    uint32_t g0r = 0;
    for (uint32_t r = 0; r < dim_A; r++) {
        if (used[r]) continue;
        const uint64_t *src = mat + (size_t)r * nwf;
        for (uint32_t j = 0; j < C->n; j++)
            if (tbit(src, C->kept[j])) sbit(C->G0 + (size_t)g0r * C->nw, j);
        g0r++;
    }
    if (g0r != C->r_chk) fatal("G0 row count mismatch");
    free(used);
    free(piv_of);
    free(mat);
}

/* ------------------------------------------------------------------------------------ union-find automorphisms */

typedef struct {
    uint32_t rank;
    size_t nw;
    uint32_t *piv;
    uint64_t *basis;
} rref_sp_t;

static void rref_build_hi(rref_sp_t *R, const uint64_t *rows, uint32_t nrows, size_t nw) {
    R->nw = nw;
    R->piv = zalloc(nrows, sizeof(uint32_t));
    R->basis = zalloc((size_t)nrows * nw, sizeof(uint64_t));
    R->rank = 0;
    uint64_t *tmp = zalloc(nw, sizeof(uint64_t));
    for (uint32_t r = 0; r < nrows; r++) {
        memcpy(tmp, rows + (size_t)r * nw, nw * sizeof(uint64_t));
        for (uint32_t i = 0; i < R->rank; i++)
            if (tbit(tmp, R->piv[i]))
                for (size_t w = 0; w < nw; w++) tmp[w] ^= R->basis[(size_t)i * nw + w];
        uint32_t p = NOIDX;
        for (size_t w = nw; w-- > 0U;) {
            if (tmp[w]) {
                p = (uint32_t)(w * 64U + (size_t)(63 - __builtin_clzll(tmp[w])));
                break;
            }
        }
        if (p != NOIDX) {
            for (uint32_t i = 0; i < R->rank; i++)
                if (tbit(R->basis + (size_t)i * nw, p))
                    for (size_t w = 0; w < nw; w++) R->basis[(size_t)i * nw + w] ^= tmp[w];
            R->piv[R->rank] = p;
            memcpy(R->basis + (size_t)R->rank * nw, tmp, nw * sizeof(uint64_t));
            R->rank++;
        }
    }
    free(tmp);
}

static int rref_contains(const rref_sp_t *R, const uint64_t *v) {
    uint64_t *rec = zalloc(R->nw, sizeof(uint64_t));
    for (uint32_t i = 0; i < R->rank; i++)
        if (tbit(v, R->piv[i]))
            for (size_t w = 0; w < R->nw; w++) rec[w] ^= R->basis[(size_t)i * R->nw + w];
    int ok = (memcmp(rec, v, R->nw * sizeof(uint64_t)) == 0);
    free(rec);
    return ok;
}

static uint32_t uf_find(uint32_t *par, uint32_t x) {
    while (par[x] != x) {
        par[x] = par[par[x]];
        x = par[x];
    }
    return x;
}

static inline uint32_t apply_lin_map(const uint32_t *imgs, int L, uint32_t x) {
    uint32_t y = 0;
    for (int b = 0; b < L; b++)
        if ((x >> (uint32_t)b) & 1U) y ^= imgs[b];
    return y;
}

/* Mirrored anchor-last order: P_rest = {0 .. n - O - 1}, P_anch = {n - O .. n - 1}. */
typedef struct {
    int verified;
    uint32_t order, n_orbits, max_orbit;
    uint32_t *canon_pos2col;
    uint32_t *mir_pos2col;
    uint32_t *mir_anchor_pos;
    uint8_t *mir_is_anchor;
} grp_t;

typedef struct {
    uint32_t sz, rep, root;
} uf_orb_t;

static int uf_orb_cmp(const void *a, const void *b) {
    const uf_orb_t *x = (const uf_orb_t *)a, *y = (const uf_orb_t *)b;
    if (x->sz != y->sz) return x->sz > y->sz ? -1 : 1;
    return x->rep < y->rep ? -1 : (x->rep > y->rep ? 1 : 0);
}

static void verify_group_uf(const spec_t *D, const code_t *C, grp_t *G) {
    memset(G, 0, sizeof(*G));
    uint32_t n = C->n, N = C->N;
    G->canon_pos2col = zalloc(n, sizeof(uint32_t));
    G->mir_pos2col = zalloc(n, sizeof(uint32_t));
    G->mir_is_anchor = zalloc(n, 1);
    if (!D->aut_declared || D->n_gens == 0U) {
        G->order = 1U;
        G->n_orbits = n;
        G->max_orbit = 1U;
        G->mir_anchor_pos = zalloc(n, sizeof(uint32_t));
        for (uint32_t i = 0; i < n; i++) {
            G->canon_pos2col[i] = i;
            G->mir_pos2col[n - 1U - i] = i;
            G->mir_anchor_pos[i] = n - 1U - i;
            G->mir_is_anchor[n - 1U - i] = 1;
        }
        return;
    }

    uint32_t Ntot = C->k + C->r_chk;
    uint64_t *Gall = zalloc((size_t)Ntot * C->nw, sizeof(uint64_t));
    memcpy(Gall, C->G1, (size_t)C->k * C->nw * sizeof(uint64_t));
    memcpy(Gall + (size_t)C->k * C->nw, C->G0, (size_t)C->r_chk * C->nw * sizeof(uint64_t));
    rref_sp_t R0, Rall;
    rref_build_hi(&R0, C->G0, C->r_chk, C->nw);
    rref_build_hi(&Rall, Gall, Ntot, C->nw);
    if (R0.rank != C->r_chk || Rall.rank != Ntot) fatal("rank deficiency in G0 or [G1; G0]");

    uint32_t *gperm[GENS_MAX];
    uint64_t *prow = zalloc(C->nw, sizeof(uint64_t));
    for (uint32_t g = 0; g < D->n_gens; g++) {
        uint8_t *seen = zalloc(N, 1);
        gperm[g] = zalloc(n, sizeof(uint32_t));
        for (uint32_t x = 0; x < N; x++) {
            uint32_t y = apply_lin_map(D->gens[g], D->L, x);
            if (seen[y]) fatal("generator %u is not bijective", g);
            seen[y] = 1;
            int32_t cx = C->coord2col[x], cy = C->coord2col[y];
            if ((cx < 0) != (cy < 0)) fatal("generator %u does not fix P", g);
            if (cx >= 0) gperm[g][(uint32_t)cx] = (uint32_t)cy;
        }
        free(seen);
        for (uint32_t r = 0; r < C->r_chk; r++) {
            memset(prow, 0, C->nw * sizeof(uint64_t));
            const uint64_t *src = C->G0 + (size_t)r * C->nw;
            for (uint32_t j = 0; j < n; j++)
                if (tbit(src, j)) sbit(prow, gperm[g][j]);
            if (!rref_contains(&R0, prow)) fatal("generator %u fails G0 invariance", g);
        }
        for (uint32_t r = 0; r < Ntot; r++) {
            memset(prow, 0, C->nw * sizeof(uint64_t));
            const uint64_t *src = Gall + (size_t)r * C->nw;
            for (uint32_t j = 0; j < n; j++)
                if (tbit(src, j)) sbit(prow, gperm[g][j]);
            if (!rref_contains(&Rall, prow)) fatal("generator %u fails [G1; G0] invariance", g);
        }
    }
    free(prow);
    free(R0.piv);
    free(R0.basis);
    free(Rall.piv);
    free(Rall.basis);
    free(Gall);

    uint32_t max_g = 10000U;
    uint32_t *elems = zalloc((size_t)max_g * (size_t)n, sizeof(uint32_t));
    uint64_t *fp = zalloc(max_g, sizeof(uint64_t));
    uint32_t cnt = 1U;
    for (uint32_t j = 0; j < n; j++) elems[j] = j;
    {
        uint64_t h = 0;
        for (uint32_t j = 0; j < n; j++) h = mix64(h ^ ((uint64_t)elems[j] + 0x9e3779b97f4a7c15ULL * j));
        fp[0] = h;
    }
    uint32_t *tmp = zalloc(n, sizeof(uint32_t));
    for (uint32_t a = 0; a < cnt; a++) {
        const uint32_t *cur = elems + (size_t)a * (size_t)n;
        for (uint32_t g = 0; g < D->n_gens; g++) {
            uint64_t h = 0;
            for (uint32_t j = 0; j < n; j++) {
                tmp[j] = gperm[g][cur[j]];
                h = mix64(h ^ ((uint64_t)tmp[j] + 0x9e3779b97f4a7c15ULL * j));
            }
            int dup = 0;
            for (uint32_t u = 0; u < cnt; u++) {
                if (fp[u] == h && memcmp(elems + (size_t)u * (size_t)n, tmp, (size_t)n * sizeof(uint32_t)) == 0) {
                    dup = 1;
                    break;
                }
            }
            if (!dup) {
                if (cnt >= max_g) fatal("group order exceeds %u", max_g);
                memcpy(elems + (size_t)cnt * (size_t)n, tmp, (size_t)n * sizeof(uint32_t));
                fp[cnt] = h;
                cnt++;
            }
        }
    }
    free(tmp);
    free(fp);
    free(elems);
    G->order = cnt;

    uint32_t *par = zalloc(n, sizeof(uint32_t));
    for (uint32_t j = 0; j < n; j++) par[j] = j;
    for (uint32_t g = 0; g < D->n_gens; g++) {
        for (uint32_t j = 0; j < n; j++) {
            uint32_t ra = uf_find(par, j), rb = uf_find(par, gperm[g][j]);
            if (ra != rb) {
                if (ra < rb) par[rb] = ra;
                else par[ra] = rb;
            }
        }
        free(gperm[g]);
    }
    uint32_t *sz = zalloc(n, sizeof(uint32_t));
    for (uint32_t j = 0; j < n; j++) sz[uf_find(par, j)]++;
    uf_orb_t *orbs = zalloc(n, sizeof(uf_orb_t));
    uint32_t norb = 0;
    for (uint32_t j = 0; j < n; j++) {
        if (sz[j]) {
            orbs[norb++] = (uf_orb_t){sz[j], j, j};
            if (sz[j] > G->max_orbit) G->max_orbit = sz[j];
        }
    }
    qsort(orbs, norb, sizeof(uf_orb_t), uf_orb_cmp);
    G->n_orbits = norb;
    uint8_t *is_rep = zalloc(n, 1);
    for (uint32_t r = 0; r < norb; r++) {
        G->canon_pos2col[r] = orbs[r].rep;
        is_rep[orbs[r].rep] = 1;
    }
    uint32_t rest_pos = norb;
    for (uint32_t j = 0; j < n; j++)
        if (!is_rep[j]) G->canon_pos2col[rest_pos++] = j;
    for (uint32_t p = 0; p < n; p++) G->mir_pos2col[n - 1U - p] = G->canon_pos2col[p];
    G->mir_anchor_pos = zalloc(norb, sizeof(uint32_t));
    for (uint32_t r = 0; r < norb; r++) {
        uint32_t mp = n - 1U - r;
        G->mir_anchor_pos[r] = mp;
        G->mir_is_anchor[mp] = 1;
    }
    free(is_rep);
    free(orbs);
    free(sz);
    free(par);
    G->verified = 1;
}

/* ------------------------------------------------------------------------------------ moments (l < i < j) */

typedef struct {
    int passed;
    uint32_t rows;
    uint64_t singles_checked, singles_bad, pairs_checked, pairs_bad, triples_checked, triples_bad;
    double sec;
} mom_t;

typedef struct {
    const uint64_t *Gall, *cols;
    uint32_t Ntot, n;
    size_t nw, nwr;
    atomic_uint *next_j;
    uint64_t pairs_checked, pairs_bad, triples_checked, triples_bad;
    int done;
} hmom_thr_t;

static void *hash_moment_worker(void *arg) {
    hmom_thr_t *T = (hmom_thr_t *)arg;
    uint64_t *acc = zalloc(T->nwr, sizeof(uint64_t));
    for (;;) {
        uint32_t j = atomic_fetch_add(T->next_j, 1U);
        if (j >= T->Ntot) break;
        const uint64_t *rj = T->Gall + (size_t)j * T->nw;
        for (uint32_t i = 0; i < j; i++) {
            const uint64_t *ri = T->Gall + (size_t)i * T->nw;
            uint32_t wt = 0;
            memset(acc, 0, T->nwr * sizeof(uint64_t));
            for (size_t w = 0; w < T->nw; w++) {
                uint64_t m = ri[w] & rj[w];
                wt += (uint32_t)__builtin_popcountll(m);
                while (m) {
                    uint32_t b = (uint32_t)__builtin_ctzll(m);
                    size_t col = w * 64U + (size_t)b;
                    for (size_t u = 0; u < T->nwr; u++) acc[u] ^= T->cols[col * T->nwr + u];
                    m &= m - 1ULL;
                }
            }
            T->pairs_checked++;
            if (wt & 1U) T->pairs_bad++;
            for (uint32_t l = 0; l < i; l++) {
                T->triples_checked++;
                if (tbit(acc, l)) T->triples_bad++;
            }
        }
    }
    free(acc);
    T->done = 1;
    return NULL;
}

static void check_moments_hash(const code_t *C, int nt, mom_t *M) {
    double t0 = wall();
    memset(M, 0, sizeof(*M));
    uint32_t Ntot = C->k + C->r_chk;
    M->rows = Ntot;
    uint64_t *Gall = zalloc((size_t)Ntot * C->nw, sizeof(uint64_t));
    memcpy(Gall, C->G1, (size_t)C->k * C->nw * sizeof(uint64_t));
    memcpy(Gall + (size_t)C->k * C->nw, C->G0, (size_t)C->r_chk * C->nw * sizeof(uint64_t));
    for (uint32_t i = 0; i < Ntot; i++) {
        uint32_t wt = 0;
        for (size_t w = 0; w < C->nw; w++) wt += (uint32_t)__builtin_popcountll(Gall[(size_t)i * C->nw + w]);
        M->singles_checked++;
        if ((wt & 1U) != (i < C->k ? 1U : 0U)) M->singles_bad++;
    }
    size_t nwr = ((size_t)Ntot + 63U) / 64U;
    uint64_t *cols = zalloc((size_t)C->n * nwr, sizeof(uint64_t));
    for (uint32_t i = 0; i < Ntot; i++)
        for (uint32_t j = 0; j < C->n; j++)
            if (tbit(Gall + (size_t)i * C->nw, j)) sbit(cols + (size_t)j * nwr, i);

    atomic_uint next_j;
    atomic_init(&next_j, 0U);
    hmom_thr_t thr[THREADS_MAX];
    memset(thr, 0, sizeof(thr));
    for (int t = 0; t < nt; t++) {
        thr[t].Gall = Gall;
        thr[t].cols = cols;
        thr[t].Ntot = Ntot;
        thr[t].n = C->n;
        thr[t].nw = C->nw;
        thr[t].nwr = nwr;
        thr[t].next_j = &next_j;
    }
    if (launch_pool(hash_moment_worker, thr, sizeof(hmom_thr_t), nt, "hash_moment_worker") != 0)
        fatal("moment workers failed");
    for (int t = 0; t < nt; t++) {
        if (!thr[t].done) fatal("hash_moment_worker[%d] incomplete", t);
        M->pairs_checked += thr[t].pairs_checked;
        M->pairs_bad += thr[t].pairs_bad;
        M->triples_checked += thr[t].triples_checked;
        M->triples_bad += thr[t].triples_bad;
    }
    free(cols);
    free(Gall);
    M->passed = (M->singles_bad == 0 && M->pairs_bad == 0 && M->triples_bad == 0);
    M->sec = wall() - t0;
}

/* ------------------------------------------------------------------------------------ syndrome basis (top-bit) */

static int mat_full_rank(const s192 *M, uint32_t sbits) {
    s192 w[SBITS_MAX];
    memcpy(w, M, (size_t)sbits * sizeof(s192));
    uint32_t rk = 0;
    for (uint32_t bit = sbits; bit-- > 0U && rk < sbits;) {
        uint32_t p = rk;
        while (p < sbits && !s192_bit(w[p], bit)) p++;
        if (p == sbits) return 0;
        s192 t = w[p];
        w[p] = w[rk];
        w[rk] = t;
        for (uint32_t q = 0; q < sbits; q++)
            if (q != rk && s192_bit(w[q], bit)) w[q] = s192_xor(w[q], w[rk]);
        rk++;
    }
    return rk == sbits;
}

static void apply_mat(const s192 *M, uint32_t sbits, const s192 *in, uint32_t m, s192 *out) {
    for (uint32_t c = 0; c < m; c++) {
        s192 o = {{0, 0, 0}};
        for (uint32_t i = 0; i < sbits; i++)
            if (s192_dot(M[i], in[c])) s192_set(&o, i);
        out[c] = o;
    }
}

static void mix_basis_hash(const s192 *in, uint32_t m, uint32_t sbits, uint64_t seed, s192 *out) {
    s192 M[SBITS_MAX];
    uint64_t wm[3];
    for (int q = 0; q < 3; q++) {
        uint32_t lo = (uint32_t)(q * 64);
        wm[q] = sbits <= lo ? 0ULL : (sbits >= lo + 64U ? ~0ULL : ((1ULL << (sbits - lo)) - 1ULL));
    }
    for (uint32_t att = 0;; att++) {
        if (att > 2000U) fatal("invertible mix failed");
        uint64_t st = seed ^ (0x517cc1b727220a95ULL * (uint64_t)(att + 1U));
        for (uint32_t i = 0; i < sbits; i++) {
            M[i].v[0] = prng_step(&st) & wm[0];
            M[i].v[1] = prng_step(&st) & wm[1];
            M[i].v[2] = prng_step(&st) & wm[2];
        }
        if (mat_full_rank(M, sbits)) break;
    }
    apply_mat(M, sbits, in, m, out);
}

/* Annihilates P_anch = positions {R .. m - 1} on the TOP `need_zero` bits (sbits - need_zero .. sbits - 1). */
static void build_top_annihilator(const s192 *in, uint32_t m, uint32_t sbits, uint32_t R, uint32_t need_zero,
                                  uint64_t seed, s192 *out, uint32_t *nd_out) {
    s192 rref[SBITS_MAX];
    uint32_t pcol[SBITS_MAX];
    uint8_t is_p[SBITS_MAX];
    memset(is_p, 0, sizeof(is_p));
    uint32_t rk = 0;
    for (uint32_t i = R; i < m; i++) {
        s192 v = in[i];
        for (uint32_t r = 0; r < rk; r++)
            if (s192_bit(v, pcol[r])) v = s192_xor(v, rref[r]);
        uint32_t pc = NOIDX;
        for (uint32_t b = sbits; b-- > 0U;)
            if (s192_bit(v, b)) {
                pc = b;
                break;
            }
        if (pc != NOIDX) {
            for (uint32_t r = 0; r < rk; r++)
                if (s192_bit(rref[r], pc)) rref[r] = s192_xor(rref[r], v);
            rref[rk] = v;
            pcol[rk] = pc;
            is_p[pc] = 1;
            rk++;
        }
    }
    uint32_t nd = sbits - rk;
    if (nd < need_zero) fatal("nullspace dim %u < need %u", nd, need_zero);

    s192 nb[SBITS_MAX];
    uint32_t ni = 0;
    for (uint32_t f = 0; f < sbits; f++) {
        if (is_p[f]) continue;
        s192 v = {{0, 0, 0}};
        s192_set(&v, f);
        for (uint32_t r = 0; r < rk; r++)
            if (s192_bit(rref[r], f)) s192_set(&v, pcol[r]);
        for (uint32_t i = R; i < m; i++)
            if (s192_dot(v, in[i])) fatal("nullspace orthogonality failed");
        nb[ni++] = v;
    }

    s192 Rmat[SBITS_MAX];
    uint64_t wm[3];
    for (int q = 0; q < 3; q++) {
        uint32_t lo = (uint32_t)(q * 64);
        wm[q] = nd <= lo ? 0ULL : (nd >= lo + 64U ? ~0ULL : ((1ULL << (nd - lo)) - 1ULL));
    }
    for (uint32_t att = 0;; att++) {
        if (att > 2000U) fatal("nullspace mix failed");
        uint64_t st = seed ^ (0x94d049bb133111ebULL * (uint64_t)(att + 1U));
        for (uint32_t i = 0; i < nd; i++) {
            Rmat[i].v[0] = prng_step(&st) & wm[0];
            Rmat[i].v[1] = prng_step(&st) & wm[1];
            Rmat[i].v[2] = prng_step(&st) & wm[2];
        }
        if (mat_full_rank(Rmat, nd)) break;
    }

    s192 M[SBITS_MAX];
    for (uint32_t r = 0; r < rk; r++) {
        s192 row = {{0, 0, 0}};
        s192_set(&row, pcol[r]);
        M[r] = row;
    }
    for (uint32_t i = 0; i < nd; i++) {
        s192 row = {{0, 0, 0}};
        for (uint32_t j = 0; j < nd; j++)
            if (s192_bit(Rmat[i], j)) row = s192_xor(row, nb[j]);
        M[rk + i] = row;
    }
    if (!mat_full_rank(M, sbits)) fatal("top annihilator matrix singular");
    apply_mat(M, sbits, in, m, out);

    uint32_t zoff = sbits - need_zero;
    for (uint32_t i = R; i < m; i++) {
        s192 a = out[i];
        for (uint32_t b = zoff; b < sbits; b++)
            if (s192_bit(a, b)) fatal("anchor %u has nonzero top annihilated bit %u", i, b);
    }
    if (nd_out) *nd_out = nd;
}

/* ------------------------------------------------------------------------------------ anchor subset hash tables */

typedef struct {
    s192 syn;
    uint64_t ids; /* packed 16-bit mirrored positions in P_anch = {R .. m-1} */
    uint32_t next;
} hnode_t;

typedef struct {
    hnode_t *nodes[5];
    uint32_t *head[5];
    uint32_t mask[5], cnt[5];
} anch_hash_t;

static void anch_hash_add(anch_hash_t *AH, int r, uint32_t idx, s192 s, uint64_t ids) {
    uint32_t hb = (uint32_t)hash192(s) & AH->mask[r];
    AH->nodes[r][idx] = (hnode_t){s, ids, AH->head[r][hb]};
    AH->head[r][hb] = idx;
}

static void build_anch_hashes(const s192 *syn, uint32_t R, uint32_t m, anch_hash_t *AH) {
    memset(AH, 0, sizeof(*AH));
    uint32_t O = m - R;
    uint64_t cnts[5] = {0ULL, 0ULL, 0ULL, 0ULL, 0ULL};
    uint64_t hszs[5] = {0ULL, 0ULL, 0ULL, 0ULL, 0ULL};
    for (int r = 1; r <= 4; r++) {
        uint64_t c = choose_u64(O, (uint32_t)r);
        if (c > (uint64_t)(NOIDX - 1U) || c > (uint64_t)((1ULL << 30) - 8ULL))
            fatal("anchor hash count C(%u, %d) = %" PRIu64 " exceeds supported 32-bit index limit", O, r, c);
        uint64_t hsz = next_pow2(c * 2ULL + 16ULL);
        if (hsz > (1ULL << 31) || c > (uint64_t)(SIZE_MAX / sizeof(hnode_t)) || hsz > (uint64_t)(SIZE_MAX / sizeof(uint32_t)))
            fatal("anchor hash table size %" PRIu64 " exceeds supported limit (O=%u, r=%d)", hsz, O, r);
        cnts[r] = c;
        hszs[r] = hsz;
    }
    for (int r = 1; r <= 4; r++) {
        AH->cnt[r] = (uint32_t)cnts[r];
        AH->mask[r] = (uint32_t)(hszs[r] - 1ULL);
        AH->nodes[r] = zalloc(cnts[r] ? (size_t)cnts[r] : 1U, sizeof(hnode_t));
        AH->head[r] = zalloc((size_t)hszs[r], sizeof(uint32_t));
        for (size_t i = 0; i < (size_t)hszs[r]; i++) AH->head[r][i] = NOIDX;
    }
    uint32_t p1 = 0, p2 = 0, p3 = 0, p4 = 0;
    for (uint32_t i = R; i < m; i++) {
        anch_hash_add(AH, 1, p1++, syn[i], (uint64_t)i);
        for (uint32_t j = i + 1U; j < m; j++) {
            s192 s2 = s192_xor(syn[i], syn[j]);
            uint64_t id2 = (uint64_t)i | ((uint64_t)j << 16);
            anch_hash_add(AH, 2, p2++, s2, id2);
            for (uint32_t k = j + 1U; k < m; k++) {
                s192 s3 = s192_xor(s2, syn[k]);
                uint64_t id3 = id2 | ((uint64_t)k << 32);
                anch_hash_add(AH, 3, p3++, s3, id3);
                for (uint32_t l = k + 1U; l < m; l++) {
                    anch_hash_add(AH, 4, p4++, s192_xor(s3, syn[l]), id3 | ((uint64_t)l << 48));
                }
            }
        }
    }
}

static void free_anch_hashes(anch_hash_t *AH) {
    for (int r = 1; r <= 4; r++) {
        free(AH->nodes[r]);
        free(AH->head[r]);
    }
}

/* ------------------------------------------------------------------------------------ search structures */

typedef struct {
    uint32_t m, sbits;
    const uint64_t *labels;
    size_t nw_lbl;
    const uint32_t *pos2col;
    uint32_t n_anchor;
    const uint32_t *anchor_pos;
    const uint8_t *is_anchor;
    s192 *syn;
    /* active column slice [0 .. col_hi - 1] (m in standard mode, R = m - O in ann_mode) */
    uint32_t col_hi;
    uint32_t B, NB, key_bits, key_off, pass_off;
    uint64_t *skey;
    uint32_t *sbeta, *sstart, *sidx;
    size_t n_pairs;
    uint32_t *bstart;
    uint64_t *pk;
    uint16_t *pi, *pj;
    /* search config */
    int t, qlo, qhi, self_q, tampered;
    int ann_mode;
    const anch_hash_t *AH;
    uint32_t fwmask;
    /* raw recheck */
    const uint64_t *raw_rows;
    uint32_t raw_n_rows;
    size_t raw_nw;
} hctx_t;

typedef struct {
    uint64_t acc[WMAX + 1], harm[WMAX + 1];
    int has_wit[WMAX + 1];
    uint32_t wit[WMAX + 1][WMAX];
} hcnt_t;

static void hpairs_free(hctx_t *H) {
    free(H->skey);
    free(H->sbeta);
    free(H->sstart);
    free(H->sidx);
    free(H->bstart);
    free(H->pk);
    free(H->pi);
    free(H->pj);
    H->skey = NULL;
    H->sbeta = NULL;
    H->sstart = NULL;
    H->sidx = NULL;
    H->bstart = NULL;
    H->pk = NULL;
    H->pi = NULL;
    H->pj = NULL;
}

static void hpairs_build(hctx_t *H, uint32_t col_hi, uint32_t B, uint32_t key_bits) {
    if (B == 0U || B > 24U || B > H->sbits) fatal("invalid pass bits %u for sbits %u", B, H->sbits);
    if (key_bits > 64U || B + key_bits > H->sbits)
        fatal("invalid key bits %u for pass bits %u and sbits %u", key_bits, B, H->sbits);
    uint32_t m = H->m, NB = 1U << B;
    H->col_hi = col_hi;
    H->B = B;
    H->NB = NB;
    H->key_bits = key_bits;
    H->pass_off = H->sbits - B;
    H->key_off = H->sbits - B - key_bits;
    H->skey = zalloc(m, sizeof(uint64_t));
    H->sbeta = zalloc(m, sizeof(uint32_t));
    for (uint32_t p = 0; p < m; p++) {
        H->sbeta[p] = (uint32_t)s192_slice(H->syn[p], H->pass_off, B);
        H->skey[p] = key_bits ? s192_slice(H->syn[p], H->key_off, key_bits) : 0ULL;
    }
    H->sstart = zalloc((size_t)NB + 1U, sizeof(uint32_t));
    H->sidx = zalloc(col_hi ? col_hi : 1U, sizeof(uint32_t));
    for (uint32_t p = 0; p < col_hi; p++) H->sstart[H->sbeta[p] + 1U]++;
    for (uint32_t b = 0; b < NB; b++) H->sstart[b + 1U] += H->sstart[b];
    uint32_t *cur = zalloc(NB, sizeof(uint32_t));
    memcpy(cur, H->sstart, (size_t)NB * sizeof(uint32_t));
    for (uint32_t p = 0; p < col_hi; p++) H->sidx[cur[H->sbeta[p]]++] = p;

    size_t np = (size_t)col_hi * (size_t)(col_hi > 0U ? col_hi - 1U : 0U) / 2U;
    if (np >= 0xFFFFFFFFULL) fatal("too many pairs");
    H->n_pairs = np;
    H->bstart = zalloc((size_t)NB + 1U, sizeof(uint32_t));
    for (uint32_t j = 0; j < col_hi; j++)
        for (uint32_t i = 0; i < j; i++) H->bstart[(H->sbeta[i] ^ H->sbeta[j]) + 1U]++;
    for (uint32_t b = 0; b < NB; b++) H->bstart[b + 1U] += H->bstart[b];
    memcpy(cur, H->bstart, (size_t)NB * sizeof(uint32_t));
    H->pk = zalloc(np ? np : 1U, sizeof(uint64_t));
    H->pi = zalloc(np ? np : 1U, sizeof(uint16_t));
    H->pj = zalloc(np ? np : 1U, sizeof(uint16_t));
    for (uint32_t j = 0; j < col_hi; j++) {
        for (uint32_t i = 0; i < j; i++) {
            uint32_t idx = cur[H->sbeta[i] ^ H->sbeta[j]]++;
            H->pk[idx] = H->skey[i] ^ H->skey[j];
            H->pi[idx] = (uint16_t)i;
            H->pj[idx] = (uint16_t)j;
        }
    }
    free(cur);
}

static int h_is_harmful(const hctx_t *H, const uint32_t *pos, int cnt) {
    for (size_t w = 0; w < H->nw_lbl; w++) {
        uint64_t x = 0;
        for (int a = 0; a < cnt; a++) x ^= H->labels[(size_t)H->pos2col[pos[a]] * H->nw_lbl + w];
        if (x) return 1;
    }
    return 0;
}

static void h_recheck_raw(const hctx_t *H, const uint32_t *pos, int cnt) {
    if (H->tampered || !H->raw_rows) return;
    for (uint32_t r = 0; r < H->raw_n_rows; r++) {
        const uint64_t *row = H->raw_rows + (size_t)r * H->raw_nw;
        int par = 0;
        for (int a = 0; a < cnt; a++) par ^= tbit(row, H->pos2col[pos[a]]);
        if (par) fatal("raw G0 recheck failed at row %u", r);
    }
}

static void h_record(const hctx_t *H, hcnt_t *C, int w, const uint32_t *pos) {
    h_recheck_raw(H, pos, w);
    C->acc[w]++;
    if (h_is_harmful(H, pos, w)) {
        C->harm[w]++;
        if (!C->has_wit[w]) {
            C->has_wit[w] = 1;
            for (int a = 0; a < w; a++) C->wit[w][a] = H->pos2col[pos[a]];
        }
    }
}

/* Match all r-subsets (1 <= r <= 8) of P_anch with syndrome == target via chained hash tables AH. */
static void h_match_anch_r(const hctx_t *H, hcnt_t *C, int r, s192 target, const uint32_t *r_pos, int u) {
    const anch_hash_t *AH = H->AH;
    uint32_t pos[WMAX];
    if (r <= 4) {
        uint32_t hb = (uint32_t)hash192(target) & AH->mask[r];
        for (uint32_t idx = AH->head[r][hb]; idx != NOIDX; idx = AH->nodes[r][idx].next) {
            if (!s192_eq(AH->nodes[r][idx].syn, target)) continue;
            uint64_t ids = AH->nodes[r][idx].ids;
            for (int a = 0; a < u; a++) pos[a] = r_pos[a];
            for (int a = 0; a < r; a++) pos[u + a] = (uint32_t)((ids >> (16 * a)) & 0xFFFFU);
            h_record(H, C, r + u, pos);
        }
        return;
    }
    int rlo = r - 4;
    for (uint32_t i = 0; i < AH->cnt[rlo]; i++) {
        uint64_t lid = AH->nodes[rlo][i].ids;
        uint32_t lmax = (uint32_t)((lid >> (16 * (rlo - 1))) & 0xFFFFU);
        s192 need = s192_xor(target, AH->nodes[rlo][i].syn);
        uint32_t hb = (uint32_t)hash192(need) & AH->mask[4];
        for (uint32_t idx = AH->head[4][hb]; idx != NOIDX; idx = AH->nodes[4][idx].next) {
            if (!s192_eq(AH->nodes[4][idx].syn, need)) continue;
            uint64_t hid = AH->nodes[4][idx].ids;
            if ((uint32_t)(hid & 0xFFFFU) <= lmax) continue;
            for (int a = 0; a < u; a++) pos[a] = r_pos[a];
            for (int a = 0; a < rlo; a++) pos[u + a] = (uint32_t)((lid >> (16 * a)) & 0xFFFFU);
            for (int a = 0; a < 4; a++) pos[u + rlo + a] = (uint32_t)((hid >> (16 * a)) & 0xFFFFU);
            h_record(H, C, r + u, pos);
        }
    }
}

/* ------------------------------------------------------------------------------------ weights 1..4 (hash tables) */

static void low_weights_hash(const hctx_t *H, int maxw, hcnt_t *C) {
    uint32_t m = H->m, pos[4];
    for (uint32_t p = 0; p < m; p++)
        if (s192_zero(H->syn[p])) {
            pos[0] = p;
            h_record(H, C, 1, pos);
        }
    if (maxw < 2) return;

    uint64_t ssz = next_pow2((uint64_t)m * 2ULL);
    if (ssz > (1ULL << 31)) fatal("single hash table size exceeds limit");
    uint32_t smask = (uint32_t)(ssz - 1ULL);
    uint32_t *shead = zalloc((size_t)ssz, sizeof(uint32_t));
    uint32_t *snext = zalloc(m, sizeof(uint32_t));
    for (size_t i = 0; i < (size_t)ssz; i++) shead[i] = NOIDX;
    for (uint32_t p = 0; p < m; p++) {
        uint32_t b = (uint32_t)hash192(H->syn[p]) & smask;
        for (uint32_t q = shead[b]; q != NOIDX; q = snext[q]) {
            if (s192_eq(H->syn[p], H->syn[q])) {
                pos[0] = q;
                pos[1] = p;
                h_record(H, C, 2, pos);
            }
        }
        snext[p] = shead[b];
        shead[b] = p;
    }
    if (maxw < 3) {
        free(shead);
        free(snext);
        return;
    }

    hcnt_t raw;
    memset(&raw, 0, sizeof(raw));
    for (uint32_t i = 0; i < m; i++) {
        for (uint32_t j = i + 1U; j < m; j++) {
            s192 s = s192_xor(H->syn[i], H->syn[j]);
            uint32_t b = (uint32_t)hash192(s) & smask;
            for (uint32_t q = shead[b]; q != NOIDX; q = snext[q]) {
                if (q != i && q != j && s192_eq(H->syn[q], s)) {
                    pos[0] = i;
                    pos[1] = j;
                    pos[2] = q;
                    h_record(H, &raw, 3, pos);
                }
            }
        }
    }
    free(shead);
    free(snext);
    if (raw.acc[3] % 3U || raw.harm[3] % 3U) fatal("w3 split count not divisible by 3");
    C->acc[3] = raw.acc[3] / 3U;
    C->harm[3] = raw.harm[3] / 3U;
    C->has_wit[3] = raw.has_wit[3];
    memcpy(C->wit[3], raw.wit[3], sizeof(raw.wit[3]));
    if (maxw < 4) return;

    uint32_t maxblk = 0;
    for (uint32_t b = 0; b < H->NB; b++)
        if (H->bstart[b + 1U] - H->bstart[b] > maxblk) maxblk = H->bstart[b + 1U] - H->bstart[b];
    uint64_t psz = next_pow2((uint64_t)maxblk * 2ULL + 16ULL);
    if (psz > (1ULL << 31)) fatal("w4 pair hash table size exceeds limit");
    uint32_t pmask = (uint32_t)(psz - 1ULL);
    uint32_t *phead = zalloc((size_t)psz, sizeof(uint32_t));
    uint32_t *pnext = zalloc(maxblk ? maxblk : 1U, sizeof(uint32_t));
    for (uint32_t b = 0; b < H->NB; b++) {
        uint32_t bs = H->bstart[b], len = H->bstart[b + 1U] - bs;
        for (size_t i = 0; i < (size_t)psz; i++) phead[i] = NOIDX;
        for (uint32_t u = 0; u < len; u++) {
            uint32_t idx = bs + u;
            uint32_t i1 = H->pi[idx], j1 = H->pj[idx];
            s192 s1 = s192_xor(H->syn[i1], H->syn[j1]);
            uint32_t hb = (uint32_t)hash192(s1) & pmask;
            for (uint32_t v = phead[hb]; v != NOIDX; v = pnext[v]) {
                uint32_t idx2 = bs + v;
                uint32_t i2 = H->pi[idx2], j2 = H->pj[idx2];
                if (i1 == i2 || i1 == j2 || j1 == i2 || j1 == j2) continue;
                if (s192_eq(s1, s192_xor(H->syn[i2], H->syn[j2]))) {
                    pos[0] = i1;
                    pos[1] = j1;
                    pos[2] = i2;
                    pos[3] = j2;
                    h_record(H, &raw, 4, pos);
                }
            }
            pnext[u] = phead[hb];
            phead[hb] = u;
        }
    }
    free(phead);
    free(pnext);
    if (raw.acc[4] % 3U || raw.harm[4] % 3U) fatal("w4 split count not divisible by 3");
    C->acc[4] = raw.acc[4] / 3U;
    C->harm[4] = raw.harm[4] / 3U;
    C->has_wit[4] = raw.has_wit[4];
    memcpy(C->wit[4], raw.wit[4], sizeof(raw.wit[4]));
}

/* ------------------------------------------------------------------------------------ Bloom + hash workers */

typedef struct {
    uint64_t key;
    s192 syn;
    uint32_t pa, ks, p0, p1; /* in ann_mode: nlo in weight (1..3), positions in p0, p1, ks */
    uint8_t weight;
    uint32_t next;
} cand_t;

typedef struct {
    uint64_t key, ids;
    uint32_t next;
} dup_t;

typedef struct {
    const hctx_t *H;
    atomic_uint *next;
    uint8_t *pass_done;
    uint64_t *bm1, *bm2;
    uint32_t *chead;
    uint32_t chmask;
    cand_t *cands;
    size_t ccap, ccnt;
    uint32_t *dhead;
    uint32_t dhmask;
    dup_t *dups;
    size_t dcap, dcnt;
    hcnt_t C;
    uint64_t table_items, queries[4];
    uint32_t passes;
    int err, completed;
    atomic_uint *done;
    int progress;
    double t0;
} hthr_t;

static inline uint64_t bloom_hash(uint64_t key) { return mix64(key ^ 0xa5a5a5a55a5a5a5aULL); }

static inline void bloom_add(uint64_t *bm1, uint64_t *bm2, uint64_t key, uint32_t wmask) {
    uint64_t h = bloom_hash(key);
    uint32_t w = (uint32_t)h & wmask;
    uint64_t mk = (1ULL << ((h >> 32) & 63U)) | (1ULL << ((h >> 38) & 63U));
    bm2[w] |= bm1[w] & mk;
    bm1[w] |= mk;
}

static inline int bloom_has(const uint64_t *bm1, uint64_t key, uint32_t wmask) {
    uint64_t h = bloom_hash(key);
    uint32_t w = (uint32_t)h & wmask;
    uint64_t mk = (1ULL << ((h >> 32) & 63U)) | (1ULL << ((h >> 38) & 63U));
    return (bm1[w] & mk) == mk;
}

static inline int bloom_dup(const uint64_t *bm2, uint64_t key, uint32_t wmask) {
    uint64_t h = bloom_hash(key);
    uint32_t w = (uint32_t)h & wmask;
    uint64_t mk = (1ULL << ((h >> 32) & 63U)) | (1ULL << ((h >> 38) & 63U));
    return (bm2[w] & mk) == mk;
}

static int cand_push(hthr_t *T, uint64_t key, s192 syn, uint8_t weight, uint32_t pa, uint32_t ks, uint32_t p0, uint32_t p1) {
    if (T->ccnt == T->ccap) {
        size_t nc = T->ccap ? T->ccap * 2U : 4096U;
        cand_t *np = realloc(T->cands, nc * sizeof(cand_t));
        if (!np) return -1;
        T->cands = np;
        T->ccap = nc;
    }
    T->cands[T->ccnt++] = (cand_t){key, syn, pa, ks, p0, p1, weight, NOIDX};
    return 0;
}

static int dup_push(hthr_t *T, uint64_t key, uint64_t ids) {
    if (T->dcnt == T->dcap) {
        size_t nc = T->dcap ? T->dcap * 2U : 4096U;
        dup_t *np = realloc(T->dups, nc * sizeof(dup_t));
        if (!np) return -1;
        T->dups = np;
        T->dcap = nc;
    }
    T->dups[T->dcnt++] = (dup_t){key, ids, NOIDX};
    return 0;
}

static int build_cand_hash(hthr_t *T) {
    if (T->ccnt == 0U) return 0;
    if (T->ccnt > (size_t)((1ULL << 30) - 8ULL)) return -1;
    uint64_t hsz = next_pow2((uint64_t)T->ccnt * 2ULL + 16ULL);
    if (hsz > (1ULL << 31)) return -1;
    uint32_t need = (uint32_t)(hsz - 1ULL);
    if (need > T->chmask || !T->chead) {
        uint32_t *nh = realloc(T->chead, ((size_t)need + 1U) * sizeof(uint32_t));
        if (!nh) return -1;
        T->chead = nh;
        T->chmask = need;
    }
    for (size_t i = 0; i <= (size_t)T->chmask; i++) T->chead[i] = NOIDX;
    for (uint32_t i = 0; i < (uint32_t)T->ccnt; i++) {
        uint32_t b = (uint32_t)mix64(T->cands[i].key) & T->chmask;
        T->cands[i].next = T->chead[b];
        T->chead[b] = i;
    }
    return 0;
}

static void check_cand_match(const hctx_t *H, hthr_t *T, uint64_t key, uint64_t tids) {
    if (T->ccnt == 0U) return;
    uint32_t b = (uint32_t)mix64(key) & T->chmask;
    uint32_t tmax = (uint32_t)((tids >> (16 * (H->t - 1))) & 0xFFFFU);
    s192 tsyn = {{0, 0, 0}};
    int tsyn_ready = 0;
    for (uint32_t ci = T->chead[b]; ci != NOIDX; ci = T->cands[ci].next) {
        const cand_t *c = &T->cands[ci];
        if (c->key != key) continue;
        if (!H->ann_mode) {
            uint32_t qmin = c->pa;
            if (c->ks != NOIDX && c->ks < qmin) qmin = c->ks;
            if (c->p0 != NOIDX && c->p0 < qmin) qmin = c->p0;
            if (tmax >= qmin) continue;
            if (!tsyn_ready) {
                for (int u = 0; u < H->t; u++) tsyn = s192_xor(tsyn, H->syn[(tids >> (16 * u)) & 0xFFFFU]);
                tsyn_ready = 1;
            }
            if (!s192_eq(tsyn, c->syn)) continue;
            uint32_t pos[WMAX];
            int n = 0;
            for (int u = 0; u < H->t; u++) pos[n++] = (uint32_t)((tids >> (16 * u)) & 0xFFFFU);
            if (c->p0 != NOIDX) {
                pos[n++] = c->p0;
                pos[n++] = c->p1;
            }
            if (c->ks != NOIDX) pos[n++] = c->ks;
            pos[n++] = c->pa;
            if (n != (int)c->weight) fatal("weight bookkeeping error");
            h_record(H, &T->C, n, pos);
        } else {
            /* Annihilator mode: R_lo (4-set tids) < R_hi (1-, 2-, or 3-set in c: p0 [, p1 [, ks]]) */
            if (tmax >= c->p0) continue;
            if (!tsyn_ready) {
                for (int u = 0; u < 4; u++) tsyn = s192_xor(tsyn, H->syn[(tids >> (16 * u)) & 0xFFFFU]);
                tsyn_ready = 1;
            }
            uint32_t rpos[8];
            int nr = 0;
            for (int u = 0; u < 4; u++) rpos[nr++] = (uint32_t)((tids >> (16 * u)) & 0xFFFFU);
            rpos[nr++] = c->p0;
            if (c->weight >= 2U) rpos[nr++] = c->p1;
            if (c->weight >= 3U) rpos[nr++] = c->ks;
            s192 diff = s192_xor(tsyn, c->syn);
            /* nr = 4 + weight in {5, 6, 7} -> w=8 needs r=8-nr, w=9 needs r=9-nr */
            h_match_anch_r(H, &T->C, 8 - nr, diff, rpos, nr);
            h_match_anch_r(H, &T->C, 9 - nr, diff, rpos, nr);
        }
    }
}

static void check_dup_pair(const hctx_t *H, hthr_t *T, uint64_t a, uint64_t b) {
    int t = H->t;
    uint32_t amax = (uint32_t)((a >> (16 * (t - 1))) & 0xFFFFU);
    uint32_t bmin = (uint32_t)(b & 0xFFFFU);
    uint32_t bmax = (uint32_t)((b >> (16 * (t - 1))) & 0xFFFFU);
    if (bmin <= amax) return;
    uint32_t pos[WMAX];
    s192 diff = {{0, 0, 0}};
    for (int u = 0; u < t; u++) {
        pos[u] = (uint32_t)((a >> (16 * u)) & 0xFFFFU);
        pos[t + u] = (uint32_t)((b >> (16 * u)) & 0xFFFFU);
        diff = s192_xor(diff, s192_xor(H->syn[pos[u]], H->syn[pos[t + u]]));
    }
    if (!H->ann_mode) {
        if (H->is_anchor[bmax] && s192_zero(diff)) h_record(H, &T->C, 2 * t, pos);
    } else {
        /* u_rest = 8 -> w = 9 needs r = 1 anchor! */
        h_match_anch_r(H, &T->C, 1, diff, pos, 8);
    }
}

static int process_dups(const hctx_t *H, hthr_t *T) {
    if (T->dcnt < 2U) return 0;
    if (T->dcnt > (size_t)((1ULL << 30) - 8ULL)) return -1;
    uint64_t hsz = next_pow2((uint64_t)T->dcnt * 2ULL + 16ULL);
    if (hsz > (1ULL << 31)) return -1;
    uint32_t need = (uint32_t)(hsz - 1ULL);
    if (need > T->dhmask || !T->dhead) {
        uint32_t *nh = realloc(T->dhead, ((size_t)need + 1U) * sizeof(uint32_t));
        if (!nh) return -1;
        T->dhead = nh;
        T->dhmask = need;
    }
    for (size_t i = 0; i <= (size_t)T->dhmask; i++) T->dhead[i] = NOIDX;
    for (uint32_t i = 0; i < (uint32_t)T->dcnt; i++) {
        uint64_t k = T->dups[i].key;
        uint32_t b = (uint32_t)mix64(k) & T->dhmask;
        for (uint32_t j = T->dhead[b]; j != NOIDX; j = T->dups[j].next) {
            if (T->dups[j].key != k) continue;
            check_dup_pair(H, T, T->dups[i].ids, T->dups[j].ids);
            check_dup_pair(H, T, T->dups[j].ids, T->dups[i].ids);
        }
        T->dups[i].next = T->dhead[b];
        T->dhead[b] = i;
    }
    return 0;
}

static void h_do_pass(const hctx_t *H, hthr_t *T, uint32_t pass) {
    uint32_t lim = H->col_hi, wmask = H->fwmask;
    const uint16_t *pi = H->pi, *pj = H->pj;
    const uint64_t *pk = H->pk;
    memset(T->bm1, 0, ((size_t)wmask + 1U) * sizeof(uint64_t));
    memset(T->bm2, 0, ((size_t)wmask + 1U) * sizeof(uint64_t));
    T->ccnt = 0;
    T->dcnt = 0;

    uint64_t cnt = 0;
    if (H->t == 2) {
        uint32_t bs = H->bstart[pass], be = H->bstart[pass + 1U];
        for (uint32_t idx = bs; idx < be; idx++) {
            bloom_add(T->bm1, T->bm2, pk[idx], wmask);
            cnt++;
        }
    } else if (H->t == 3) {
        for (uint32_t k = 0; k < lim; k++) {
            uint32_t blk = pass ^ H->sbeta[k], bs = H->bstart[blk], be = H->bstart[blk + 1U];
            uint64_t kk = H->skey[k];
            for (uint32_t idx = bs; idx < be && pj[idx] < k; idx++) {
                bloom_add(T->bm1, T->bm2, kk ^ pk[idx], wmask);
                cnt++;
            }
        }
    } else {
        for (uint32_t qb = 0; qb < H->NB; qb++) {
            uint32_t blk = pass ^ qb, bs = H->bstart[blk], be = H->bstart[blk + 1U];
            if (bs == be) continue;
            for (uint32_t b = H->bstart[qb]; b < H->bstart[qb + 1U]; b++) {
                uint64_t kb = pk[b];
                uint32_t ib = pi[b];
                for (uint32_t idx = bs; idx < be && pj[idx] < ib; idx++) {
                    bloom_add(T->bm1, T->bm2, kb ^ pk[idx], wmask);
                    cnt++;
                }
            }
        }
    }
    T->table_items += cnt;

    if (!H->ann_mode) {
        int t = H->t;
        for (uint32_t ai = 0; ai < H->n_anchor; ai++) {
            uint32_t pa = H->anchor_pos[ai], tgt = pass ^ H->sbeta[pa];
            uint64_t ka = H->skey[pa];
            if (H->qlo <= 0 && H->qhi >= 0 && tgt == 0U) {
                T->queries[0]++;
                if (bloom_has(T->bm1, ka, wmask)) {
                    if (cand_push(T, ka, H->syn[pa], (uint8_t)(1 + t), pa, NOIDX, NOIDX, NOIDX) != 0) {
                        T->err = 1;
                        return;
                    }
                }
            }
            if (H->qlo <= 1 && H->qhi >= 1 && H->self_q != 1) {
                for (uint32_t u = H->sstart[tgt]; u < H->sstart[tgt + 1U]; u++) {
                    uint32_t k = H->sidx[u];
                    if (k >= pa) continue;
                    T->queries[1]++;
                    uint64_t key = ka ^ H->skey[k];
                    if (bloom_has(T->bm1, key, wmask)) {
                        if (cand_push(T, key, s192_xor(H->syn[pa], H->syn[k]), (uint8_t)(2 + t), pa, k, NOIDX, NOIDX) != 0) {
                            T->err = 1;
                            return;
                        }
                    }
                }
            }
            if (H->qlo <= 2 && H->qhi >= 2 && H->self_q != 2) {
                uint32_t bs = H->bstart[tgt], be = H->bstart[tgt + 1U], idx = bs;
                for (; idx < be && pj[idx] < pa; idx++) {
                    uint64_t key = ka ^ pk[idx];
                    if (bloom_has(T->bm1, key, wmask)) {
                        s192 qsyn = s192_xor(H->syn[pa], s192_xor(H->syn[pi[idx]], H->syn[pj[idx]]));
                        if (cand_push(T, key, qsyn, (uint8_t)(3 + t), pa, NOIDX, pi[idx], pj[idx]) != 0) {
                            T->err = 1;
                            return;
                        }
                    }
                }
                T->queries[2] += (uint64_t)(idx - bs);
            }
            if (H->qlo <= 3 && H->qhi >= 3 && H->self_q != 3) {
                for (uint32_t k = 0; k < pa; k++) {
                    uint32_t blk = tgt ^ H->sbeta[k], bs = H->bstart[blk], be = H->bstart[blk + 1U], idx = bs;
                    uint64_t kk = ka ^ H->skey[k];
                    for (; idx < be && pj[idx] < k; idx++) {
                        uint64_t key = kk ^ pk[idx];
                        if (bloom_has(T->bm1, key, wmask)) {
                            s192 qsyn = s192_xor(s192_xor(H->syn[pa], H->syn[k]), s192_xor(H->syn[pi[idx]], H->syn[pj[idx]]));
                            if (cand_push(T, key, qsyn, (uint8_t)(4 + t), pa, k, pi[idx], pj[idx]) != 0) {
                                T->err = 1;
                                return;
                            }
                        }
                    }
                    T->queries[3] += (uint64_t)(idx - bs);
                }
            }
        }
    } else {
        /* Annihilator mode: collect Bloom-passing 1-, 2-, 3-subsets of P_rest (as R_hi > 4-set R_lo).
         * Also handle pass == 0 & key == 0 for u_rest in {1, 2, 3}. */
        uint32_t rpos[3];
        for (uint32_t u = H->sstart[pass]; u < H->sstart[pass + 1U]; u++) {
            uint32_t c = H->sidx[u];
            uint64_t key = H->skey[c];
            T->queries[0]++;
            if (pass == 0U && key == 0ULL) {
                rpos[0] = c;
                h_match_anch_r(H, &T->C, 7, H->syn[c], rpos, 1);
                h_match_anch_r(H, &T->C, 8, H->syn[c], rpos, 1);
            }
            if (bloom_has(T->bm1, key, wmask)) {
                if (cand_push(T, key, H->syn[c], 1U, NOIDX, NOIDX, c, NOIDX) != 0) {
                    T->err = 1;
                    return;
                }
            }
        }
        for (uint32_t idx = H->bstart[pass]; idx < H->bstart[pass + 1U]; idx++) {
            uint64_t key = pk[idx];
            uint32_t i0 = pi[idx], i1 = pj[idx];
            T->queries[1]++;
            if (pass == 0U && key == 0ULL) {
                rpos[0] = i0;
                rpos[1] = i1;
                s192 s2 = s192_xor(H->syn[i0], H->syn[i1]);
                h_match_anch_r(H, &T->C, 6, s2, rpos, 2);
                h_match_anch_r(H, &T->C, 7, s2, rpos, 2);
            }
            if (bloom_has(T->bm1, key, wmask)) {
                if (cand_push(T, key, s192_xor(H->syn[i0], H->syn[i1]), 2U, NOIDX, NOIDX, i0, i1) != 0) {
                    T->err = 1;
                    return;
                }
            }
        }
        for (uint32_t k = 0; k < lim; k++) {
            uint32_t blk = pass ^ H->sbeta[k], bs = H->bstart[blk], be = H->bstart[blk + 1U], idx = bs;
            uint64_t kk = H->skey[k];
            for (; idx < be && pj[idx] < k; idx++) {
                uint64_t key = kk ^ pk[idx];
                if (pass == 0U && key == 0ULL) {
                    rpos[0] = pi[idx];
                    rpos[1] = pj[idx];
                    rpos[2] = k;
                    s192 s3 = s192_xor(H->syn[k], s192_xor(H->syn[rpos[0]], H->syn[rpos[1]]));
                    h_match_anch_r(H, &T->C, 5, s3, rpos, 3);
                    h_match_anch_r(H, &T->C, 6, s3, rpos, 3);
                }
                if (bloom_has(T->bm1, key, wmask)) {
                    s192 s3 = s192_xor(H->syn[k], s192_xor(H->syn[pi[idx]], H->syn[pj[idx]]));
                    if (cand_push(T, key, s3, 3U, NOIDX, k, pi[idx], pj[idx]) != 0) {
                        T->err = 1;
                        return;
                    }
                }
            }
            T->queries[2] += (uint64_t)(idx - bs);
        }
    }

    if (build_cand_hash(T) != 0) {
        T->err = 1;
        return;
    }

    int want_dups = (H->self_q >= 0);
    int want_starts = want_dups && !H->ann_mode;
    int check_zero4 = H->ann_mode && (pass == 0U);
    if (T->ccnt == 0U && !want_dups && !check_zero4) return;

    uint64_t starts = 0;
    if (H->t == 2) {
        uint32_t bs = H->bstart[pass], be = H->bstart[pass + 1U];
        for (uint32_t idx = bs; idx < be; idx++) {
            uint64_t key = pk[idx];
            uint64_t ids = (uint64_t)pi[idx] | ((uint64_t)pj[idx] << 16);
            if (want_starts) starts += H->is_anchor[pj[idx]];
            if (T->ccnt) check_cand_match(H, T, key, ids);
            if (want_dups && bloom_dup(T->bm2, key, wmask)) {
                if (dup_push(T, key, ids) != 0) {
                    T->err = 1;
                    return;
                }
            }
        }
    } else if (H->t == 3) {
        for (uint32_t k = 0; k < lim; k++) {
            uint32_t blk = pass ^ H->sbeta[k], bs = H->bstart[blk], be = H->bstart[blk + 1U];
            uint64_t kk = H->skey[k];
            uint32_t anch_k = want_starts ? (uint32_t)H->is_anchor[k] : 0U;
            for (uint32_t idx = bs; idx < be && pj[idx] < k; idx++) {
                uint64_t key = kk ^ pk[idx];
                uint64_t ids = (uint64_t)pi[idx] | ((uint64_t)pj[idx] << 16) | ((uint64_t)k << 32);
                starts += anch_k;
                if (T->ccnt) check_cand_match(H, T, key, ids);
                if (want_dups && bloom_dup(T->bm2, key, wmask)) {
                    if (dup_push(T, key, ids) != 0) {
                        T->err = 1;
                        return;
                    }
                }
            }
        }
    } else {
        for (uint32_t qb = 0; qb < H->NB; qb++) {
            uint32_t blk = pass ^ qb, bs = H->bstart[blk], be = H->bstart[blk + 1U];
            if (bs == be) continue;
            for (uint32_t b = H->bstart[qb]; b < H->bstart[qb + 1U]; b++) {
                uint64_t kb = pk[b];
                uint32_t ib = pi[b], jb = pj[b];
                uint64_t idb = ((uint64_t)ib << 32) | ((uint64_t)jb << 48);
                uint32_t anch_jb = want_starts ? (uint32_t)H->is_anchor[jb] : 0U;
                for (uint32_t idx = bs; idx < be && pj[idx] < ib; idx++) {
                    uint64_t key = kb ^ pk[idx];
                    starts += anch_jb;
                    if (check_zero4 && key == 0ULL) {
                        uint32_t rpos[4] = {pi[idx], pj[idx], ib, jb};
                        s192 rsyn = s192_xor(s192_xor(H->syn[rpos[0]], H->syn[rpos[1]]),
                                             s192_xor(H->syn[rpos[2]], H->syn[rpos[3]]));
                        h_match_anch_r(H, &T->C, 4, rsyn, rpos, 4);
                        h_match_anch_r(H, &T->C, 5, rsyn, rpos, 4);
                    }
                    if (T->ccnt) {
                        uint64_t ids = (uint64_t)pi[idx] | ((uint64_t)pj[idx] << 16) | idb;
                        check_cand_match(H, T, key, ids);
                    }
                    if (want_dups && bloom_dup(T->bm2, key, wmask)) {
                        uint64_t ids = (uint64_t)pi[idx] | ((uint64_t)pj[idx] << 16) | idb;
                        if (dup_push(T, key, ids) != 0) {
                            T->err = 1;
                            return;
                        }
                    }
                }
            }
        }
    }
    if (want_starts) T->queries[H->self_q] += starts;
    if (want_dups && process_dups(H, T) != 0) T->err = 1;
}

static void *hash_pass_worker(void *arg) {
    hthr_t *T = (hthr_t *)arg;
    const hctx_t *H = T->H;
    T->bm1 = malloc(((size_t)H->fwmask + 1U) * sizeof(uint64_t));
    T->bm2 = malloc(((size_t)H->fwmask + 1U) * sizeof(uint64_t));
    if (!T->bm1 || !T->bm2) T->err = 1;
    while (!T->err) {
        uint32_t p = atomic_fetch_add(T->next, 1U);
        if (p >= H->NB) break;
        h_do_pass(H, T, p);
        if (T->err) break;
        T->pass_done[p]++;
        T->passes++;
        uint32_t d = atomic_fetch_add(T->done, 1U) + 1U, step = H->NB >= 20U ? H->NB / 20U : 1U;
        if (T->progress && (d % step == 0U || d == H->NB))
            fprintf(stderr, "progress: %u of %u passes after %.0f s\n", d, H->NB, wall() - T->t0);
    }
    free(T->bm1);
    free(T->bm2);
    free(T->chead);
    free(T->cands);
    free(T->dhead);
    free(T->dups);
    if (!T->err) T->completed = 1;
    return NULL;
}

typedef struct {
    int ran, t;
    uint32_t pass_bits, filter_bits;
    uint64_t table_items, table_expected, queries[4], queries_expected[4];
    int ann_ran;
    uint32_t ann_rest_cols, ann_key_bits, ann_null_dim;
    uint64_t ann_table_items, ann_table_expected;
    uint64_t ann_rest_queries[3], ann_rest_queries_expected[3];
    double sec;
} hstat_t;

static uint32_t choose_B(uint32_t ncols, int t, uint32_t sbits, uint32_t opt) {
    uint64_t total = choose_u64(ncols, (uint32_t)t);
    uint64_t npairs = (uint64_t)ncols * (uint64_t)(ncols > 0U ? ncols - 1U : 0U) / 2U;
    uint32_t tb = clog2_u64(total), B = tb > 19U ? tb - 19U : 1U;
    uint32_t pl = clog2_u64(npairs + 1U), bmax = pl > 6U ? pl - 6U : 1U;
    if (B > bmax) B = bmax;
    if (B > 20U) B = 20U;
    if (opt) B = opt;
    if (B >= sbits) B = sbits > 2U ? sbits - 2U : 1U;
    if (B < 1U || B > 24U) fatal("pass bits out of range");
    return B;
}

static void run_hash_stage(hctx_t *H, int W, int nt, uint32_t pass_opt, uint32_t filter_opt, int progress, hcnt_t *C, hstat_t *St) {
    uint32_t m = H->m;
    int t = W >= 8 ? 4 : (W >= 6 ? 3 : 2);
    if (m < (uint32_t)(t + 2)) fatal("too few columns");
    H->t = t;
    H->qlo = 5 - 1 - t;
    H->qhi = W - 1 - t;
    H->self_q = (H->qlo <= t - 1 && t - 1 <= H->qhi) ? t - 1 : -1;
    H->ann_mode = 0;

    uint32_t B = choose_B(m, t, H->sbits, pass_opt);
    uint32_t kb = H->sbits > B ? H->sbits - B : 0U;
    if (kb > 64U) kb = 64U;
    uint64_t total = choose_u64(m, (uint32_t)t);
    uint64_t mean = total >> B;
    uint32_t fb = clog2_u64(mean + 1U) + 6U;
    if (fb < 12U) fb = 12U;
    if (fb > 26U) fb = 26U;
    if (filter_opt) fb = filter_opt;
    if (fb < 7U || fb > 26U) fatal("filter bits out of range");
    H->fwmask = (1U << (fb - 6U)) - 1U;

    hpairs_free(H);
    hpairs_build(H, m, B, kb);

    uint8_t *pass_done = zalloc(H->NB, 1);
    atomic_uint next, done;
    atomic_init(&next, 0U);
    atomic_init(&done, 0U);
    hthr_t *thr = zalloc((size_t)nt, sizeof(hthr_t));
    double t0 = wall();
    for (int i = 0; i < nt; i++) {
        thr[i].H = H;
        thr[i].next = &next;
        thr[i].pass_done = pass_done;
        thr[i].done = &done;
        thr[i].progress = progress;
        thr[i].t0 = t0;
    }
    if (launch_pool(hash_pass_worker, thr, sizeof(hthr_t), nt, "hash_pass_worker") != 0) fatal("hash workers failed");
    uint32_t passes = 0;
    for (int i = 0; i < nt; i++) {
        if (thr[i].err || !thr[i].completed) fatal("hash_pass_worker[%d] incomplete", i);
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
    }
    for (uint32_t p = 0; p < H->NB; p++)
        if (pass_done[p] != 1U) fatal("pass %u processed %u times", p, (unsigned)pass_done[p]);
    if (passes != H->NB) fatal("pass accounting failed");

    St->table_expected = total;
    for (uint32_t ai = 0; ai < H->n_anchor; ai++) {
        uint64_t before = (uint64_t)H->anchor_pos[ai];
        for (int q = 0; q < 4; q++)
            if (q >= H->qlo && q <= H->qhi) St->queries_expected[q] += choose_u64(before, (uint32_t)q);
    }
    if (St->table_items != St->table_expected) fatal("table items mismatch");
    for (int q = 0; q < 4; q++)
        if (St->queries[q] != St->queries_expected[q]) fatal("query count mismatch for |Q|=%d", q);
    St->ran = 1;
    St->t = t;
    St->pass_bits = B;
    St->filter_bits = fb;
    free(thr);
    free(pass_done);
}

static void run_separated_hash_annihilator_w9(hctx_t *H, const s192 *base_mir, int nt, uint32_t pass_opt,
                                              uint32_t filter_opt, int progress, hcnt_t *C, hstat_t *St) {
    uint32_t m = H->m, sbits = H->sbits, O = H->n_anchor;
    if (m < 9U) fatal("too few columns for w9");
    if (O >= m) fatal("w9 separated annihilator requires orbit reduction");
    uint32_t R = m - O;
    uint32_t B = choose_B(R, 4, sbits, pass_opt);

    uint32_t probe_rk = 0;
    {
        s192 rref[SBITS_MAX];
        uint32_t piv[SBITS_MAX];
        for (uint32_t i = R; i < m; i++) {
            s192 v = base_mir[i];
            for (uint32_t r = 0; r < probe_rk; r++)
                if (s192_bit(v, piv[r])) v = s192_xor(v, rref[r]);
            uint32_t pc = NOIDX;
            for (uint32_t b = sbits; b-- > 0U;)
                if (s192_bit(v, b)) {
                    pc = b;
                    break;
                }
            if (pc != NOIDX) {
                rref[probe_rk] = v;
                piv[probe_rk] = pc;
                probe_rk++;
            }
        }
    }
    uint32_t avail = sbits - probe_rk;
    if (avail <= B) fatal("P_anch left nullspace dim %u <= pass bits %u", avail, B);
    uint32_t kb = avail - B;
    if (kb > 64U) kb = 64U;

    uint32_t nd = 0;
    build_top_annihilator(base_mir, m, sbits, R, B + kb, 0x4841534850313041ULL, H->syn, &nd);

    anch_hash_t AH;
    build_anch_hashes(H->syn, R, m, &AH);
    H->AH = &AH;

    /* Case u_rest = 0: all 8 or 9 columns inside P_anch = {R .. m - 1}. */
    {
        s192 zero = {{0, 0, 0}};
        h_match_anch_r(H, C, 8, zero, NULL, 0);
        for (uint32_t a0 = R; a0 < m; a0++) {
            for (uint32_t i = 0; i < AH.cnt[4]; i++) {
                uint64_t aid = AH.nodes[4][i].ids;
                uint32_t amin = (uint32_t)(aid & 0xFFFFU);
                if (amin <= a0) continue;
                uint32_t amax = (uint32_t)((aid >> 48) & 0xFFFFU);
                s192 need = s192_xor(H->syn[a0], AH.nodes[4][i].syn);
                uint32_t hb = (uint32_t)hash192(need) & AH.mask[4];
                for (uint32_t idx = AH.head[4][hb]; idx != NOIDX; idx = AH.nodes[4][idx].next) {
                    if (!s192_eq(AH.nodes[4][idx].syn, need)) continue;
                    uint64_t bid = AH.nodes[4][idx].ids;
                    if ((uint32_t)(bid & 0xFFFFU) <= amax) continue;
                    uint32_t pos9[9];
                    pos9[0] = a0;
                    for (int u = 0; u < 4; u++) pos9[1 + u] = (uint32_t)((aid >> (16 * u)) & 0xFFFFU);
                    for (int u = 0; u < 4; u++) pos9[5 + u] = (uint32_t)((bid >> (16 * u)) & 0xFFFFU);
                    h_record(H, C, 9, pos9);
                }
            }
        }
    }

    uint64_t total4 = choose_u64(R, 4U);
    uint64_t mean = total4 >> B;
    uint32_t fb = clog2_u64(mean + 1U) + 6U;
    if (fb < 12U) fb = 12U;
    if (fb > 26U) fb = 26U;
    if (filter_opt) fb = filter_opt;
    if (fb < 7U || fb > 26U) fatal("filter bits out of range");
    H->fwmask = (1U << (fb - 6U)) - 1U;

    H->t = 4;
    H->qlo = 3;
    H->qhi = 3;
    H->self_q = 3;
    H->ann_mode = 1;

    hpairs_free(H);
    hpairs_build(H, R, B, kb);

    uint8_t *pass_done = zalloc(H->NB, 1);
    atomic_uint next, done;
    atomic_init(&next, 0U);
    atomic_init(&done, 0U);
    hthr_t *thr = zalloc((size_t)nt, sizeof(hthr_t));
    double t0 = wall();
    for (int i = 0; i < nt; i++) {
        thr[i].H = H;
        thr[i].next = &next;
        thr[i].pass_done = pass_done;
        thr[i].done = &done;
        thr[i].progress = progress;
        thr[i].t0 = t0;
    }
    if (launch_pool(hash_pass_worker, thr, sizeof(hthr_t), nt, "hash_pass_worker") != 0)
        fatal("hash annihilator workers failed");
    uint32_t passes = 0;
    for (int i = 0; i < nt; i++) {
        if (thr[i].err || !thr[i].completed) fatal("hash_pass_worker[%d] incomplete", i);
        passes += thr[i].passes;
        St->ann_table_items += thr[i].table_items;
        for (int q = 0; q < 3; q++) St->ann_rest_queries[q] += thr[i].queries[q];
        for (int w = 8; w <= 9; w++) {
            C->acc[w] += thr[i].C.acc[w];
            C->harm[w] += thr[i].C.harm[w];
            if (!C->has_wit[w] && thr[i].C.has_wit[w]) {
                C->has_wit[w] = 1;
                memcpy(C->wit[w], thr[i].C.wit[w], sizeof(C->wit[w]));
            }
        }
    }
    for (uint32_t p = 0; p < H->NB; p++)
        if (pass_done[p] != 1U) fatal("annihilator pass %u processed %u times", p, (unsigned)pass_done[p]);
    if (passes != H->NB) fatal("annihilator pass accounting failed");

    St->ann_ran = 1;
    St->ann_rest_cols = R;
    St->ann_key_bits = kb;
    St->ann_null_dim = nd;
    St->ann_table_expected = total4;
    St->ann_rest_queries_expected[0] = choose_u64(R, 1U);
    St->ann_rest_queries_expected[1] = choose_u64(R, 2U);
    St->ann_rest_queries_expected[2] = choose_u64(R, 3U);
    if (St->ann_table_items != St->ann_table_expected) fatal("annihilator P_rest table count mismatch");
    for (int q = 0; q < 3; q++)
        if (St->ann_rest_queries[q] != St->ann_rest_queries_expected[q]) fatal("annihilator P_rest query %d mismatch", q);
    St->pass_bits = B;
    St->filter_bits = fb;

    free(thr);
    free(pass_done);
    free_anch_hashes(&AH);
    H->AH = NULL;
}

/* ------------------------------------------------------------------------------------ witness */

typedef struct {
    int verified;
    uint32_t weight, label_weight, cols[64];
} wit_t;

static void check_witness(const spec_t *D, const code_t *C, wit_t *W) {
    memset(W, 0, sizeof(*W));
    if (D->n_F == 0U) return;
    uint8_t *wseen = zalloc(C->N, 1);
    uint32_t cnt = 0;
    for (uint32_t i = 0; i < D->n_F; i++) {
        uint32_t pt = D->F[i];
        if (pt >= C->N || wseen[pt]) {
            free(wseen);
            fatal("invalid or duplicate witness point %u", pt);
        }
        wseen[pt] = 1;
        int32_t c = C->coord2col[pt];
        if (c >= 0) {
            if (cnt >= 64U) {
                free(wseen);
                return;
            }
            W->cols[cnt++] = (uint32_t)c;
        }
    }
    free(wseen);
    if (cnt == 0U) return;
    for (uint32_t r = 0; r < C->r_chk; r++) {
        int par = 0;
        for (uint32_t a = 0; a < cnt; a++) par ^= tbit(C->G0 + (size_t)r * C->nw, W->cols[a]);
        if (par) return;
    }
    uint32_t lw = 0;
    for (uint32_t r = 0; r < C->k; r++) {
        int par = 0;
        for (uint32_t a = 0; a < cnt; a++) par ^= tbit(C->G1 + (size_t)r * C->nw, W->cols[a]);
        lw += (uint32_t)par;
    }
    if (lw == 0U) return;
    W->verified = 1;
    W->weight = cnt;
    W->label_weight = lw;
}

/* ------------------------------------------------------------------------------------ main */

static void emit_u32_list(FILE *out, const uint32_t *a, uint32_t n) {
    fputc('[', out);
    for (uint32_t i = 0; i < n; i++) fprintf(out, "%s%u", i ? ", " : "", a[i]);
    fputc(']', out);
}

int main(int argc, char **argv) {
    const char *design_path = NULL, *json_out = NULL;
    int max_weight = 4, nt = 3, check_moments = 0, count_all = 0, progress = 0;
    int tamper_w4 = 0, tamper_w7 = 0, tamper_w8 = 0, tamper_w9 = 0;
    uint32_t pass_opt = 0, filter_opt = 0;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--design") == 0 && i + 1 < argc) design_path = argv[++i];
        else if (strcmp(argv[i], "--json-out") == 0 && i + 1 < argc) json_out = argv[++i];
        else if (strcmp(argv[i], "--max-weight") == 0 && i + 1 < argc) max_weight = atoi(argv[++i]);
        else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) nt = atoi(argv[++i]);
        else if (strcmp(argv[i], "--pass-bits") == 0 && i + 1 < argc) pass_opt = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--filter-bits") == 0 && i + 1 < argc) filter_opt = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--check-moments") == 0) check_moments = 1;
        else if (strcmp(argv[i], "--count-all") == 0) count_all = 1;
        else if (strcmp(argv[i], "--progress") == 0) progress = 1;
        else if (strcmp(argv[i], "--tamper-w4") == 0) tamper_w4 = 1;
        else if (strcmp(argv[i], "--tamper-w7") == 0) tamper_w7 = 1;
        else if (strcmp(argv[i], "--tamper-w8") == 0) tamper_w8 = 1;
        else if (strcmp(argv[i], "--tamper-w9") == 0) tamper_w9 = 1;
        else fatal("unknown option %s", argv[i]);
    }
    if (!design_path) fatal("usage: --design FILE [--max-weight W] [--threads T]");
    if (nt < 1 || nt > THREADS_MAX) fatal("bad threads");
    if (max_weight < 1 || max_weight > WMAX) fatal("bad max-weight");
    if (tamper_w4 + tamper_w7 + tamper_w8 + tamper_w9 > 1) fatal("at most one tamper flag");

    double t_all = wall();
    spec_t D;
    read_spec(design_path, &D);

    double tb = wall();
    code_t C;
    build_code_reverse(&D, &C);
    double build_sec = wall() - tb;

    double ta = wall();
    grp_t G;
    verify_group_uf(&D, &C, &G);
    double aut_sec = wall() - ta;

    mom_t Mo;
    memset(&Mo, 0, sizeof(Mo));
    if (check_moments) check_moments_hash(&C, nt, &Mo);

    uint32_t m = C.n, sbits = C.r_chk;
    if (sbits == 0U || sbits > SBITS_MAX) fatal("check bits %u out of range [1, %d]", sbits, SBITS_MAX);
    if (m > 65535U) fatal("too many columns");

    s192 *raw_col = zalloc(m, sizeof(s192));
    for (uint32_t r = 0; r < sbits; r++)
        for (uint32_t j = 0; j < m; j++)
            if (tbit(C.G0 + (size_t)r * C.nw, j)) s192_set(&raw_col[j], r);

    size_t nw_lbl = ((size_t)C.k + 63U) / 64U;
    uint64_t *labels = zalloc((size_t)m * nw_lbl, sizeof(uint64_t));
    for (uint32_t i = 0; i < C.k; i++)
        for (uint32_t j = 0; j < m; j++)
            if (tbit(C.G1 + (size_t)i * C.nw, j)) sbit(labels + (size_t)j * nw_lbl, i);

    int tw = tamper_w4 ? 4 : (tamper_w7 ? 7 : (tamper_w8 ? 8 : (tamper_w9 ? 9 : 0)));
    if (tw) {
        if (m < (uint32_t)tw) fatal("too few columns to tamper");
        /* Tamper the EXACT SAME columns as Engine 1: canon positions {0, m-tw+1, ..., m-1}. */
        uint32_t tpos[WMAX];
        tpos[0] = 0U;
        for (int a = 1; a < tw; a++) tpos[a] = m - (uint32_t)(tw - a);
        uint32_t last = G.canon_pos2col[tpos[tw - 1]];
        s192 x = {{0, 0, 0}};
        for (int a = 0; a + 1 < tw; a++) x = s192_xor(x, raw_col[G.canon_pos2col[tpos[a]]]);
        raw_col[last] = x;
        int nz = 0;
        for (size_t w = 0; w < nw_lbl; w++) {
            uint64_t y = 0;
            for (int a = 0; a < tw; a++) y ^= labels[(size_t)G.canon_pos2col[tpos[a]] * nw_lbl + w];
            if (y) nz = 1;
        }
        if (!nz) labels[(size_t)last * nw_lbl] ^= 1ULL;
    }

    s192 *base_mir = zalloc(m, sizeof(s192));
    for (uint32_t p = 0; p < m; p++) base_mir[p] = raw_col[G.mir_pos2col[p]];
    free(raw_col);

    s192 *mixed_mir = zalloc(m, sizeof(s192));
    mix_basis_hash(base_mir, m, sbits, 0x484153485031304dULL, mixed_mir);

    hctx_t H;
    memset(&H, 0, sizeof(H));
    H.m = m;
    H.sbits = sbits;
    H.labels = labels;
    H.nw_lbl = nw_lbl;
    H.pos2col = G.mir_pos2col;
    H.n_anchor = G.n_orbits;
    H.anchor_pos = G.mir_anchor_pos;
    H.is_anchor = G.mir_is_anchor;
    H.syn = mixed_mir;
    H.tampered = (tw != 0);
    H.raw_rows = C.G0;
    H.raw_n_rows = sbits;
    H.raw_nw = C.nw;
    H.self_q = -1;

    hcnt_t Cnt;
    memset(&Cnt, 0, sizeof(Cnt));
    double tl = wall();
    {
        uint64_t npairs = (uint64_t)m * (uint64_t)(m - 1U) / 2U;
        uint32_t pl = clog2_u64(npairs + 1U), blow = pl > 8U ? pl - 8U : 1U;
        if (blow > 20U) blow = 20U;
        if (blow >= sbits) blow = sbits > 2U ? sbits - 2U : 1U;
        uint32_t kb = sbits > blow ? sbits - blow : 0U;
        if (kb > 64U) kb = 64U;
        hpairs_build(&H, m, blow, kb);
        low_weights_hash(&H, max_weight < 4 ? max_weight : 4, &Cnt);
    }
    double low_sec = wall() - tl;

    int searched = max_weight < 4 ? max_weight : 4;
    hstat_t St;
    memset(&St, 0, sizeof(St));
    double t_anch = wall();
    if (max_weight >= 5 && (count_all || (Cnt.harm[1] == 0 && Cnt.harm[2] == 0 && Cnt.harm[3] == 0 && Cnt.harm[4] == 0))) {
        if (max_weight <= 8) {
            run_hash_stage(&H, max_weight, nt, pass_opt, filter_opt, progress, &Cnt, &St);
            searched = max_weight;
        } else {
            run_hash_stage(&H, 7, nt, 0U, filter_opt, progress, &Cnt, &St);
            searched = 7;
            if (count_all || (Cnt.harm[5] == 0 && Cnt.harm[6] == 0 && Cnt.harm[7] == 0)) {
                run_separated_hash_annihilator_w9(&H, base_mir, nt, pass_opt, filter_opt, progress, &Cnt, &St);
                searched = 9;
            }
        }
    }
    St.sec = wall() - t_anch;
    hpairs_free(&H);

    wit_t Wt;
    memset(&Wt, 0, sizeof(Wt));
    if (!tw) check_witness(&D, &C, &Wt);

    int clean_below[WMAX + 3];
    clean_below[1] = 1;
    for (int w = 1; w <= WMAX + 1; w++) clean_below[w + 1] = clean_below[w] && w <= searched && w <= WMAX && Cnt.harm[w] == 0;

    double total_sec = wall() - t_all;
    FILE *out = json_out ? fopen(json_out, "wb") : stdout;
    if (!out) fatal("cannot open %s", json_out);
    fprintf(out, "{\n  \"schema\": \"msd_phase10_engine_result_v1\",\n  \"engine\": \"%s\",\n  \"algorithm\": \"%s\",\n", ENGINE_NAME, ENGINE_ALGO);
    fprintf(out, "  \"family\": \"punctured_rm\",\n  \"L\": %d,\n  \"r\": %d,\n  \"s\": %d,\n  \"n\": %u,\n  \"k\": %u,\n  \"r_chk\": %u,\n  \"n_parent\": %u,\n",
            D.L, D.r, D.s, C.n, C.k, C.r_chk, C.N);
    fprintf(out, "  \"dim_A\": %u,\n  \"G1_identity_and_G0_zero_on_punctures\": true,\n", C.dim_A);
    fprintf(out, "  \"aut_declared\": %s,\n  \"aut_group_verified\": %s,\n  \"aut_generators_count\": %u,\n",
            D.aut_declared ? "true" : "false", G.verified ? "true" : "false", D.n_gens);
    fprintf(out, "  \"aut_group_order\": %u,\n  \"max_kept_orbit_size\": %u,\n  \"aut_kept_orbits\": %u,\n",
            G.order, G.max_orbit, G.n_orbits);
    fprintf(out, "  \"search\": {\n    \"code\": \"factory\",\n    \"columns\": %u,\n    \"syndrome_bits\": %u,\n", m, sbits);
    fprintf(out, "    \"orbit_reduced\": %s,\n    \"anchors\": %u,\n    \"max_weight_requested\": %d,\n    \"weights_searched_max\": %d,\n",
            G.verified ? "true" : "false", G.n_orbits, max_weight, searched);
    fprintf(out, "    \"counts_w1_to_w4\": \"all zero-syndrome sets\",\n    \"counts_w5_up\": \"canonical zero-syndrome sets\",\n");
    fprintf(out, "    \"anchored_ran\": %s,\n    \"table_set_size\": %d,\n    \"pass_bits\": %u,\n    \"filter_bits\": %u,\n",
            St.ran ? "true" : "false", St.t, St.pass_bits, St.filter_bits);
    fprintf(out, "    \"table_items\": %" PRIu64 ",\n    \"table_items_expected\": %" PRIu64 ",\n", St.table_items, St.table_expected);
    fprintf(out, "    \"queries\": [%" PRIu64 ", %" PRIu64 ", %" PRIu64 ", %" PRIu64 "],\n",
            St.queries[0], St.queries[1], St.queries[2], St.queries[3]);
    fprintf(out, "    \"queries_expected\": [%" PRIu64 ", %" PRIu64 ", %" PRIu64 ", %" PRIu64 "],\n",
            St.queries_expected[0], St.queries_expected[1], St.queries_expected[2], St.queries_expected[3]);
    fprintf(out, "    \"annihilator_ran\": %s,\n    \"annihilator_rest_cols\": %u,\n    \"annihilator_key_bits\": %u,\n",
            St.ann_ran ? "true" : "false", St.ann_rest_cols, St.ann_key_bits);
    fprintf(out, "    \"annihilator_null_dim\": %u,\n    \"annihilator_table_items\": %" PRIu64 ",\n    \"annihilator_table_items_expected\": %" PRIu64 ",\n",
            St.ann_null_dim, St.ann_table_items, St.ann_table_expected);
    fprintf(out, "    \"annihilator_rest_queries\": [%" PRIu64 ", %" PRIu64 ", %" PRIu64 "],\n",
            St.ann_rest_queries[0], St.ann_rest_queries[1], St.ann_rest_queries[2]);
    fprintf(out, "    \"annihilator_rest_queries_expected\": [%" PRIu64 ", %" PRIu64 ", %" PRIu64 "]\n  },\n",
            St.ann_rest_queries_expected[0], St.ann_rest_queries_expected[1], St.ann_rest_queries_expected[2]);
    fprintf(out, "  \"tamper_w4\": %s,\n  \"tamper_w7\": %s,\n  \"tamper_w8\": %s,\n  \"tamper_w9\": %s,\n",
            tamper_w4 ? "true" : "false", tamper_w7 ? "true" : "false", tamper_w8 ? "true" : "false", tamper_w9 ? "true" : "false");
    for (int w = 1; w <= WMAX; w++)
        fprintf(out, "  \"w%d_accepted\": %" PRIu64 ",\n  \"w%d_harmful\": %" PRIu64 ",\n", w, w <= searched ? Cnt.acc[w] : 0, w, w <= searched ? Cnt.harm[w] : 0);
    for (int j = 5; j <= 10; j++) fprintf(out, "  \"d_ge_%d\": %s,\n", j, clean_below[j] ? "true" : "false");
    int fw = 0;
    for (int w = 1; w <= searched && !fw; w++)
        if (Cnt.has_wit[w]) fw = w;
    fprintf(out, "  \"first_harmful_weight\": %d,\n  \"first_harmful_cols\": ", fw);
    emit_u32_list(out, fw ? Cnt.wit[fw] : NULL, (uint32_t)fw);
    fprintf(out, ",\n  \"explicit_witness_verified\": %s,\n  \"explicit_witness_weight\": %u,\n  \"explicit_witness_label_weight\": %u,\n",
            Wt.verified ? "true" : "false", Wt.verified ? Wt.weight : 0U, Wt.verified ? Wt.label_weight : 0U);
    fprintf(out, "  \"explicit_witness_cols\": ");
    emit_u32_list(out, Wt.cols, Wt.verified ? Wt.weight : 0U);
    fprintf(out, ",\n");
    if (check_moments) {
        fprintf(out, "  \"moments\": {\n    \"passed\": %s,\n    \"rows\": %u,\n", Mo.passed ? "true" : "false", C.k + C.r_chk);
        fprintf(out, "    \"singles_checked\": %" PRIu64 ",\n    \"singles_bad\": %" PRIu64 ",\n", Mo.singles_checked, Mo.singles_bad);
        fprintf(out, "    \"pairs_checked\": %" PRIu64 ",\n    \"pairs_bad\": %" PRIu64 ",\n", Mo.pairs_checked, Mo.pairs_bad);
        fprintf(out, "    \"triples_checked\": %" PRIu64 ",\n    \"triples_bad\": %" PRIu64 ",\n", Mo.triples_checked, Mo.triples_bad);
        fprintf(out, "    \"triples_exhaustive\": true,\n    \"elapsed_sec\": %.3f\n  },\n", Mo.sec);
    } else {
        fprintf(out, "  \"moments\": null,\n");
    }
    fprintf(out, "  \"timings_sec\": {\n    \"build\": %.3f,\n    \"automorphisms\": %.3f,\n    \"weights_1_to_4\": %.3f,\n",
            build_sec, aut_sec, low_sec);
    fprintf(out, "    \"anchored\": %.3f,\n    \"total\": %.3f\n  }\n}\n", St.sec, total_sec);
    if (json_out && fclose(out) != 0) fatal("cannot close %s", json_out);

    free(base_mir);
    free(mixed_mir);
    free(labels);
    free(G.canon_pos2col);
    free(G.mir_pos2col);
    free(G.mir_anchor_pos);
    free(G.mir_is_anchor);
    free(C.kept);
    free(C.coord2col);
    free(C.G1);
    free(C.G0);
    free(D.P);
    free(D.F);
    return (check_moments && !Mo.passed) ? 1 : 0;
}
