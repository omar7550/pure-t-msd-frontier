/*
 * msd_uuv_phase3_engine.c -- bitpacked GF(2) M4RI search engine for one-copy
 * (u | u+v) weighted Reed-Muller distance-4 pure-T magic-state factories (C11).
 *
 * Parent: W = {(a, a + b) : a in RM(r, L), b in RM(1, L)} on 2^(L+1) coordinates
 * y * 2^L + x (copy y in {0, 1}, point x in F_2^L), with r >= 1 and 2r + 1 < L.
 * A one-copy design chooses an independent subset P of F_2^L (|P| = k) and
 * copy bits h(p) in {0, 1}, puncturing h(p) * 2^L + p (n = 2^(L+1) - k).
 *
 * Modes:
 *   search (default): samples independent P (with optional local swaps to reduce
 *       sigma collisions) and tests batched random h via augmented M4RI RREF,
 *       plus optional simulated-annealing / greedy 1-bit-flip local search on h
 *       (--sa-h STEPS) for tight-t regimes such as L=10, k=374.
 *
 * Build:
 *   cc -std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined \
 *      -fno-sanitize-recover=all -pthread -o msd_uuv_phase3_engine scripts/msd_uuv_phase3_engine.c -lm
 */
#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <math.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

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

/* SplitMix64 deterministic PRNG */
static uint64_t rng_state;

static uint64_t rng_next(void) {
    uint64_t z = (rng_state += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static uint32_t rng_range(uint32_t bound) {
    uint64_t x = rng_next();
    return (uint32_t)(x % (uint64_t)bound);
}

static int cmp_u32(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a;
    uint32_t y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

typedef struct {
    uint64_t key;
    uint32_t val;
} u64_u32_t;

static int cmp_u64_u32(const void *a, const void *b) {
    const u64_u32_t *x = (const u64_u32_t *)a;
    const u64_u32_t *y = (const u64_u32_t *)b;
    if (x->key != y->key) {
        return x->key < y->key ? -1 : 1;
    }
    return (x->val > y->val) - (x->val < y->val);
}

/* ---------------------------------------------------------------- RM(r, L) setup */

static uint32_t g_L, g_r, g_M, g_dimA, g_wM, g_wA;
static uint32_t *g_monos;     /* g_dimA */
static uint64_t *g_A_mat;     /* g_dimA * g_wM: row i = eval of monomial i on 0..M-1 */
static uint64_t *g_eval_rows; /* g_M * g_wA: row x = monomials evaluated at point x */

static void build_rm(uint32_t L, uint32_t r) {
    g_L = L;
    g_r = r;
    g_M = 1u << L;
    g_wM = (g_M + 63u) / 64u;

    /* Count monomials with popcount <= r */
    uint32_t cnt = 0;
    for (uint32_t s = 0; s < g_M; s++) {
        if ((uint32_t)__builtin_popcount(s) <= r) {
            cnt++;
        }
    }
    g_dimA = cnt;
    g_wA = (g_dimA + 63u) / 64u;
    g_monos = xcalloc(g_dimA, sizeof(uint32_t));
    int32_t *mask_to_idx = xcalloc(g_M, sizeof(int32_t));
    for (uint32_t s = 0; s < g_M; s++) {
        mask_to_idx[s] = -1;
    }
    uint32_t idx = 0;
    for (uint32_t s = 0; s < g_M; s++) {
        if ((uint32_t)__builtin_popcount(s) <= r) {
            g_monos[idx] = s;
            mask_to_idx[s] = (int32_t)idx;
            idx++;
        }
    }

    /* Coordinate truth tables */
    uint64_t *coords = xcalloc((size_t)L * g_wM, sizeof(uint64_t));
    for (uint32_t t = 0; t < L; t++) {
        uint64_t *ct = &coords[(size_t)t * g_wM];
        for (uint32_t x = 0; x < g_M; x++) {
            if ((x >> t) & 1u) {
                ct[x >> 6] |= 1ULL << (x & 63u);
            }
        }
    }

    /* Build g_A_mat incrementally via parent monomial */
    g_A_mat = xcalloc((size_t)g_dimA * g_wM, sizeof(uint64_t));
    for (uint32_t i = 0; i < g_dimA; i++) {
        uint32_t s = g_monos[i];
        uint64_t *row = &g_A_mat[(size_t)i * g_wM];
        if (s == 0) {
            for (uint32_t x = 0; x < g_M; x++) {
                row[x >> 6] |= 1ULL << (x & 63u);
            }
        } else {
            uint32_t lsb = (uint32_t)__builtin_ctz(s);
            uint32_t parent_s = s ^ (1u << lsb);
            int32_t pi = mask_to_idx[parent_s];
            const uint64_t *prow = &g_A_mat[(size_t)pi * g_wM];
            const uint64_t *ct = &coords[(size_t)lsb * g_wM];
            for (uint32_t w = 0; w < g_wM; w++) {
                row[w] = prow[w] & ct[w];
            }
        }
    }
    free(coords);
    free(mask_to_idx);

    /* Build transpose g_eval_rows (g_M x g_wA) */
    g_eval_rows = xcalloc((size_t)g_M * g_wA, sizeof(uint64_t));
    for (uint32_t i = 0; i < g_dimA; i++) {
        const uint64_t *arow = &g_A_mat[(size_t)i * g_wM];
        uint32_t wi = i >> 6;
        uint64_t bi = 1ULL << (i & 63u);
        for (uint32_t w = 0; w < g_wM; w++) {
            uint64_t v = arow[w];
            uint32_t xbase = w << 6;
            while (v) {
                uint32_t bit = (uint32_t)__builtin_ctzll(v);
                g_eval_rows[(size_t)(xbase + bit) * g_wA + wi] |= bi;
                v &= v - 1;
            }
        }
    }
}

/* ---------------------------------------------------------------- Parallel M4RI RREF */

typedef struct {
    uint64_t *mat;
    const uint64_t *tab;
    uint32_t nwords;
    uint32_t r_lo;
    uint32_t r_hi;
    uint32_t skip_lo;
    uint32_t skip_hi;
    uint32_t b;
    uint32_t bcols[8];
} m4ri_task_t;

static void *m4ri_worker(void *arg) {
    m4ri_task_t *t = (m4ri_task_t *)arg;
    uint32_t nw = t->nwords;
    uint32_t b = t->b;
    uint32_t bw[8], bs[8];
    for (uint32_t q = 0; q < b; q++) {
        bw[q] = t->bcols[q] >> 6;
        bs[q] = t->bcols[q] & 63u;
    }
    for (uint32_t i = t->r_lo; i < t->r_hi; i++) {
        if (i >= t->skip_lo && i < t->skip_hi) {
            continue;
        }
        uint64_t *row = &t->mat[(size_t)i * nw];
        uint32_t idx = 0;
        for (uint32_t q = 0; q < b; q++) {
            idx |= (uint32_t)((row[bw[q]] >> bs[q]) & 1ULL) << q;
        }
        if (idx != 0) {
            const uint64_t *trow = &t->tab[(size_t)idx * nw];
            for (uint32_t w = 0; w < nw; w++) {
                row[w] ^= trow[w];
            }
        }
    }
    return NULL;
}

static inline int get_bit(const uint64_t *row, uint32_t col) {
    return (int)((row[col >> 6] >> (col & 63u)) & 1ULL);
}

static inline void xor_rows(uint64_t *dst, const uint64_t *src, uint32_t nw) {
    for (uint32_t w = 0; w < nw; w++) {
        dst[w] ^= src[w];
    }
}

/* Exact RREF of nrows x (lim_cols + extra) in mat (nwords per row).
 * Returns 1 if full row rank (rank == nrows) on columns 0..lim_cols-1, else 0.
 * Writes piv_col[0..nrows-1]. */
static int m4ri_rref(uint64_t *mat, uint32_t nrows, uint32_t lim_cols, uint32_t nwords,
                     uint32_t *piv_col, uint32_t nthreads) {
    uint32_t w_lim = (lim_cols + 63u) / 64u;
    uint64_t tail_mask = (lim_cols & 63u) ? ((1ULL << (lim_cols & 63u)) - 1ULL) : ~0ULL;
    uint64_t *tab = xcalloc((size_t)256 * nwords, sizeof(uint64_t));

    uint32_t cur = 0;
    while (cur < nrows) {
        uint32_t r_start = cur;
        uint32_t b = 0;
        uint32_t bcols[8];
        while (b < 8 && cur < nrows) {
            uint64_t *row = &mat[(size_t)cur * nwords];
            for (uint32_t q = 0; q < b; q++) {
                if (get_bit(row, bcols[q])) {
                    xor_rows(row, &mat[(size_t)(r_start + q) * nwords], nwords);
                }
            }
            /* Find first set bit < lim_cols */
            uint32_t found = UINT32_MAX;
            for (uint32_t w = 0; w < w_lim; w++) {
                uint64_t v = row[w];
                if (w + 1 == w_lim) {
                    v &= tail_mask;
                }
                if (v != 0) {
                    found = (w << 6) + (uint32_t)__builtin_ctzll(v);
                    break;
                }
            }
            if (found == UINT32_MAX) {
                free(tab);
                return 0; /* rank deficient */
            }
            bcols[b] = found;
            piv_col[cur] = found;
            /* Clear found column in earlier rows of this mini-block */
            for (uint32_t q = 0; q < b; q++) {
                uint64_t *prow = &mat[(size_t)(r_start + q) * nwords];
                if (get_bit(prow, found)) {
                    xor_rows(prow, row, nwords);
                }
            }
            b++;
            cur++;
        }

        /* Build 2^b lookup table */
        memset(tab, 0, (size_t)nwords * sizeof(uint64_t));
        uint32_t ntab = 1u << b;
        for (uint32_t mask = 1; mask < ntab; mask++) {
            uint32_t lsb = (uint32_t)__builtin_ctz(mask);
            uint32_t prev = mask ^ (1u << lsb);
            uint64_t *dst = &tab[(size_t)mask * nwords];
            const uint64_t *src1 = &tab[(size_t)prev * nwords];
            const uint64_t *src2 = &mat[(size_t)(r_start + lsb) * nwords];
            for (uint32_t w = 0; w < nwords; w++) {
                dst[w] = src1[w] ^ src2[w];
            }
        }

        /* Eliminate across all rows outside [r_start, r_start + b) */
        if (nthreads <= 1 || nrows < 512) {
            m4ri_task_t task = {mat, tab, nwords, 0, nrows, r_start, r_start + b, b, {0}};
            memcpy(task.bcols, bcols, sizeof(bcols));
            m4ri_worker(&task);
        } else {
            pthread_t th[3];
            m4ri_task_t tasks[3];
            uint32_t chunk = (nrows + nthreads - 1) / nthreads;
            for (uint32_t tid = 0; tid < nthreads; tid++) {
                uint32_t lo = tid * chunk;
                uint32_t hi = lo + chunk;
                if (hi > nrows) hi = nrows;
                tasks[tid] = (m4ri_task_t){mat, tab, nwords, lo, hi, r_start, r_start + b, b, {0}};
                memcpy(tasks[tid].bcols, bcols, sizeof(bcols));
                if (tid + 1 < nthreads) {
                    if (pthread_create(&th[tid], NULL, m4ri_worker, &tasks[tid]) != 0) {
                        die("pthread_create failed");
                    }
                } else {
                    m4ri_worker(&tasks[tid]);
                }
            }
            for (uint32_t tid = 0; tid + 1 < nthreads; tid++) {
                pthread_join(th[tid], NULL);
            }
        }
    }
    free(tab);
    return 1;
}

/* ---------------------------------------------------------------- Exact w <= 3 syndrome check */

static inline uint64_t hash64(uint64_t x) {
    x ^= x >> 30;
    x *= 0xBF58476D1CE4E5B9ULL;
    x ^= x >> 27;
    x *= 0x94D049BB133111EBULL;
    x ^= x >> 31;
    return x;
}

typedef struct {
    const uint64_t *syn;
    const uint64_t *bloom;
    const uint64_t *htab;
    uint32_t n;
    uint32_t bmask;
    uint32_t hmask;
    uint32_t tid;
    uint32_t nthreads;
    uint64_t acc3;
} w3_task_t;

static void *w3_worker(void *arg) {
    w3_task_t *t = (w3_task_t *)arg;
    const uint64_t *syn = t->syn;
    const uint64_t *bloom = t->bloom;
    const uint64_t *htab = t->htab;
    uint32_t n = t->n;
    uint32_t bmask = t->bmask;
    uint32_t hmask = t->hmask;
    uint64_t acc = 0;

    for (uint32_t i = t->tid; i < n; i += t->nthreads) {
        uint64_t si = syn[i];
        for (uint32_t j = i + 1; j < n; j++) {
            uint64_t key = si ^ syn[j];
            uint64_t h = hash64(key);
            uint32_t bidx = (uint32_t)(h & bmask);
            if (((bloom[bidx >> 6] >> (bidx & 63u)) & 1ULL) == 0) {
                continue;
            }
            uint32_t slot = (uint32_t)(h & hmask);
            while (htab[slot] != 0) {
                if (htab[slot] == key) {
                    acc++;
                    break;
                }
                slot = (slot + 1u) & hmask;
            }
        }
    }
    t->acc3 = acc;
    return NULL;
}

/* Returns 1 iff accepted(w=1)==0, accepted(w=2)==0, accepted(w=3)==0. */
static int check_no_w123(const uint64_t *syn, uint32_t n, uint32_t nthreads,
                         uint64_t *out_w1, uint64_t *out_w2, uint64_t *out_w3) {
    uint64_t w1 = 0, w2 = 0;
    uint64_t *sorted = xcalloc(n, sizeof(uint64_t));
    for (uint32_t i = 0; i < n; i++) {
        if (syn[i] == 0) w1++;
        sorted[i] = syn[i];
    }
    /* Sort to check w2 */
    u64_u32_t *tmp = xcalloc(n, sizeof(u64_u32_t));
    for (uint32_t i = 0; i < n; i++) {
        tmp[i].key = syn[i];
        tmp[i].val = i;
    }
    qsort(tmp, n, sizeof(u64_u32_t), cmp_u64_u32);
    for (uint32_t i = 1; i < n; i++) {
        if (tmp[i].key == tmp[i - 1].key) {
            w2++;
        }
    }
    free(tmp);
    free(sorted);
    *out_w1 = w1;
    *out_w2 = w2;
    if (w1 > 0 || w2 > 0) {
        *out_w3 = 0;
        return 0;
    }

    /* Build Bloom bitset + open-addressing hash table of nonzero distinct syndromes */
    uint32_t hsize = 16;
    while (hsize < 4u * n) {
        hsize <<= 1;
    }
    uint32_t bbits = hsize << 3;
    if (bbits < (1u << 16)) bbits = 1u << 16;
    if (bbits > (1u << 23)) bbits = 1u << 23; /* max 1 MB bloom */
    uint64_t *bloom = xcalloc(bbits >> 6, sizeof(uint64_t));
    uint64_t *htab = xcalloc(hsize, sizeof(uint64_t));
    uint32_t bmask = bbits - 1u;
    uint32_t hmask = hsize - 1u;

    for (uint32_t i = 0; i < n; i++) {
        uint64_t key = syn[i];
        uint64_t h = hash64(key);
        uint32_t bidx = (uint32_t)(h & bmask);
        bloom[bidx >> 6] |= 1ULL << (bidx & 63u);
        uint32_t slot = (uint32_t)(h & hmask);
        while (htab[slot] != 0) {
            slot = (slot + 1u) & hmask;
        }
        htab[slot] = key;
    }

    uint64_t total_hits = 0;
    if (nthreads <= 1 || n < 2000) {
        w3_task_t task = {syn, bloom, htab, n, bmask, hmask, 0, 1, 0};
        w3_worker(&task);
        total_hits = task.acc3;
    } else {
        pthread_t th[3];
        w3_task_t tasks[3];
        for (uint32_t tid = 0; tid < nthreads; tid++) {
            tasks[tid] = (w3_task_t){syn, bloom, htab, n, bmask, hmask, tid, nthreads, 0};
            if (tid + 1 < nthreads) {
                if (pthread_create(&th[tid], NULL, w3_worker, &tasks[tid]) != 0) {
                    die("pthread_create failed");
                }
            } else {
                w3_worker(&tasks[tid]);
            }
        }
        for (uint32_t tid = 0; tid + 1 < nthreads; tid++) {
            pthread_join(th[tid], NULL);
        }
        for (uint32_t tid = 0; tid < nthreads; tid++) {
            total_hits += tasks[tid].acc3;
        }
    }
    free(bloom);
    free(htab);
    /* Each accepted triple {i,j,l} is hit 3 times across unordered pairs */
    if (total_hits % 3 != 0) {
        die("internal: triple hit count not divisible by 3");
    }
    *out_w3 = total_hits / 3;
    return (*out_w3 == 0);
}

/* ---------------------------------------------------------------- Fast sigma & C2/C3 screen */

typedef struct {
    uint32_t z1, z2, z3;
} triple_t;

typedef struct {
    uint32_t z1, z2;
} pair2_t;

static inline uint32_t eps_of(uint32_t x) {
    return 1u | (x << 1);
}

/* Given sigma[0..nZ-1], count zeros, collisions, and optionally collect pairs & triples */
static void analyze_sigma(const uint64_t *sigma, uint32_t nZ,
                          uint32_t *out_zeros, uint32_t *out_colls,
                          pair2_t **out_pairs, uint32_t *out_npairs,
                          triple_t **out_triples, uint32_t *out_ntriples,
                          int collect) {
    u64_u32_t *arr = xcalloc(nZ, sizeof(u64_u32_t));
    uint32_t zeros = 0;
    for (uint32_t i = 0; i < nZ; i++) {
        if (sigma[i] == 0) zeros++;
        arr[i].key = sigma[i];
        arr[i].val = i;
    }
    qsort(arr, nZ, sizeof(u64_u32_t), cmp_u64_u32);
    uint32_t colls = 0;
    uint32_t i = 0;
    while (i < nZ) {
        uint32_t j = i + 1;
        while (j < nZ && arr[j].key == arr[i].key) j++;
        uint32_t len = j - i;
        if (arr[i].key != 0 && len > 1) {
            colls += len * (len - 1) / 2;
        }
        i = j;
    }
    *out_zeros = zeros;
    *out_colls = colls;
    if (!collect || zeros > 0) {
        free(arr);
        return;
    }

    pair2_t *pairs = xcalloc(colls ? colls : 1, sizeof(pair2_t));
    uint32_t np = 0;
    i = 0;
    while (i < nZ) {
        uint32_t j = i + 1;
        while (j < nZ && arr[j].key == arr[i].key) j++;
        for (uint32_t a = i; a < j; a++) {
            for (uint32_t b = a + 1; b < j; b++) {
                pairs[np].z1 = arr[a].val;
                pairs[np].z2 = arr[b].val;
                np++;
            }
        }
        i = j;
    }
    *out_pairs = pairs;
    *out_npairs = np;

    /* Collect all sigma-triples using Bloom + hash over distinct sigma keys */
    uint32_t hsize = 16;
    while (hsize < 4u * nZ) hsize <<= 1;
    uint32_t bbits = hsize << 3;
    if (bbits < (1u << 16)) bbits = 1u << 16;
    if (bbits > (1u << 22)) bbits = 1u << 22;
    uint64_t *bloom = xcalloc(bbits >> 6, sizeof(uint64_t));
    uint64_t *hkey = xcalloc(hsize, sizeof(uint64_t));
    uint32_t *hstart = xcalloc(hsize, sizeof(uint32_t));
    uint32_t *hend = xcalloc(hsize, sizeof(uint32_t));
    uint32_t bmask = bbits - 1u;
    uint32_t hmask = hsize - 1u;

    /* Build unique sigma groups */
    uint32_t ng = 0;
    uint32_t *gstart = xcalloc(nZ, sizeof(uint32_t));
    uint32_t *gend = xcalloc(nZ, sizeof(uint32_t));
    uint64_t *gkey = xcalloc(nZ, sizeof(uint64_t));
    i = 0;
    while (i < nZ) {
        uint32_t j = i + 1;
        while (j < nZ && arr[j].key == arr[i].key) j++;
        gkey[ng] = arr[i].key;
        gstart[ng] = i;
        gend[ng] = j;
        uint64_t h = hash64(gkey[ng]);
        uint32_t bidx = (uint32_t)(h & bmask);
        bloom[bidx >> 6] |= 1ULL << (bidx & 63u);
        uint32_t slot = (uint32_t)(h & hmask);
        while (hkey[slot] != 0) slot = (slot + 1u) & hmask;
        hkey[slot] = gkey[ng];
        hstart[slot] = i;
        hend[slot] = j;
        ng++;
        i = j;
    }

    uint32_t tcap = 1024;
    uint32_t nt = 0;
    triple_t *triples = xcalloc(tcap, sizeof(triple_t));

    for (uint32_t a = 0; a < ng; a++) {
        uint64_t s1 = gkey[a];
        for (uint32_t b = a + 1; b < ng; b++) {
            uint64_t s2 = gkey[b];
            uint64_t s3 = s1 ^ s2;
            if (s3 <= s2) continue;
            uint64_t h = hash64(s3);
            uint32_t bidx = (uint32_t)(h & bmask);
            if (((bloom[bidx >> 6] >> (bidx & 63u)) & 1ULL) == 0) continue;
            uint32_t slot = (uint32_t)(h & hmask);
            while (hkey[slot] != 0) {
                if (hkey[slot] == s3) {
                    for (uint32_t p1 = gstart[a]; p1 < gend[a]; p1++) {
                        for (uint32_t p2 = gstart[b]; p2 < gend[b]; p2++) {
                            for (uint32_t p3 = hstart[slot]; p3 < hend[slot]; p3++) {
                                if (nt == tcap) {
                                    tcap *= 2;
                                    triple_t *ntab = realloc(triples, (size_t)tcap * sizeof(triple_t));
                                    if (!ntab) die("out of memory");
                                    triples = ntab;
                                }
                                triples[nt].z1 = arr[p1].val;
                                triples[nt].z2 = arr[p2].val;
                                triples[nt].z3 = arr[p3].val;
                                nt++;
                            }
                        }
                    }
                    break;
                }
                slot = (slot + 1u) & hmask;
            }
        }
    }

    free(bloom);
    free(hkey);
    free(hstart);
    free(hend);
    free(gstart);
    free(gend);
    free(gkey);
    free(arr);
    *out_triples = triples;
    *out_ntriples = nt;
}

static uint32_t eval_screen_bad(const uint32_t *mu, const uint32_t *Z,
                                const uint8_t *inP_eps,
                                const pair2_t *pairs, uint32_t npairs,
                                const triple_t *triples, uint32_t ntriples) {
    uint32_t bad = 0;
    for (uint32_t i = 0; i < npairs; i++) {
        uint32_t z1 = pairs[i].z1, z2 = pairs[i].z2;
        uint32_t v = mu[z1] ^ mu[z2];
        uint32_t a = eps_of(Z[z1]), b = eps_of(Z[z2]);
        uint32_t ts[4] = {0, a, b, a ^ b};
        int hit = 0;
        for (int q = 0; q < 4; q++) {
            uint32_t d = v ^ ts[q];
            if (d == 0 || inP_eps[d]) {
                hit = 1;
                break;
            }
        }
        if (hit) bad++;
    }
    for (uint32_t i = 0; i < ntriples; i++) {
        uint32_t z1 = triples[i].z1, z2 = triples[i].z2, z3 = triples[i].z3;
        uint32_t v = mu[z1] ^ mu[z2] ^ mu[z3];
        uint32_t a = eps_of(Z[z1]), b = eps_of(Z[z2]), c = eps_of(Z[z3]);
        if (v == 0 || v == a || v == b || v == c ||
            v == (a ^ b) || v == (a ^ c) || v == (b ^ c) || v == (a ^ b ^ c)) {
            bad++;
        }
    }
    return bad;
}

static void write_design_json(const char *path, uint32_t L, uint32_t r, uint32_t k,
                              uint64_t seed, uint32_t p_trial, uint32_t h_trial,
                              const uint32_t *P, const uint8_t *h) {
    FILE *f = fopen(path, "wb");
    if (!f) die("cannot open output file");
    uint32_t n = (2u << L) - k;
    uint32_t n_copy1 = 0;
    for (uint32_t i = 0; i < k; i++) n_copy1 += h[i];
    fprintf(f, "{\"family\":\"uuv\",\"L\":%u,\"r\":%u,\"k\":%u,\"n\":%u,"
               "\"seed\":%" PRIu64 ",\"p_trial\":%u,\"h_trial\":%u,\"copy1_count\":%u,\"points\":[",
            L, r, k, n, seed, p_trial, h_trial, n_copy1);
    for (uint32_t i = 0; i < k; i++) {
        fprintf(f, "%s%u", i ? "," : "", P[i]);
    }
    fprintf(f, "],\"copies_bits\":\"");
    for (uint32_t i = 0; i < k; i++) {
        fputc(h[i] ? '1' : '0', f);
    }
    fprintf(f, "\"}\n");
    if (fclose(f) != 0) die("close output failed");
}

/* Compute exact syndromes for (P, h) from already-RREF'd M_P and sigma */
static void compute_syndromes(uint32_t k, uint32_t nZ, uint32_t L,
                              const uint32_t *P, const uint8_t *h,
                              const uint32_t *Z, const uint64_t *sigma,
                              const uint32_t *mu, uint64_t *syn) {
    uint32_t M = 1u << L;
    uint8_t *is_p = xcalloc(M, 1);
    uint8_t *h_at = xcalloc(M, 1);
    int32_t *z_pos = xcalloc(M, sizeof(int32_t));
    for (uint32_t x = 0; x < M; x++) z_pos[x] = -1;
    for (uint32_t i = 0; i < k; i++) {
        is_p[P[i]] = 1;
        h_at[P[i]] = h[i];
    }
    for (uint32_t i = 0; i < nZ; i++) {
        z_pos[Z[i]] = (int32_t)i;
    }
    uint32_t col = 0;
    for (uint32_t y = 0; y < 2; y++) {
        for (uint32_t x = 0; x < M; x++) {
            if (is_p[x] && h_at[x] == y) {
                continue; /* punctured */
            }
            if (is_p[x]) {
                syn[col++] = (uint64_t)eps_of(x);
            } else {
                uint32_t zi = (uint32_t)z_pos[x];
                uint64_t lo = (uint64_t)(mu[zi] ^ (y ? eps_of(x) : 0u));
                syn[col++] = (sigma[zi] << (L + 1u)) | lo;
            }
        }
    }
    free(is_p);
    free(h_at);
    free(z_pos);
}

/* Fast local search on h using exact dual basis a'_j(z) (for L <= 12) */
static int run_sa_h(uint32_t k, uint32_t nZ, uint32_t L,
                    const uint32_t *P, const uint32_t *Z,
                    const uint64_t *M_P_orig,
                    const pair2_t *pairs, uint32_t npairs,
                    const triple_t *triples, uint32_t ntriples,
                    uint32_t sa_steps, uint32_t nthreads,
                    uint8_t *h_out, uint32_t *mu_out) {
    /* Compute exact dual basis: augment M_P (k x dimA) with I_k (k x k) and RREF! */
    uint32_t aug_cols = g_dimA + k;
    uint32_t aug_nw = (aug_cols + 63u) / 64u;
    uint64_t *aug = xcalloc((size_t)k * aug_nw, sizeof(uint64_t));
    for (uint32_t i = 0; i < k; i++) {
        memcpy(&aug[(size_t)i * aug_nw], &M_P_orig[(size_t)i * g_wA], (size_t)g_wA * sizeof(uint64_t));
        uint32_t c = g_dimA + i;
        aug[(size_t)i * aug_nw + (c >> 6)] |= 1ULL << (c & 63u);
    }
    uint32_t *piv = xcalloc(k, sizeof(uint32_t));
    if (!m4ri_rref(aug, k, g_dimA, aug_nw, piv, nthreads)) {
        free(aug);
        free(piv);
        return 0;
    }

    /* For each j in 0..k-1, dual function a'_j has bit piv[i] = aug[i, g_dimA + j] */
    /* Evaluate a'_j(z) for all z in Z -> store z_of_j[j] list! */
    uint32_t *z_cnt = xcalloc(k, sizeof(uint32_t));
    uint32_t *z_off = xcalloc(k + 1, sizeof(uint32_t));
    uint64_t *eval_j = xcalloc((size_t)g_wM, sizeof(uint64_t));
    /* First compute full bitmatrix lam[j][w] on M points */
    uint64_t *lam_all = xcalloc((size_t)k * g_wM, sizeof(uint64_t));
    for (uint32_t j = 0; j < k; j++) {
        uint64_t *dst = &lam_all[(size_t)j * g_wM];
        uint32_t col = g_dimA + j;
        uint32_t cw = col >> 6;
        uint64_t cb = 1ULL << (col & 63u);
        for (uint32_t i = 0; i < k; i++) {
            if (aug[(size_t)i * aug_nw + cw] & cb) {
                const uint64_t *arow = &g_A_mat[(size_t)piv[i] * g_wM];
                for (uint32_t w = 0; w < g_wM; w++) {
                    dst[w] ^= arow[w];
                }
            }
        }
        for (uint32_t zi = 0; zi < nZ; zi++) {
            uint32_t z = Z[zi];
            if ((dst[z >> 6] >> (z & 63u)) & 1ULL) {
                z_cnt[j]++;
            }
        }
    }
    free(eval_j);
    free(aug);
    free(piv);

    uint32_t total_nz = 0;
    for (uint32_t j = 0; j < k; j++) {
        z_off[j] = total_nz;
        total_nz += z_cnt[j];
    }
    z_off[k] = total_nz;
    uint32_t *z_list = xcalloc(total_nz ? total_nz : 1, sizeof(uint32_t));
    for (uint32_t j = 0; j < k; j++) {
        const uint64_t *dst = &lam_all[(size_t)j * g_wM];
        uint32_t pos = z_off[j];
        for (uint32_t zi = 0; zi < nZ; zi++) {
            uint32_t z = Z[zi];
            if ((dst[z >> 6] >> (z & 63u)) & 1ULL) {
                z_list[pos++] = zi;
            }
        }
    }
    free(lam_all);
    free(z_cnt);

    uint8_t *inP_eps = xcalloc((size_t)2u << L, 1);
    for (uint32_t j = 0; j < k; j++) {
        inP_eps[eps_of(P[j])] = 1;
    }

    uint32_t *mu = xcalloc(nZ, sizeof(uint32_t));
    uint8_t *h = xcalloc(k, 1);
    for (uint32_t j = 0; j < k; j++) {
        h[j] = (uint8_t)(rng_next() & 1ULL);
        if (h[j]) {
            uint32_t ep = eps_of(P[j]);
            for (uint32_t p = z_off[j]; p < z_off[j + 1]; p++) {
                mu[z_list[p]] ^= ep;
            }
        }
    }

    uint32_t cur = eval_screen_bad(mu, Z, inP_eps, pairs, npairs, triples, ntriples);
    uint32_t best = cur;
    double t_start = 1.5, t_end = 0.05;
    for (uint32_t step = 0; step < sa_steps && cur > 0; step++) {
        uint32_t j = rng_range(k);
        uint32_t ep = eps_of(P[j]);
        for (uint32_t p = z_off[j]; p < z_off[j + 1]; p++) {
            mu[z_list[p]] ^= ep;
        }
        uint32_t nb = eval_screen_bad(mu, Z, inP_eps, pairs, npairs, triples, ntriples);
        int accept = 0;
        if (nb <= cur) {
            accept = 1;
        } else {
            double frac = (double)step / (double)(sa_steps ? sa_steps : 1);
            double temp = t_start * pow(t_end / t_start, frac);
            double prob = exp(-((double)(nb - cur)) / temp);
            double u = (double)(rng_next() >> 11) * (1.0 / 9007199254740992.0);
            if (u < prob) accept = 1;
        }
        if (accept) {
            h[j] ^= 1u;
            cur = nb;
            if (cur < best) {
                best = cur;
                if (best <= 10 || (best % 5 == 0)) {
                    fprintf(stderr, "    [sa-h] step=%u bad=%u\n", step, best);
                }
            }
        } else {
            for (uint32_t p = z_off[j]; p < z_off[j + 1]; p++) {
                mu[z_list[p]] ^= ep;
            }
        }
    }

    int ok = (cur == 0);
    if (ok) {
        memcpy(h_out, h, k);
        memcpy(mu_out, mu, (size_t)nZ * sizeof(uint32_t));
    } else {
        fprintf(stderr, "    [sa-h] ended with best_bad=%u\n", best);
    }
    free(z_off);
    free(z_list);
    free(inP_eps);
    free(mu);
    free(h);
    return ok;
}

int main(int argc, char **argv) {
    uint32_t L = 0, r = 0, k = 0;
    uint64_t seed = 1;
    uint32_t p_trials = 20;
    uint32_t h_batch = 16;
    uint32_t local_p = 0;
    uint32_t sa_h = 0;
    uint32_t max_coll = 0;
    uint32_t nthreads = 3;
    const char *out_path = NULL;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--L") == 0 && i + 1 < argc) {
            L = (uint32_t)parse_ll(argv[++i], 6, 16, "L");
        } else if (strcmp(argv[i], "--r") == 0 && i + 1 < argc) {
            r = (uint32_t)parse_ll(argv[++i], 1, 7, "r");
        } else if (strcmp(argv[i], "--k") == 0 && i + 1 < argc) {
            k = (uint32_t)parse_ll(argv[++i], 1, 65535, "k");
        } else if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) {
            seed = (uint64_t)parse_ll(argv[++i], 0, LLONG_MAX, "seed");
        } else if (strcmp(argv[i], "--p-trials") == 0 && i + 1 < argc) {
            p_trials = (uint32_t)parse_ll(argv[++i], 1, 100000, "p-trials");
        } else if (strcmp(argv[i], "--h-batch") == 0 && i + 1 < argc) {
            h_batch = (uint32_t)parse_ll(argv[++i], 1, 64, "h-batch");
        } else if (strcmp(argv[i], "--local-p") == 0 && i + 1 < argc) {
            local_p = (uint32_t)parse_ll(argv[++i], 0, 50000, "local-p");
        } else if (strcmp(argv[i], "--sa-h") == 0 && i + 1 < argc) {
            sa_h = (uint32_t)parse_ll(argv[++i], 0, 1000000, "sa-h");
        } else if (strcmp(argv[i], "--max-coll") == 0 && i + 1 < argc) {
            max_coll = (uint32_t)parse_ll(argv[++i], 0, 10000, "max-coll");
        } else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) {
            nthreads = (uint32_t)parse_ll(argv[++i], 1, 3, "threads");
        } else if (strcmp(argv[i], "--out") == 0 && i + 1 < argc) {
            out_path = argv[++i];
        } else {
            fprintf(stderr, "unknown or incomplete option: %s\n", argv[i]);
            return 2;
        }
    }
    if (L == 0 || r == 0 || k == 0 || out_path == NULL) {
        fprintf(stderr, "usage: %s --L L --r r --k k --out FILE [--seed S] [--p-trials N] "
                        "[--h-batch B] [--local-p I] [--sa-h S] [--max-coll C] [--threads 1..3]\n",
                argv[0]);
        return 2;
    }
    if (2u * r + 1u >= L) {
        die("need 2r + 1 < L");
    }

    double t0 = now_sec();
    build_rm(L, r);
    if (k >= g_dimA) {
        die("k must be < dimA");
    }
    uint32_t t_dim = g_dimA - k;
    uint32_t r_chk = t_dim + L + 1u;
    if (r_chk > 64u) {
        die("r_chk = (dimA - k) + L + 1 exceeds 64");
    }
    uint32_t nZ = g_M - k;
    uint32_t n_cols = (2u << L) - k;
    fprintf(stderr, "[init] L=%u r=%u dimA=%u k=%u t=%u r_chk=%u n=%u (%.2fs)\n",
            L, r, g_dimA, k, t_dim, r_chk, n_cols, now_sec() - t0);

    rng_state = seed ^ 0xA5A5A5A5A5A5A5A5ULL;

    uint32_t rhs_bits = h_batch * (L + 1u);
    uint32_t aug_cols = g_dimA + rhs_bits;
    uint32_t aug_nw = (aug_cols + 63u) / 64u;

    uint64_t *mat = xcalloc((size_t)k * aug_nw, sizeof(uint64_t));
    uint32_t *piv_col = xcalloc(k, sizeof(uint32_t));
    uint8_t *is_piv = xcalloc(g_dimA, 1);
    uint32_t *free_col = xcalloc(t_dim, sizeof(uint32_t));
    uint32_t *perm = xcalloc(g_M, sizeof(uint32_t));
    uint32_t *P = xcalloc(k, sizeof(uint32_t));
    uint32_t *Z = xcalloc(nZ, sizeof(uint32_t));
    uint8_t *inP = xcalloc(g_M, 1);
    uint8_t *inP_eps = xcalloc((size_t)2u << L, 1);
    uint8_t *h_all = xcalloc((size_t)h_batch * k, 1);
    uint64_t *sigma = xcalloc(nZ, sizeof(uint64_t));
    uint64_t *ap_rows = xcalloc((size_t)t_dim * g_wM, sizeof(uint64_t));
    uint64_t *ab_rows = xcalloc((size_t)(L + 1u) * g_wM, sizeof(uint64_t));
    uint32_t *mu = xcalloc(nZ, sizeof(uint32_t));
    uint64_t *syn = xcalloc(n_cols, sizeof(uint64_t));

    for (uint32_t x = 0; x < g_M; x++) perm[x] = x;

    int solved = 0;
    for (uint32_t pt = 0; pt < p_trials && !solved; pt++) {
        double tp0 = now_sec();
        /* Random k-subset P */
        for (uint32_t i = 0; i < k; i++) {
            uint32_t j = i + rng_range(g_M - i);
            uint32_t tmp = perm[i];
            perm[i] = perm[j];
            perm[j] = tmp;
            P[i] = perm[i];
        }
        qsort(P, k, sizeof(uint32_t), cmp_u32);

        /* Optional local search on P to reduce zeros & collisions (for tight-t small L) */
        if (local_p > 0) {
            uint32_t best_score = UINT32_MAX;
            uint64_t *pmat = xcalloc((size_t)k * g_wA, sizeof(uint64_t));
            uint32_t *Pn = xcalloc(k, sizeof(uint32_t));
            /* First get an independent P */
            for (;;) {
                for (uint32_t i = 0; i < k; i++) {
                    memcpy(&pmat[(size_t)i * g_wA], &g_eval_rows[(size_t)P[i] * g_wA],
                           (size_t)g_wA * sizeof(uint64_t));
                }
                if (m4ri_rref(pmat, k, g_dimA, g_wA, piv_col, 1)) break;
                for (uint32_t i = 0; i < k; i++) {
                    uint32_t j = i + rng_range(g_M - i);
                    uint32_t tmp = perm[i]; perm[i] = perm[j]; perm[j] = tmp;
                    P[i] = perm[i];
                }
                qsort(P, k, sizeof(uint32_t), cmp_u32);
            }
            for (uint32_t it = 0; it <= local_p; it++) {
                uint32_t swap_idx = 0, new_pt = 0;
                memcpy(Pn, P, (size_t)k * sizeof(uint32_t));
                if (it > 0) {
                    memset(inP, 0, g_M);
                    for (uint32_t i = 0; i < k; i++) inP[P[i]] = 1;
                    swap_idx = rng_range(k);
                    do { new_pt = rng_range(g_M); } while (inP[new_pt]);
                    Pn[swap_idx] = new_pt;
                    qsort(Pn, k, sizeof(uint32_t), cmp_u32);
                }
                for (uint32_t i = 0; i < k; i++) {
                    memcpy(&pmat[(size_t)i * g_wA], &g_eval_rows[(size_t)Pn[i] * g_wA],
                           (size_t)g_wA * sizeof(uint64_t));
                }
                if (!m4ri_rref(pmat, k, g_dimA, g_wA, piv_col, 1)) continue;
                memset(is_piv, 0, g_dimA);
                for (uint32_t i = 0; i < k; i++) is_piv[piv_col[i]] = 1;
                uint32_t nf = 0;
                for (uint32_t c = 0; c < g_dimA; c++) if (!is_piv[c]) free_col[nf++] = c;
                memset(ap_rows, 0, (size_t)t_dim * g_wM * sizeof(uint64_t));
                for (uint32_t u = 0; u < t_dim; u++) {
                    uint32_t fc = free_col[u];
                    uint64_t *dst = &ap_rows[(size_t)u * g_wM];
                    memcpy(dst, &g_A_mat[(size_t)fc * g_wM], (size_t)g_wM * sizeof(uint64_t));
                    for (uint32_t i = 0; i < k; i++) {
                        if (get_bit(&pmat[(size_t)i * g_wA], fc)) {
                            xor_rows(dst, &g_A_mat[(size_t)piv_col[i] * g_wM], g_wM);
                        }
                    }
                }
                memset(inP, 0, g_M);
                for (uint32_t i = 0; i < k; i++) inP[Pn[i]] = 1;
                uint32_t zi = 0;
                for (uint32_t x = 0; x < g_M; x++) {
                    if (!inP[x]) {
                        uint64_t sv = 0;
                        for (uint32_t u = 0; u < t_dim; u++) {
                            if ((ap_rows[(size_t)u * g_wM + (x >> 6)] >> (x & 63u)) & 1ULL) {
                                sv |= 1ULL << u;
                            }
                        }
                        sigma[zi++] = sv;
                    }
                }
                uint32_t zeros = 0, colls = 0;
                analyze_sigma(sigma, nZ, &zeros, &colls, NULL, NULL, NULL, NULL, 0);
                uint32_t sc = 1000u * zeros + colls;
                if (sc <= best_score) {
                    best_score = sc;
                    memcpy(P, Pn, (size_t)k * sizeof(uint32_t));
                    if (best_score == 0) break;
                }
            }
            free(pmat);
            free(Pn);
            fprintf(stderr, "  [p_trial %u] after local-p: best_score=%u (%.2fs)\n",
                    pt, best_score, now_sec() - tp0);
        }

        /* Build Z and inP_eps */
        memset(inP, 0, g_M);
        memset(inP_eps, 0, (size_t)2u << L);
        for (uint32_t i = 0; i < k; i++) {
            inP[P[i]] = 1;
            inP_eps[eps_of(P[i])] = 1;
        }
        uint32_t zi = 0;
        for (uint32_t x = 0; x < g_M; x++) {
            if (!inP[x]) Z[zi++] = x;
        }

        /* Generate h_batch random h trials and pack into augmented M_P */
        memset(mat, 0, (size_t)k * aug_nw * sizeof(uint64_t));
        for (uint32_t tr = 0; tr < h_batch; tr++) {
            uint8_t *ht = &h_all[(size_t)tr * k];
            for (uint32_t i = 0; i < k; i++) {
                ht[i] = (uint8_t)(rng_next() & 1ULL);
            }
        }
        for (uint32_t i = 0; i < k; i++) {
            uint64_t *row = &mat[(size_t)i * aug_nw];
            memcpy(row, &g_eval_rows[(size_t)P[i] * g_wA], (size_t)g_wA * sizeof(uint64_t));
            uint32_t ep = eps_of(P[i]);
            for (uint32_t tr = 0; tr < h_batch; tr++) {
                if (h_all[(size_t)tr * k + i]) {
                    uint32_t base = g_dimA + tr * (L + 1u);
                    for (uint32_t b = 0; b <= L; b++) {
                        if ((ep >> b) & 1u) {
                            uint32_t c = base + b;
                            row[c >> 6] |= 1ULL << (c & 63u);
                        }
                    }
                }
            }
        }

        int indep = m4ri_rref(mat, k, g_dimA, aug_nw, piv_col, nthreads);
        if (!indep) {
            fprintf(stderr, "  [p_trial %u] dependent P (%.2fs)\n", pt, now_sec() - tp0);
            continue;
        }

        /* Extract A_P basis and evaluate sigma on Z */
        memset(is_piv, 0, g_dimA);
        for (uint32_t i = 0; i < k; i++) is_piv[piv_col[i]] = 1;
        uint32_t nf = 0;
        for (uint32_t c = 0; c < g_dimA; c++) {
            if (!is_piv[c]) free_col[nf++] = c;
        }
        memset(ap_rows, 0, (size_t)t_dim * g_wM * sizeof(uint64_t));
        for (uint32_t u = 0; u < t_dim; u++) {
            uint32_t fc = free_col[u];
            uint64_t *dst = &ap_rows[(size_t)u * g_wM];
            memcpy(dst, &g_A_mat[(size_t)fc * g_wM], (size_t)g_wM * sizeof(uint64_t));
            for (uint32_t i = 0; i < k; i++) {
                if (get_bit(&mat[(size_t)i * aug_nw], fc)) {
                    xor_rows(dst, &g_A_mat[(size_t)piv_col[i] * g_wM], g_wM);
                }
            }
        }
        for (uint32_t zj = 0; zj < nZ; zj++) {
            uint32_t z = Z[zj];
            uint64_t sv = 0;
            for (uint32_t u = 0; u < t_dim; u++) {
                if ((ap_rows[(size_t)u * g_wM + (z >> 6)] >> (z & 63u)) & 1ULL) {
                    sv |= 1ULL << u;
                }
            }
            sigma[zj] = sv;
        }

        uint32_t zeros = 0, colls = 0, npairs = 0, ntriples = 0;
        pair2_t *pairs = NULL;
        triple_t *triples = NULL;
        analyze_sigma(sigma, nZ, &zeros, &colls, &pairs, &npairs, &triples, &ntriples, 1);
        fprintf(stderr, "  [p_trial %u] indep=1 zeros=%u colls=%u triples=%u (rref+sig %.2fs)\n",
                pt, zeros, colls, ntriples, now_sec() - tp0);
        if (zeros > 0 || colls > max_coll) {
            free(pairs);
            free(triples);
            continue;
        }

        /* Evaluate batched random h trials */
        for (uint32_t tr = 0; tr < h_batch && !solved; tr++) {
            memset(ab_rows, 0, (size_t)(L + 1u) * g_wM * sizeof(uint64_t));
            uint32_t base = g_dimA + tr * (L + 1u);
            for (uint32_t b = 0; b <= L; b++) {
                uint32_t c = base + b;
                uint64_t *dst = &ab_rows[(size_t)b * g_wM];
                for (uint32_t i = 0; i < k; i++) {
                    if (get_bit(&mat[(size_t)i * aug_nw], c)) {
                        xor_rows(dst, &g_A_mat[(size_t)piv_col[i] * g_wM], g_wM);
                    }
                }
            }
            for (uint32_t zj = 0; zj < nZ; zj++) {
                uint32_t z = Z[zj];
                uint32_t mv = 0;
                for (uint32_t b = 0; b <= L; b++) {
                    if ((ab_rows[(size_t)b * g_wM + (z >> 6)] >> (z & 63u)) & 1ULL) {
                        mv |= 1u << b;
                    }
                }
                mu[zj] = mv;
            }
            uint32_t bad = eval_screen_bad(mu, Z, inP_eps, pairs, npairs, triples, ntriples);
            if (bad == 0) {
                /* Confirm exact w=1,2,3=0 directly on full syndromes! */
                const uint8_t *ht = &h_all[(size_t)tr * k];
                compute_syndromes(k, nZ, L, P, ht, Z, sigma, mu, syn);
                uint64_t w1 = 0, w2 = 0, w3 = 0;
                double tw = now_sec();
                if (check_no_w123(syn, n_cols, nthreads, &w1, &w2, &w3)) {
                    fprintf(stderr, "  [HIT!] p_trial=%u h_trial=%u w1=%" PRIu64 " w2=%" PRIu64
                                    " w3=%" PRIu64 " (w123=%.2fs, total=%.2fs)\n",
                            pt, tr, w1, w2, w3, now_sec() - tw, now_sec() - t0);
                    write_design_json(out_path, L, r, k, seed, pt, tr, P, ht);
                    solved = 1;
                } else {
                    fprintf(stderr, "  [warn] screen=0 but exact w123=(%" PRIu64 ",%" PRIu64 ",%" PRIu64 ")\n",
                            w1, w2, w3);
                }
            }
        }

        /* Optional SA on h if random batch did not hit */
        if (!solved && sa_h > 0) {
            uint64_t *mp_orig = xcalloc((size_t)k * g_wA, sizeof(uint64_t));
            for (uint32_t i = 0; i < k; i++) {
                memcpy(&mp_orig[(size_t)i * g_wA], &g_eval_rows[(size_t)P[i] * g_wA],
                       (size_t)g_wA * sizeof(uint64_t));
            }
            uint8_t *h_sol = xcalloc(k, 1);
            if (run_sa_h(k, nZ, L, P, Z, mp_orig, pairs, npairs, triples, ntriples,
                         sa_h, nthreads, h_sol, mu)) {
                compute_syndromes(k, nZ, L, P, h_sol, Z, sigma, mu, syn);
                uint64_t w1 = 0, w2 = 0, w3 = 0;
                if (check_no_w123(syn, n_cols, nthreads, &w1, &w2, &w3)) {
                    fprintf(stderr, "  [HIT SA!] p_trial=%u w1=0 w2=0 w3=0 (total=%.2fs)\n",
                            pt, now_sec() - t0);
                    write_design_json(out_path, L, r, k, seed, pt, h_batch, P, h_sol);
                    solved = 1;
                }
            }
            free(h_sol);
            free(mp_orig);
        }

        free(pairs);
        free(triples);
    }

    free(mat);
    free(piv_col);
    free(is_piv);
    free(free_col);
    free(perm);
    free(P);
    free(Z);
    free(inP);
    free(inP_eps);
    free(h_all);
    free(sigma);
    free(ap_rows);
    free(ab_rows);
    free(mu);
    free(syn);
    free(g_monos);
    free(g_A_mat);
    free(g_eval_rows);

    if (!solved) {
        fprintf(stderr, "[done] no design found (%.2fs)\n", now_sec() - t0);
        return 1;
    }
    return 0;
}
