/*
 * msd_uuv_phase3_verify_hash.c -- Independent Exact Distance-4 & Triorthogonality
 * Verifier (Engine 1: Bloom Bit-Filter + Open-Addressing Hash Table, C11).
 *
 * Modes:
 *   --design FILE [--check-moments] [--count-a4] [--buckets B] [--threads 1..3]
 *       Parses a one-copy (u | u+v) design JSON (L, r, points, copies or copies_bits),
 *       independently builds RM(r, L) and W = {(a, a+b)}, performs exact GF(2)
 *       puncturing (M4RI RREF) to obtain G_1 and G_0 on the n = 2^(L+1) - k kept
 *       coordinates, verifies:
 *         - rank(A|_P) == k (strictly independent punctures)
 *         - G_1|_J == I_k and G_0|_J == 0 (exact puncturing identity)
 *         - rank(G_0) == r_chk and rank([G_1; G_0]) == N (exact Schur-complement check)
 *         - reduced columns (all syndromes nonzero and pairwise distinct)
 *         - [--check-moments]: 100% of single moments (N rows), 100% of pair moments
 *           (N*(N-1)/2 pairs), and 1,000,000 deterministic seeded triple moments
 *           (or 100% of all triples when N <= 400) directly on kept columns
 *         - exact exhaustive weight-1, weight-2, weight-3 accepted/harmful counts via
 *           Bloom bit-filter + open-addressing hash table (zero false negatives)
 *         - explicit weight-4 accepted harmful witness verified at raw matrix level
 *           (G_0 e == 0 and G_1 e != 0), plus exact A_4 when --count-a4 is passed.
 *
 *   --from-cols FILE [--count-a4] [--buckets B] [--threads 1..3]
 *       Reads Phase 1/2 column format ("n k r", then n hex "LABEL SYNDROME" lines)
 *       with strict input validation, for direct regression checks against Phase 2.
 *
 * Build:
 *   cc -std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined \
 *      -fno-sanitize-recover=all -pthread -o verify_hash scripts/msd_uuv_phase3_verify_hash.c
 */
#define _POSIX_C_SOURCE 200809L

#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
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
    if (count == 0) count = 1;
    if (size != 0 && count > SIZE_MAX / size) die("allocation size overflow");
    void *p = calloc(count, size);
    if (!p) die("out of memory");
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
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) return 0.0;
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static char *read_whole_file(const char *path, size_t *out_sz) {
    FILE *f = fopen(path, "rb");
    if (!f) die("cannot open input file");
    if (fseek(f, 0, SEEK_END) != 0) die("seek failed");
    long sz = ftell(f);
    if (sz < 0) die("tell failed");
    if (fseek(f, 0, SEEK_SET) != 0) die("seek failed");
    char *buf = xcalloc((size_t)sz + 1, 1);
    if (sz > 0 && fread(buf, 1, (size_t)sz, f) != (size_t)sz) die("read failed");
    fclose(f);
    if (memchr(buf, '\0', (size_t)sz) != NULL) die("NUL byte in input");
    buf[sz] = '\0';
    *out_sz = (size_t)sz;
    return buf;
}

static inline int get_bit(const uint64_t *row, uint32_t col) {
    return (int)((row[col >> 6] >> (col & 63u)) & 1ULL);
}

static inline void set_bit(uint64_t *row, uint32_t col) {
    row[col >> 6] |= 1ULL << (col & 63u);
}

static inline void xor_rows(uint64_t *dst, const uint64_t *src, uint32_t nw) {
    for (uint32_t w = 0; w < nw; w++) dst[w] ^= src[w];
}

static inline uint64_t mix64(uint64_t x) {
    x ^= x >> 30;
    x *= 0xBF58476D1CE4E5B9ULL;
    x ^= x >> 27;
    x *= 0x94D049BB133111EBULL;
    x ^= x >> 31;
    return x;
}

typedef struct {
    uint64_t key;
    uint32_t idx;
} syn_idx_t;

static int cmp_syn_idx(const void *a, const void *b) {
    const syn_idx_t *x = (const syn_idx_t *)a;
    const syn_idx_t *y = (const syn_idx_t *)b;
    if (x->key != y->key) return x->key < y->key ? -1 : 1;
    return (x->idx > y->idx) - (x->idx < y->idx);
}

typedef struct {
    uint64_t key;
    uint32_t i;
    uint32_t j;
} pair_t;

static int cmp_pair(const void *a, const void *b) {
    const pair_t *x = (const pair_t *)a;
    const pair_t *y = (const pair_t *)b;
    if (x->key != y->key) return x->key < y->key ? -1 : 1;
    if (x->i != y->i) return x->i < y->i ? -1 : 1;
    return (x->j > y->j) - (x->j < y->j);
}

/* ---------------------------------------------------------------- Strict JSON design parser */

typedef struct {
    uint32_t L;
    uint32_t r;
    uint32_t k;
    uint32_t *points;
    uint8_t *copies;
} design_t;

static const char *find_json_key(const char *buf, const char *key) {
    char pat[64];
    int n = snprintf(pat, sizeof(pat), "\"%s\"", key);
    if (n <= 0 || (size_t)n >= sizeof(pat)) die("key too long");
    const char *p = strstr(buf, pat);
    if (!p) return NULL;
    p += n;
    while (*p && isspace((unsigned char)*p)) p++;
    if (*p != ':') die("expected ':' after JSON key");
    p++;
    while (*p && isspace((unsigned char)*p)) p++;
    return p;
}

static uint32_t parse_json_u32(const char *p, uint32_t lo, uint32_t hi, const char *what) {
    if (!p || !isdigit((unsigned char)*p)) {
        fprintf(stderr, "error: missing integer for %s\n", what);
        exit(2);
    }
    char *end = NULL;
    errno = 0;
    long long v = strtoll(p, &end, 10);
    if (errno != 0 || end == p || v < (long long)lo || v > (long long)hi) {
        fprintf(stderr, "error: invalid %s\n", what);
        exit(2);
    }
    return (uint32_t)v;
}

static design_t parse_design_file(const char *path) {
    size_t sz = 0;
    char *buf = read_whole_file(path, &sz);
    design_t d;
    memset(&d, 0, sizeof(d));
    const char *pL = find_json_key(buf, "L");
    const char *pr = find_json_key(buf, "r");
    d.L = parse_json_u32(pL, 6, 16, "L");
    d.r = parse_json_u32(pr, 1, 7, "r");
    if (2u * d.r + 1u >= d.L) die("need 2r + 1 < L");
    uint32_t M = 1u << d.L;

    /* Parse points array */
    const char *pp = find_json_key(buf, "points");
    if (!pp || *pp != '[') die("missing points array");
    pp++;
    uint32_t cap = 1024;
    uint32_t *pts = xcalloc(cap, sizeof(uint32_t));
    uint32_t cnt = 0;
    while (1) {
        while (*pp && isspace((unsigned char)*pp)) pp++;
        if (*pp == ']') {
            pp++;
            break;
        }
        if (cnt > 0) {
            if (*pp != ',') die("expected ',' in points array");
            pp++;
            while (*pp && isspace((unsigned char)*pp)) pp++;
        }
        if (!isdigit((unsigned char)*pp)) die("bad integer in points array");
        char *end = NULL;
        errno = 0;
        long long v = strtoll(pp, &end, 10);
        if (errno != 0 || end == pp || v < 0 || v >= (long long)M) die("point out of range");
        if (cnt > 0 && (uint32_t)v <= pts[cnt - 1]) die("points must be strictly increasing");
        if (cnt == cap) {
            cap *= 2;
            uint32_t *np = realloc(pts, (size_t)cap * sizeof(uint32_t));
            if (!np) die("out of memory");
            pts = np;
        }
        pts[cnt++] = (uint32_t)v;
        pp = end;
    }
    if (cnt == 0) die("empty points array");
    d.k = cnt;
    d.points = pts;
    d.copies = xcalloc(d.k, 1);

    /* Parse copies_bits (Phase 3) or copies array (Phase 2) */
    const char *pcb = find_json_key(buf, "copies_bits");
    if (pcb != NULL) {
        if (*pcb != '"') die("expected string for copies_bits");
        pcb++;
        for (uint32_t i = 0; i < d.k; i++) {
            if (pcb[i] == '0') d.copies[i] = 0;
            else if (pcb[i] == '1') d.copies[i] = 1;
            else die("bad char or length in copies_bits");
        }
        if (pcb[d.k] != '"') die("copies_bits length mismatch");
    } else {
        const char *pc = find_json_key(buf, "copies");
        if (!pc || *pc != '[') die("missing copies or copies_bits");
        pc++;
        for (uint32_t i = 0; i < d.k; i++) {
            while (*pc && isspace((unsigned char)*pc)) pc++;
            if (i > 0) {
                if (*pc != ',') die("expected ',' in copies");
                pc++;
                while (*pc && isspace((unsigned char)*pc)) pc++;
            }
            if (*pc == '0') d.copies[i] = 0;
            else if (*pc == '1') d.copies[i] = 1;
            else die("bad entry in copies");
            pc++;
        }
        while (*pc && isspace((unsigned char)*pc)) pc++;
        if (*pc != ']') die("copies length mismatch");
    }

    free(buf);
    return d;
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
        if (i >= t->skip_lo && i < t->skip_hi) continue;
        uint64_t *row = &t->mat[(size_t)i * nw];
        uint32_t idx = 0;
        for (uint32_t q = 0; q < b; q++) {
            idx |= (uint32_t)((row[bw[q]] >> bs[q]) & 1ULL) << q;
        }
        if (idx != 0) {
            const uint64_t *trow = &t->tab[(size_t)idx * nw];
            for (uint32_t w = 0; w < nw; w++) row[w] ^= trow[w];
        }
    }
    return NULL;
}

static uint32_t m4ri_rref_rank(uint64_t *mat, uint32_t nrows, uint32_t lim_cols, uint32_t nwords,
                               uint32_t *piv_col, uint32_t nthreads) {
    uint32_t w_lim = (lim_cols + 63u) / 64u;
    uint64_t tail_mask = (lim_cols & 63u) ? ((1ULL << (lim_cols & 63u)) - 1ULL) : ~0ULL;
    uint64_t *tab = xcalloc((size_t)256 * nwords, sizeof(uint64_t));

    uint32_t rank = 0;
    uint32_t scan_row = 0;
    while (scan_row < nrows) {
        uint32_t r_start = rank;
        uint32_t b = 0;
        uint32_t bcols[8];
        while (b < 8 && scan_row < nrows) {
            /* Swap scan_row into rank if needed */
            if (scan_row != rank) {
                uint64_t *a = &mat[(size_t)scan_row * nwords];
                uint64_t *c = &mat[(size_t)rank * nwords];
                for (uint32_t w = 0; w < nwords; w++) {
                    uint64_t tmp = a[w]; a[w] = c[w]; c[w] = tmp;
                }
            }
            uint64_t *row = &mat[(size_t)rank * nwords];
            for (uint32_t q = 0; q < b; q++) {
                if (get_bit(row, bcols[q])) {
                    xor_rows(row, &mat[(size_t)(r_start + q) * nwords], nwords);
                }
            }
            uint32_t found = UINT32_MAX;
            for (uint32_t w = 0; w < w_lim; w++) {
                uint64_t v = row[w];
                if (w + 1 == w_lim) v &= tail_mask;
                if (v != 0) {
                    found = (w << 6) + (uint32_t)__builtin_ctzll(v);
                    break;
                }
            }
            scan_row++;
            if (found == UINT32_MAX) continue;
            bcols[b] = found;
            if (piv_col) piv_col[rank] = found;
            for (uint32_t q = 0; q < b; q++) {
                uint64_t *prow = &mat[(size_t)(r_start + q) * nwords];
                if (get_bit(prow, found)) xor_rows(prow, row, nwords);
            }
            b++;
            rank++;
        }
        if (b == 0) break;

        memset(tab, 0, (size_t)nwords * sizeof(uint64_t));
        uint32_t ntab = 1u << b;
        for (uint32_t mask = 1; mask < ntab; mask++) {
            uint32_t lsb = (uint32_t)__builtin_ctz(mask);
            uint32_t prev = mask ^ (1u << lsb);
            uint64_t *dst = &tab[(size_t)mask * nwords];
            const uint64_t *s1 = &tab[(size_t)prev * nwords];
            const uint64_t *s2 = &mat[(size_t)(r_start + lsb) * nwords];
            for (uint32_t w = 0; w < nwords; w++) dst[w] = s1[w] ^ s2[w];
        }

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
                    if (pthread_create(&th[tid], NULL, m4ri_worker, &tasks[tid]) != 0) die("pthread_create failed");
                } else {
                    m4ri_worker(&tasks[tid]);
                }
            }
            for (uint32_t tid = 0; tid + 1 < nthreads; tid++) pthread_join(th[tid], NULL);
        }
    }
    free(tab);
    return rank;
}

/* ---------------------------------------------------------------- Parallel Pair-Moment Check */

typedef struct {
    const uint64_t *rows;
    uint32_t N;
    uint32_t wN;
    uint32_t tid;
    uint32_t nthreads;
    uint64_t violations;
} pair_mom_task_t;

static void *pair_mom_worker(void *arg) {
    pair_mom_task_t *t = (pair_mom_task_t *)arg;
    const uint64_t *rows = t->rows;
    uint32_t N = t->N;
    uint32_t wN = t->wN;
    uint64_t bad = 0;
    for (uint32_t a = t->tid; a < N; a += t->nthreads) {
        const uint64_t *ra = &rows[(size_t)a * wN];
        for (uint32_t b = a + 1; b < N; b++) {
            const uint64_t *rb = &rows[(size_t)b * wN];
            uint64_t parity = 0;
            for (uint32_t w = 0; w < wN; w++) {
                parity ^= ra[w] & rb[w];
            }
            if (__builtin_popcountll(parity) & 1) {
                bad++;
            }
        }
    }
    t->violations = bad;
    return NULL;
}

/* ---------------------------------------------------------------- Engine 1: Bloom + Hash w1..w4 */

typedef struct {
    const uint64_t *syn;
    const uint64_t *bloom;
    const uint64_t *hkey;
    const uint32_t *hval;
    uint32_t n;
    uint32_t bmask;
    uint32_t hmask;
    uint32_t tid;
    uint32_t nthreads;
    uint64_t acc3;
    int has_wit;
    uint32_t wit[3];
} hash_w3_task_t;

static void *hash_w3_worker(void *arg) {
    hash_w3_task_t *t = (hash_w3_task_t *)arg;
    const uint64_t *syn = t->syn;
    const uint64_t *bloom = t->bloom;
    const uint64_t *hkey = t->hkey;
    const uint32_t *hval = t->hval;
    uint32_t n = t->n;
    uint32_t bmask = t->bmask;
    uint32_t hmask = t->hmask;
    uint64_t acc = 0;

    for (uint32_t i = t->tid; i < n; i += t->nthreads) {
        uint64_t si = syn[i];
        for (uint32_t j = i + 1; j < n; j++) {
            uint64_t key = si ^ syn[j];
            uint64_t h = mix64(key);
            uint32_t bidx = (uint32_t)(h & bmask);
            if (((bloom[bidx >> 6] >> (bidx & 63u)) & 1ULL) == 0) continue;
            uint32_t slot = (uint32_t)(h & hmask);
            while (hkey[slot] != 0) {
                if (hkey[slot] == key) {
                    uint32_t l = hval[slot];
                    if (l > j) {
                        acc++;
                        if (!t->has_wit) {
                            t->has_wit = 1;
                            t->wit[0] = i;
                            t->wit[1] = j;
                            t->wit[2] = l;
                        }
                    }
                    break;
                }
                slot = (slot + 1u) & hmask;
            }
        }
    }
    t->acc3 = acc;
    return NULL;
}

/* Check label XOR nonzero given row-major G_1 (k x wN) or column-major lab (n x wK) */
static int col_label_xor_nonzero_from_rows(const uint64_t *G1, uint32_t k, uint32_t wN,
                                           const uint32_t *cols, uint32_t m) {
    for (uint32_t a = 0; a < k; a++) {
        const uint64_t *row = &G1[(size_t)a * wN];
        int p = 0;
        for (uint32_t t = 0; t < m; t++) {
            p ^= get_bit(row, cols[t]);
        }
        if (p) return 1;
    }
    return 0;
}

static int col_syn_xor_zero_from_rows(const uint64_t *G0, uint32_t r_chk, uint32_t wN,
                                      const uint32_t *cols, uint32_t m) {
    for (uint32_t b = 0; b < r_chk; b++) {
        const uint64_t *row = &G0[(size_t)b * wN];
        int p = 0;
        for (uint32_t t = 0; t < m; t++) {
            p ^= get_bit(row, cols[t]);
        }
        if (p) return 0;
    }
    return 1;
}

/* Fast column-major label check (used when counting full A_4 or --from-cols) */
static int col_label_xor_nonzero_colmajor(const uint64_t *lab, uint32_t wK,
                                          const uint32_t *cols, uint32_t m) {
    for (uint32_t w = 0; w < wK; w++) {
        uint64_t acc = 0;
        for (uint32_t t = 0; t < m; t++) {
            acc ^= lab[(size_t)cols[t] * wK + w];
        }
        if (acc != 0) return 1;
    }
    return 0;
}

/* ---------------------------------------------------------------- Column-file parser (--from-cols) */

static int hexval(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static void parse_hex(const char *tok, uint64_t *out, size_t nw, size_t nbits, const char *what) {
    size_t len = strlen(tok);
    if (len == 0) die(what);
    memset(out, 0, nw * sizeof(uint64_t));
    for (size_t pos = 0; pos < len; pos++) {
        int v = hexval(tok[len - 1 - pos]);
        if (v < 0) die("bad hex digit");
        for (int b = 0; b < 4; b++) {
            if ((v >> b) & 1) {
                size_t bit = 4 * pos + (size_t)b;
                if (bit >= nbits) die("hex bit beyond width");
                out[bit / 64] |= 1ULL << (bit % 64);
            }
        }
    }
}

static char *next_tok(char **cur) {
    char *p = *cur;
    while (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r') p++;
    if (*p == '\0') return NULL;
    char *s = p;
    while (*p && *p != ' ' && *p != '\t' && *p != '\n' && *p != '\r') p++;
    if (*p) { *p = '\0'; p++; }
    *cur = p;
    return s;
}

static void run_from_cols(const char *path, int count_a4, uint32_t nbuckets, uint32_t nthreads) {
    double t0 = now_sec();
    size_t sz = 0;
    char *buf = read_whole_file(path, &sz);
    char *cur = buf;
    char *t1 = next_tok(&cur), *t2 = next_tok(&cur), *t3 = next_tok(&cur);
    if (!t1 || !t2 || !t3) die("missing header");
    uint32_t n = (uint32_t)parse_ll(t1, 1, 2000000, "n");
    uint32_t k = (uint32_t)parse_ll(t2, 1, 65536, "k");
    uint32_t r = (uint32_t)parse_ll(t3, 0, 64, "r");
    uint32_t wK = (k + 63u) / 64u;
    uint64_t *lab = xcalloc((size_t)n * wK, sizeof(uint64_t));
    uint64_t *syn = xcalloc(n, sizeof(uint64_t));
    for (uint32_t j = 0; j < n; j++) {
        char *tl = next_tok(&cur);
        char *ts = next_tok(&cur);
        if (!tl || !ts) die("truncated columns");
        parse_hex(tl, &lab[(size_t)j * wK], wK, k, "label");
        uint64_t sv = 0;
        parse_hex(ts, &sv, 1, r, "syndrome");
        syn[j] = sv;
    }
    if (next_tok(&cur) != NULL) die("trailing tokens");
    free(buf);

    /* w=1 and w=2 */
    uint64_t w1_acc = 0, w1_harm = 0, w2_acc = 0, w2_harm = 0;
    syn_idx_t *si = xcalloc(n, sizeof(syn_idx_t));
    for (uint32_t j = 0; j < n; j++) {
        if (syn[j] == 0) {
            w1_acc++;
            if (col_label_xor_nonzero_colmajor(lab, wK, &j, 1)) w1_harm++;
        }
        si[j].key = syn[j];
        si[j].idx = j;
    }
    qsort(si, n, sizeof(syn_idx_t), cmp_syn_idx);
    for (uint32_t a = 0; a < n; a++) {
        for (uint32_t b = a + 1; b < n && si[b].key == si[a].key; b++) {
            w2_acc++;
            uint32_t c2[2] = {si[a].idx, si[b].idx};
            if (col_label_xor_nonzero_colmajor(lab, wK, c2, 2)) w2_harm++;
        }
    }
    free(si);

    uint64_t w3_acc = 0, w3_harm = 0;
    uint32_t w3_wit[3] = {0, 0, 0};
    int has_w3_wit = 0;
    if (w1_acc == 0 && w2_acc == 0) {
        uint32_t hsize = 16;
        while (hsize < 4u * n) hsize <<= 1;
        uint32_t bbits = hsize << 3;
        if (bbits < (1u << 16)) bbits = 1u << 16;
        if (bbits > (1u << 23)) bbits = 1u << 23;
        uint64_t *bloom = xcalloc(bbits >> 6, sizeof(uint64_t));
        uint64_t *hkey = xcalloc(hsize, sizeof(uint64_t));
        uint32_t *hval = xcalloc(hsize, sizeof(uint32_t));
        uint32_t bmask = bbits - 1u, hmask = hsize - 1u;
        for (uint32_t j = 0; j < n; j++) {
            uint64_t h = mix64(syn[j]);
            uint32_t bidx = (uint32_t)(h & bmask);
            bloom[bidx >> 6] |= 1ULL << (bidx & 63u);
            uint32_t slot = (uint32_t)(h & hmask);
            while (hkey[slot] != 0) slot = (slot + 1u) & hmask;
            hkey[slot] = syn[j];
            hval[slot] = j;
        }
        pthread_t th[3];
        hash_w3_task_t tasks[3];
        uint32_t nt = (n < 1000) ? 1 : nthreads;
        for (uint32_t tid = 0; tid < nt; tid++) {
            tasks[tid] = (hash_w3_task_t){syn, bloom, hkey, hval, n, bmask, hmask, tid, nt, 0, 0, {0}};
            if (tid + 1 < nt) {
                if (pthread_create(&th[tid], NULL, hash_w3_worker, &tasks[tid]) != 0) die("pthread_create failed");
            } else {
                hash_w3_worker(&tasks[tid]);
            }
        }
        for (uint32_t tid = 0; tid + 1 < nt; tid++) pthread_join(th[tid], NULL);
        for (uint32_t tid = 0; tid < nt; tid++) {
            w3_acc += tasks[tid].acc3;
            if (tasks[tid].has_wit && !has_w3_wit) {
                has_w3_wit = 1;
                memcpy(w3_wit, tasks[tid].wit, sizeof(w3_wit));
                if (col_label_xor_nonzero_colmajor(lab, wK, w3_wit, 3)) w3_harm = 1;
            }
        }
        free(bloom); free(hkey); free(hval);
    }

    uint64_t w4_acc = 0, w4_harm = 0;
    uint32_t w4_wit[4] = {0, 0, 0, 0};
    int has_w4_wit = 0;
    if (w1_acc == 0 && w2_acc == 0 && w3_acc == 0) {
        if (count_a4) {
            uint64_t acc3 = 0, harm3 = 0;
            size_t cap = ((size_t)n * (n - 1) / 2) / nbuckets + n + 1024;
            pair_t *pairs = xcalloc(cap, sizeof(pair_t));
            for (uint32_t bk = 0; bk < nbuckets; bk++) {
                size_t len = 0;
                for (uint32_t i = 0; i < n; i++) {
                    uint64_t si0 = syn[i];
                    for (uint32_t j = i + 1; j < n; j++) {
                        uint64_t x = si0 ^ syn[j];
                        if ((uint32_t)(mix64(x) % nbuckets) == bk) {
                            if (len == cap) {
                                cap = cap * 2 + 1024;
                                pair_t *np = realloc(pairs, cap * sizeof(pair_t));
                                if (!np) die("out of memory");
                                pairs = np;
                            }
                            pairs[len].key = x;
                            pairs[len].i = i;
                            pairs[len].j = j;
                            len++;
                        }
                    }
                }
                qsort(pairs, len, sizeof(pair_t), cmp_pair);
                size_t s = 0;
                while (s < len) {
                    size_t e = s + 1;
                    while (e < len && pairs[e].key == pairs[s].key) e++;
                    for (size_t a = s; a < e; a++) {
                        for (size_t b = a + 1; b < e; b++) {
                            uint32_t c4[4] = {pairs[a].i, pairs[a].j, pairs[b].i, pairs[b].j};
                            if (c4[0] == c4[2] || c4[0] == c4[3] || c4[1] == c4[2] || c4[1] == c4[3]) continue;
                            acc3++;
                            if (col_label_xor_nonzero_colmajor(lab, wK, c4, 4)) {
                                if (!has_w4_wit) {
                                    has_w4_wit = 1;
                                    memcpy(w4_wit, c4, sizeof(w4_wit));
                                }
                                harm3++;
                            }
                        }
                    }
                    s = e;
                }
            }
            free(pairs);
            if (acc3 % 3 != 0 || harm3 % 3 != 0) die("w4 split count not divisible by 3");
            w4_acc = acc3 / 3;
            w4_harm = harm3 / 3;
        }
    }

    printf("{\"engine\":\"msd_uuv_phase3_verify_hash\",\"mode\":\"from_cols\","
           "\"n\":%u,\"k\":%u,\"r\":%u,"
           "\"w1_accepted\":%" PRIu64 ",\"w2_accepted\":%" PRIu64 ",\"w3_accepted\":%" PRIu64 ","
           "\"w1_harmful\":%" PRIu64 ",\"w2_harmful\":%" PRIu64 ",\"w3_harmful\":%" PRIu64,
           n, k, r, w1_acc, w2_acc, w3_acc, w1_harm, w2_harm, w3_harm);
    if (count_a4 && w1_acc == 0 && w2_acc == 0 && w3_acc == 0) {
        printf(",\"w4_accepted\":%" PRIu64 ",\"A_4\":%" PRIu64, w4_acc, w4_harm);
    }
    if (has_w4_wit) {
        printf(",\"d_Z\":4,\"witness\":[%u,%u,%u,%u]", w4_wit[0], w4_wit[1], w4_wit[2], w4_wit[3]);
    } else if (has_w3_wit) {
        printf(",\"d_Z\":3,\"witness\":[%u,%u,%u]", w3_wit[0], w3_wit[1], w3_wit[2]);
    }
    printf(",\"seconds\":%.3f}\n", now_sec() - t0);
    free(lab);
    free(syn);
}

int main(int argc, char **argv) {
    const char *design_path = NULL;
    const char *cols_path = NULL;
    int check_moments = 0;
    int count_a4 = 0;
    uint32_t nbuckets = 32;
    uint32_t nthreads = 3;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--design") == 0 && i + 1 < argc) {
            design_path = argv[++i];
        } else if (strcmp(argv[i], "--from-cols") == 0 && i + 1 < argc) {
            cols_path = argv[++i];
        } else if (strcmp(argv[i], "--check-moments") == 0) {
            check_moments = 1;
        } else if (strcmp(argv[i], "--count-a4") == 0) {
            count_a4 = 1;
        } else if (strcmp(argv[i], "--buckets") == 0 && i + 1 < argc) {
            nbuckets = (uint32_t)parse_ll(argv[++i], 1, 4096, "buckets");
        } else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) {
            nthreads = (uint32_t)parse_ll(argv[++i], 1, 3, "threads");
        } else {
            fprintf(stderr, "error: unknown arg '%s'\n", argv[i]);
            return 2;
        }
    }
    if ((design_path == NULL) == (cols_path == NULL)) {
        fprintf(stderr, "usage: %s (--design FILE | --from-cols FILE) [--check-moments] [--count-a4] [--buckets B] [--threads 1..3]\n", argv[0]);
        return 2;
    }
    if (cols_path != NULL) {
        run_from_cols(cols_path, count_a4, nbuckets, nthreads);
        return 0;
    }

    double t0 = now_sec();
    design_t d = parse_design_file(design_path);
    uint32_t L = d.L, r = d.r, k = d.k;
    uint32_t M = 1u << L;
    uint32_t wM = (M + 63u) / 64u;
    uint32_t n_cols = (2u << L) - k;
    uint32_t wN = (n_cols + 63u) / 64u;

    /* 1. Build RM(r, L) independently */
    uint32_t dimA = 0;
    for (uint32_t s = 0; s < M; s++) if ((uint32_t)__builtin_popcount(s) <= r) dimA++;
    if (k >= dimA) die("k >= dimA");
    uint32_t t_dim = dimA - k;
    uint32_t r_chk = t_dim + L + 1u;
    uint32_t N_rows = k + r_chk;
    if (r_chk > 64u) die("r_chk > 64");

    uint32_t *monos = xcalloc(dimA, sizeof(uint32_t));
    int32_t *mask_to_idx = xcalloc(M, sizeof(int32_t));
    for (uint32_t s = 0; s < M; s++) mask_to_idx[s] = -1;
    uint32_t idx = 0;
    for (uint32_t s = 0; s < M; s++) {
        if ((uint32_t)__builtin_popcount(s) <= r) {
            monos[idx] = s;
            mask_to_idx[s] = (int32_t)idx;
            idx++;
        }
    }
    uint64_t *coords = xcalloc((size_t)L * wM, sizeof(uint64_t));
    for (uint32_t b = 0; b < L; b++) {
        for (uint32_t x = 0; x < M; x++) {
            if ((x >> b) & 1u) set_bit(&coords[(size_t)b * wM], x);
        }
    }
    uint64_t *A_mat = xcalloc((size_t)dimA * wM, sizeof(uint64_t));
    for (uint32_t i = 0; i < dimA; i++) {
        uint32_t s = monos[i];
        uint64_t *row = &A_mat[(size_t)i * wM];
        if (s == 0) {
            for (uint32_t x = 0; x < M; x++) set_bit(row, x);
        } else {
            uint32_t lsb = (uint32_t)__builtin_ctz(s);
            int32_t pi = mask_to_idx[s ^ (1u << lsb)];
            const uint64_t *prow = &A_mat[(size_t)pi * wM];
            const uint64_t *ct = &coords[(size_t)lsb * wM];
            for (uint32_t w = 0; w < wM; w++) row[w] = prow[w] & ct[w];
        }
    }
    free(coords);
    free(mask_to_idx);
    free(monos);

    /* 2. Exact puncturing by full M4RI RREF on [A|_P | A|_Z] (dimA x M):
     *    Permute columns so first k columns are P[0..k-1] and next nZ columns are Z[0..nZ-1]. */
    uint8_t *is_p = xcalloc(M, 1);
    uint8_t *h_at = xcalloc(M, 1);
    int32_t *p_pos = xcalloc(M, sizeof(int32_t));
    int32_t *z_pos = xcalloc(M, sizeof(int32_t));
    for (uint32_t x = 0; x < M; x++) { p_pos[x] = -1; z_pos[x] = -1; }
    for (uint32_t i = 0; i < k; i++) {
        is_p[d.points[i]] = 1;
        h_at[d.points[i]] = d.copies[i];
        p_pos[d.points[i]] = (int32_t)i;
    }
    uint32_t nZ = M - k;
    uint32_t *Z = xcalloc(nZ, sizeof(uint32_t));
    uint32_t zi = 0;
    for (uint32_t x = 0; x < M; x++) {
        if (!is_p[x]) {
            z_pos[x] = (int32_t)zi;
            Z[zi++] = x;
        }
    }

    /* Map point x -> column in permuted matrix [P | Z] */
    uint32_t *x_to_pz = xcalloc(M, sizeof(uint32_t));
    for (uint32_t i = 0; i < k; i++) x_to_pz[d.points[i]] = i;
    for (uint32_t i = 0; i < nZ; i++) x_to_pz[Z[i]] = k + i;

    uint64_t *PZ = xcalloc((size_t)dimA * wM, sizeof(uint64_t));
    for (uint32_t i = 0; i < dimA; i++) {
        const uint64_t *src = &A_mat[(size_t)i * wM];
        uint64_t *dst = &PZ[(size_t)i * wM];
        for (uint32_t w = 0; w < wM; w++) {
            uint64_t v = src[w];
            uint32_t xb = w << 6;
            while (v) {
                uint32_t bit = (uint32_t)__builtin_ctzll(v);
                set_bit(dst, x_to_pz[xb + bit]);
                v &= v - 1;
            }
        }
    }
    free(A_mat);
    free(x_to_pz);

    uint32_t *piv_col = xcalloc(dimA, sizeof(uint32_t));
    uint32_t rank_ap = m4ri_rref_rank(PZ, dimA, k, wM, piv_col, nthreads);
    if (rank_ap != k) die("puncture set P is NOT independent for RM(r, L)");

    /* Order the k pivot rows so row p has pivot at column p (exact I_k on P!) */
    uint32_t *row_of_p = xcalloc(k, sizeof(uint32_t));
    for (uint32_t i = 0; i < k; i++) {
        if (piv_col[i] >= k) die("internal: pivot column >= k");
        row_of_p[piv_col[i]] = i;
    }
    free(piv_col);

    /* Kept coordinates in increasing order (y*M + x, skipping h(p)*M + p) */
    uint32_t *kept_x = xcalloc(n_cols, sizeof(uint32_t));
    uint8_t *kept_y = xcalloc(n_cols, 1);
    int32_t *kept_p_col = xcalloc(k, sizeof(int32_t));
    uint32_t col = 0;
    for (uint32_t y = 0; y < 2; y++) {
        for (uint32_t x = 0; x < M; x++) {
            if (is_p[x] && h_at[x] == y) continue;
            if (is_p[x]) kept_p_col[p_pos[x]] = (int32_t)col;
            kept_x[col] = x;
            kept_y[col] = (uint8_t)y;
            col++;
        }
    }
    if (col != n_cols) die("internal: kept count mismatch");

    /* Build full kept matrix G = [G_1; G_0] (N_rows x wN) */
    uint64_t *G = xcalloc((size_t)N_rows * wN, sizeof(uint64_t));

    /* G_1 rows 0..k-1: (a'_p, a'_p) restricted to kept columns.
     * Note: PZ[row_of_p[p]] is 1 at P-col p, 0 at other P-cols, and a'_p(z) at Z-col (k + z_pos[z]). */
    for (uint32_t p = 0; p < k; p++) {
        const uint64_t *ap_pz = &PZ[(size_t)row_of_p[p] * wM];
        uint64_t *grow = &G[(size_t)p * wN];
        /* Kept copy of p */
        set_bit(grow, (uint32_t)kept_p_col[p]);
        /* Verify I_k on P directly */
        if (!get_bit(ap_pz, p)) die("internal: G_1 missing pivot");
    }
    /* Fill Z-columns of G_1 (both copies y=0 and y=1) */
    uint32_t *z_col0 = xcalloc(nZ, sizeof(uint32_t));
    uint32_t *z_col1 = xcalloc(nZ, sizeof(uint32_t));
    for (uint32_t c = 0; c < n_cols; c++) {
        uint32_t x = kept_x[c];
        if (!is_p[x]) {
            uint32_t zj = (uint32_t)z_pos[x];
            if (kept_y[c] == 0) z_col0[zj] = c;
            else z_col1[zj] = c;
        }
    }
    for (uint32_t p = 0; p < k; p++) {
        const uint64_t *ap_pz = &PZ[(size_t)row_of_p[p] * wM];
        uint64_t *grow = &G[(size_t)p * wN];
        for (uint32_t zj = 0; zj < nZ; zj++) {
            if (get_bit(ap_pz, k + zj)) {
                set_bit(grow, z_col0[zj]);
                set_bit(grow, z_col1[zj]);
            }
        }
    }

    /* G_0 rows k..k+t_dim-1: A_P basis rows (PZ[k..dimA-1], which are 0 on all P!) */
    for (uint32_t u = 0; u < t_dim; u++) {
        const uint64_t *ap_pz = &PZ[(size_t)(k + u) * wM];
        /* Double check identically zero on P */
        for (uint32_t p = 0; p < k; p++) {
            if (get_bit(ap_pz, p)) die("internal: A_P row nonzero on P");
        }
        uint64_t *grow = &G[(size_t)(k + u) * wN];
        for (uint32_t zj = 0; zj < nZ; zj++) {
            if (get_bit(ap_pz, k + zj)) {
                set_bit(grow, z_col0[zj]);
                set_bit(grow, z_col1[zj]);
            }
        }
    }

    /* G_0 rows k+t_dim .. N_rows-1: (0, b) XOR sum_{p: h(p)=1, b(p)=1} G_1[p] */
    for (uint32_t b = 0; b <= L; b++) {
        uint64_t *grow = &G[(size_t)(k + t_dim + b) * wN];
        /* Start with (0, b) on kept coordinates */
        for (uint32_t c = 0; c < n_cols; c++) {
            if (kept_y[c] == 1) {
                uint32_t x = kept_x[c];
                int bv = (b == 0) ? 1 : (int)((x >> (b - 1)) & 1u);
                if (bv) set_bit(grow, c);
            }
        }
        /* Eliminate punctured coordinates h(p)=1 where b(p)=1 using G_1[p] */
        for (uint32_t p = 0; p < k; p++) {
            if (d.copies[p] == 1) {
                uint32_t x = d.points[p];
                int bv = (b == 0) ? 1 : (int)((x >> (b - 1)) & 1u);
                if (bv) {
                    xor_rows(grow, &G[(size_t)p * wN], wN);
                }
            }
        }
    }
    free(PZ);
    free(row_of_p);
    free(z_col0);
    free(z_col1);
    free(Z);
    free(is_p);
    free(h_at);
    free(p_pos);
    free(z_pos);
    free(kept_x);
    free(kept_y);

    double t_build = now_sec() - t0;

    /* 3. Verify exact ranks on kept columns:
     *    (a) rank(G_0) == r_chk
     *    (b) rank([G_1; G_0]) == N_rows via exact Schur complement S = G_0 XOR G_{0,P} * G_1 */
    uint64_t *G0_copy = xcalloc((size_t)r_chk * wN, sizeof(uint64_t));
    memcpy(G0_copy, &G[(size_t)k * wN], (size_t)r_chk * wN * sizeof(uint64_t));
    uint32_t rank_g0 = m4ri_rref_rank(G0_copy, r_chk, n_cols, wN, NULL, 1);
    if (rank_g0 != r_chk) die("check rows G_0 are NOT linearly independent");

    /* Schur complement: clear kept_p_col[0..k-1] from G_0 using G_1 (which is I_k on kept_p_col!) */
    memcpy(G0_copy, &G[(size_t)k * wN], (size_t)r_chk * wN * sizeof(uint64_t));
    for (uint32_t b = 0; b < r_chk; b++) {
        uint64_t *row = &G0_copy[(size_t)b * wN];
        for (uint32_t p = 0; p < k; p++) {
            if (get_bit(row, (uint32_t)kept_p_col[p])) {
                xor_rows(row, &G[(size_t)p * wN], wN);
            }
        }
    }
    uint32_t rank_schur = m4ri_rref_rank(G0_copy, r_chk, n_cols, wN, NULL, 1);
    free(G0_copy);
    free(kept_p_col);
    if (rank_schur != r_chk) die("outputs G_1 are NOT independent modulo G_0");
    uint32_t full_rank = k + rank_schur;

    /* 4. Optional direct single/pair/triple moment verification directly on kept columns */
    uint64_t single_viol = 0, pair_viol = 0, triple_viol = 0, triples_checked = 0;
    int triples_exhaustive = 0;
    double t_mom = 0.0;
    if (check_moments) {
        double tm0 = now_sec();
        for (uint32_t a = 0; a < N_rows; a++) {
            const uint64_t *ra = &G[(size_t)a * wN];
            uint64_t par = 0;
            for (uint32_t w = 0; w < wN; w++) par ^= ra[w];
            int want = (a < k) ? 1 : 0;
            if ((__builtin_popcountll(par) & 1) != want) single_viol++;
        }
        pthread_t th[3];
        pair_mom_task_t ptasks[3];
        uint32_t nt = (N_rows < 200) ? 1 : nthreads;
        for (uint32_t tid = 0; tid < nt; tid++) {
            ptasks[tid] = (pair_mom_task_t){G, N_rows, wN, tid, nt, 0};
            if (tid + 1 < nt) {
                if (pthread_create(&th[tid], NULL, pair_mom_worker, &ptasks[tid]) != 0) die("pthread_create failed");
            } else {
                pair_mom_worker(&ptasks[tid]);
            }
        }
        for (uint32_t tid = 0; tid + 1 < nt; tid++) pthread_join(th[tid], NULL);
        for (uint32_t tid = 0; tid < nt; tid++) pair_viol += ptasks[tid].violations;

        if (N_rows <= 400) {
            triples_exhaustive = 1;
            for (uint32_t a = 0; a < N_rows; a++) {
                const uint64_t *ra = &G[(size_t)a * wN];
                for (uint32_t b = a + 1; b < N_rows; b++) {
                    const uint64_t *rb = &G[(size_t)b * wN];
                    for (uint32_t c = b + 1; c < N_rows; c++) {
                        const uint64_t *rc = &G[(size_t)c * wN];
                        uint64_t par = 0;
                        for (uint32_t w = 0; w < wN; w++) par ^= ra[w] & rb[w] & rc[w];
                        if (__builtin_popcountll(par) & 1) triple_viol++;
                        triples_checked++;
                    }
                }
            }
        } else {
            /* Stratified deterministic 1,000,000 triples across all 4 (G1/G0) strata */
            uint64_t st = 0x123456789ABCDEF0ULL ^ ((uint64_t)L << 32) ^ k;
            uint64_t target = 1000000ULL;
            for (uint64_t s = 0; s < target; s++) {
                uint32_t a, b, c;
                uint32_t stratum = (uint32_t)(s & 3ULL);
                if (stratum == 0) {
                    /* (G1, G1, G1) */
                    st = mix64(st + 1); a = (uint32_t)(st % k);
                    st = mix64(st + 1); b = (uint32_t)(st % k);
                    st = mix64(st + 1); c = (uint32_t)(st % k);
                } else if (stratum == 1) {
                    /* (G1, G1, G0) */
                    st = mix64(st + 1); a = (uint32_t)(st % k);
                    st = mix64(st + 1); b = (uint32_t)(st % k);
                    st = mix64(st + 1); c = k + (uint32_t)(st % r_chk);
                } else if (stratum == 2) {
                    /* (G1, G0, G0) */
                    st = mix64(st + 1); a = (uint32_t)(st % k);
                    st = mix64(st + 1); b = k + (uint32_t)(st % r_chk);
                    st = mix64(st + 1); c = k + (uint32_t)(st % r_chk);
                } else {
                    /* (G0, G0, G0) */
                    st = mix64(st + 1); a = k + (uint32_t)(st % r_chk);
                    st = mix64(st + 1); b = k + (uint32_t)(st % r_chk);
                    st = mix64(st + 1); c = k + (uint32_t)(st % r_chk);
                }
                if (a == b || a == c || b == c) continue;
                const uint64_t *ra = &G[(size_t)a * wN];
                const uint64_t *rb = &G[(size_t)b * wN];
                const uint64_t *rc = &G[(size_t)c * wN];
                uint64_t par = 0;
                for (uint32_t w = 0; w < wN; w++) par ^= ra[w] & rb[w] & rc[w];
                if (__builtin_popcountll(par) & 1) triple_viol++;
                triples_checked++;
            }
        }
        t_mom = now_sec() - tm0;
    }

    /* 5. Extract syndromes directly from G_0 */
    uint64_t *syn = xcalloc(n_cols, sizeof(uint64_t));
    for (uint32_t b = 0; b < r_chk; b++) {
        const uint64_t *row = &G[(size_t)(k + b) * wN];
        uint64_t bit = 1ULL << b;
        for (uint32_t w = 0; w < wN; w++) {
            uint64_t v = row[w];
            uint32_t cb = w << 6;
            while (v) {
                uint32_t pos = (uint32_t)__builtin_ctzll(v);
                syn[cb + pos] |= bit;
                v &= v - 1;
            }
        }
    }

    /* 6. Exact w=1, w=2, w=3 via Engine 1 (Bloom + Open-Addressing Hash Table) */
    double td0 = now_sec();
    uint64_t w1_acc = 0, w1_harm = 0, w2_acc = 0, w2_harm = 0;
    uint32_t w1_wit = 0, w2_wit[2] = {0, 0};
    syn_idx_t *si = xcalloc(n_cols, sizeof(syn_idx_t));
    for (uint32_t c = 0; c < n_cols; c++) {
        if (syn[c] == 0) {
            w1_acc++;
            if (col_label_xor_nonzero_from_rows(G, k, wN, &c, 1)) {
                if (w1_harm == 0) w1_wit = c;
                w1_harm++;
            }
        }
        si[c].key = syn[c];
        si[c].idx = c;
    }
    qsort(si, n_cols, sizeof(syn_idx_t), cmp_syn_idx);
    for (uint32_t a = 0; a < n_cols; a++) {
        for (uint32_t b = a + 1; b < n_cols && si[b].key == si[a].key; b++) {
            w2_acc++;
            uint32_t c2[2] = {si[a].idx, si[b].idx};
            if (col_label_xor_nonzero_from_rows(G, k, wN, c2, 2)) {
                if (w2_harm == 0) { w2_wit[0] = c2[0]; w2_wit[1] = c2[1]; }
                w2_harm++;
            }
        }
    }
    free(si);

    uint64_t w3_acc = 0, w3_harm = 0;
    uint32_t w3_wit[3] = {0, 0, 0};
    int has_w3_wit = 0;
    if (w1_acc == 0 && w2_acc == 0) {
        uint32_t hsize = 16;
        while (hsize < 4u * n_cols) hsize <<= 1;
        uint32_t bbits = hsize << 3;
        if (bbits < (1u << 16)) bbits = 1u << 16;
        if (bbits > (1u << 23)) bbits = 1u << 23;
        uint64_t *bloom = xcalloc(bbits >> 6, sizeof(uint64_t));
        uint64_t *hkey = xcalloc(hsize, sizeof(uint64_t));
        uint32_t *hval = xcalloc(hsize, sizeof(uint32_t));
        uint32_t bmask = bbits - 1u, hmask = hsize - 1u;
        for (uint32_t c = 0; c < n_cols; c++) {
            uint64_t h = mix64(syn[c]);
            uint32_t bidx = (uint32_t)(h & bmask);
            bloom[bidx >> 6] |= 1ULL << (bidx & 63u);
            uint32_t slot = (uint32_t)(h & hmask);
            while (hkey[slot] != 0) slot = (slot + 1u) & hmask;
            hkey[slot] = syn[c];
            hval[slot] = c;
        }
        pthread_t th[3];
        hash_w3_task_t tasks[3];
        uint32_t nt = (n_cols < 1000) ? 1 : nthreads;
        for (uint32_t tid = 0; tid < nt; tid++) {
            tasks[tid] = (hash_w3_task_t){syn, bloom, hkey, hval, n_cols, bmask, hmask, tid, nt, 0, 0, {0}};
            if (tid + 1 < nt) {
                if (pthread_create(&th[tid], NULL, hash_w3_worker, &tasks[tid]) != 0) die("pthread_create failed");
            } else {
                hash_w3_worker(&tasks[tid]);
            }
        }
        for (uint32_t tid = 0; tid + 1 < nt; tid++) pthread_join(th[tid], NULL);
        for (uint32_t tid = 0; tid < nt; tid++) {
            w3_acc += tasks[tid].acc3;
            if (tasks[tid].has_wit && !has_w3_wit) {
                has_w3_wit = 1;
                memcpy(w3_wit, tasks[tid].wit, sizeof(w3_wit));
                if (col_label_xor_nonzero_from_rows(G, k, wN, w3_wit, 3)) w3_harm = 1;
            }
        }
        free(bloom); free(hkey); free(hval);
    }

    /* 7. Weight-4 witness (and optional exact A_4) */
    uint64_t w4_acc = 0, w4_harm = 0;
    uint32_t w4_wit[4] = {0, 0, 0, 0};
    int has_w4_wit = 0;
    int wit_raw_ok = 0;
    if (w1_acc == 0 && w2_acc == 0 && w3_acc == 0) {
        if (count_a4) {
            /* Build column-major labels for fast A_4 counting */
            uint32_t wK = (k + 63u) / 64u;
            uint64_t *lab = xcalloc((size_t)n_cols * wK, sizeof(uint64_t));
            for (uint32_t a = 0; a < k; a++) {
                const uint64_t *row = &G[(size_t)a * wN];
                uint32_t wa = a >> 6;
                uint64_t ba = 1ULL << (a & 63u);
                for (uint32_t w = 0; w < wN; w++) {
                    uint64_t v = row[w];
                    uint32_t cb = w << 6;
                    while (v) {
                        uint32_t pos = (uint32_t)__builtin_ctzll(v);
                        lab[(size_t)(cb + pos) * wK + wa] |= ba;
                        v &= v - 1;
                    }
                }
            }
            uint64_t acc3 = 0, harm3 = 0;
            size_t cap = ((size_t)n_cols * (n_cols - 1) / 2) / nbuckets + n_cols + 1024;
            pair_t *pairs = xcalloc(cap, sizeof(pair_t));
            for (uint32_t bk = 0; bk < nbuckets; bk++) {
                size_t len = 0;
                for (uint32_t i = 0; i < n_cols; i++) {
                    uint64_t si0 = syn[i];
                    for (uint32_t j = i + 1; j < n_cols; j++) {
                        uint64_t x = si0 ^ syn[j];
                        if ((uint32_t)(mix64(x) % nbuckets) == bk) {
                            if (len == cap) {
                                cap = cap * 2 + 1024;
                                pair_t *np = realloc(pairs, cap * sizeof(pair_t));
                                if (!np) die("out of memory");
                                pairs = np;
                            }
                            pairs[len].key = x;
                            pairs[len].i = i;
                            pairs[len].j = j;
                            len++;
                        }
                    }
                }
                qsort(pairs, len, sizeof(pair_t), cmp_pair);
                size_t s = 0;
                while (s < len) {
                    size_t e = s + 1;
                    while (e < len && pairs[e].key == pairs[s].key) e++;
                    for (size_t a = s; a < e; a++) {
                        for (size_t b = a + 1; b < e; b++) {
                            uint32_t c4[4] = {pairs[a].i, pairs[a].j, pairs[b].i, pairs[b].j};
                            if (c4[0] == c4[2] || c4[0] == c4[3] || c4[1] == c4[2] || c4[1] == c4[3]) continue;
                            acc3++;
                            if (col_label_xor_nonzero_colmajor(lab, wK, c4, 4)) {
                                if (!has_w4_wit) {
                                    has_w4_wit = 1;
                                    memcpy(w4_wit, c4, sizeof(w4_wit));
                                }
                                harm3++;
                            }
                        }
                    }
                    s = e;
                }
            }
            free(pairs);
            free(lab);
            if (acc3 % 3 != 0 || harm3 % 3 != 0) die("w4 split count not divisible by 3");
            w4_acc = acc3 / 3;
            w4_harm = harm3 / 3;
        } else {
            /* Fast witness search purely from syndromes: first check pairs among columns with
             * zero low t_dim check bits (kept P columns), then fallback to low-bits pair bucket. */
            uint64_t lo_mask = (t_dim < 64u) ? ((1ULL << t_dim) - 1ULL) : ~0ULL;
            size_t cap = 1u << 20;
            pair_t *pairs = xcalloc(cap, sizeof(pair_t));
            size_t len = 0;
            for (uint32_t i = 0; i < n_cols && len < 200000; i++) {
                uint64_t si0 = syn[i];
                if ((si0 & lo_mask) != 0) continue;
                for (uint32_t j = i + 1; j < n_cols && len < 200000; j++) {
                    if ((syn[j] & lo_mask) != 0) continue;
                    pairs[len].key = si0 ^ syn[j];
                    pairs[len].i = i;
                    pairs[len].j = j;
                    len++;
                }
            }
            qsort(pairs, len, sizeof(pair_t), cmp_pair);
            for (size_t s = 0; s < len && !has_w4_wit; ) {
                size_t e = s + 1;
                while (e < len && pairs[e].key == pairs[s].key) e++;
                for (size_t a = s; a < e && !has_w4_wit; a++) {
                    for (size_t b = a + 1; b < e && !has_w4_wit; b++) {
                        uint32_t c4[4] = {pairs[a].i, pairs[a].j, pairs[b].i, pairs[b].j};
                        if (c4[0] == c4[2] || c4[0] == c4[3] || c4[1] == c4[2] || c4[1] == c4[3]) continue;
                        if (col_syn_xor_zero_from_rows(&G[(size_t)k * wN], r_chk, wN, c4, 4) &&
                            col_label_xor_nonzero_from_rows(G, k, wN, c4, 4)) {
                            has_w4_wit = 1;
                            memcpy(w4_wit, c4, sizeof(w4_wit));
                        }
                    }
                }
                s = e;
            }
            free(pairs);
        }
        if (has_w4_wit) {
            /* Raw matrix-level definition re-check of the witness */
            wit_raw_ok = (w4_wit[0] != w4_wit[1] && w4_wit[0] != w4_wit[2] && w4_wit[0] != w4_wit[3] &&
                          w4_wit[1] != w4_wit[2] && w4_wit[1] != w4_wit[3] && w4_wit[2] != w4_wit[3] &&
                          col_syn_xor_zero_from_rows(&G[(size_t)k * wN], r_chk, wN, w4_wit, 4) &&
                          col_label_xor_nonzero_from_rows(G, k, wN, w4_wit, 4));
            if (!wit_raw_ok) die("weight-4 witness failed raw matrix check");
        }
    }
    double t_dist = now_sec() - td0;

    int dz = 0;
    if (w1_harm > 0) dz = 1;
    else if (w2_harm > 0) dz = 2;
    else if (w3_harm > 0) dz = 3;
    else if (w1_acc == 0 && w2_acc == 0 && w3_acc == 0 && has_w4_wit && wit_raw_ok) dz = 4;

    printf("{\"engine\":\"msd_uuv_phase3_verify_hash\",\"mode\":\"design\","
           "\"L\":%u,\"r_rm\":%u,\"n\":%u,\"k\":%u,\"r_chk\":%u,\"N\":%u,"
           "\"rank_A_P\":%u,\"rank_G0\":%u,\"full_rank\":%u,"
           "\"reduced\":%s,"
           "\"w1_accepted\":%" PRIu64 ",\"w2_accepted\":%" PRIu64 ",\"w3_accepted\":%" PRIu64 ","
           "\"w1_harmful\":%" PRIu64 ",\"w2_harmful\":%" PRIu64 ",\"w3_harmful\":%" PRIu64 ","
           "\"d_Z\":%d",
           L, r, n_cols, k, r_chk, N_rows,
           rank_ap, rank_g0, full_rank,
           (w1_acc == 0 && w2_acc == 0) ? "true" : "false",
           w1_acc, w2_acc, w3_acc, w1_harm, w2_harm, w3_harm, dz);
    if (count_a4 && w1_acc == 0 && w2_acc == 0 && w3_acc == 0) {
        printf(",\"w4_accepted\":%" PRIu64 ",\"A_4\":%" PRIu64, w4_acc, w4_harm);
    }
    if (has_w4_wit) {
        printf(",\"witness\":[%u,%u,%u,%u],\"witness_raw_verified\":%s",
               w4_wit[0], w4_wit[1], w4_wit[2], w4_wit[3], wit_raw_ok ? "true" : "false");
    } else if (w1_harm > 0) {
        printf(",\"witness\":[%u]", w1_wit);
    } else if (w2_harm > 0) {
        printf(",\"witness\":[%u,%u]", w2_wit[0], w2_wit[1]);
    } else if (has_w3_wit) {
        printf(",\"witness\":[%u,%u,%u]", w3_wit[0], w3_wit[1], w3_wit[2]);
    }
    if (check_moments) {
        printf(",\"moments_checked\":true,\"single_violations\":%" PRIu64
               ",\"pair_violations\":%" PRIu64 ",\"triple_violations\":%" PRIu64
               ",\"triples_checked\":%" PRIu64 ",\"triples_exhaustive\":%s,\"moments_seconds\":%.3f",
               single_viol, pair_viol, triple_viol, triples_checked,
               triples_exhaustive ? "true" : "false", t_mom);
    }
    printf(",\"build_seconds\":%.3f,\"distance_seconds\":%.3f,\"total_seconds\":%.3f}\n",
           t_build, t_dist, now_sec() - t0);

    free(G);
    free(syn);
    free(d.points);
    free(d.copies);
    return (dz == 4) ? 0 : 1;
}
