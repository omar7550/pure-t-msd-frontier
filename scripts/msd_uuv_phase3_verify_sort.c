/*
 * msd_uuv_phase3_verify_sort.c -- Independent Exact Distance-4 Verifier
 * (Engine 2: 16-bit Radix-Bucketed Sorted-Array Search, ZERO Hash Tables, C11).
 *
 * Independently cross-checks Engine 1 (`msd_uuv_phase3_verify_hash.c`) using:
 *   1. A different GF(2) construction path: transposed k x (dimA + L + 1) system
 *      eliminated right-to-left (highest-set-bit pivoting) to build G_0 directly
 *      on all 2^(L+1) parent coordinates, explicitly checking G_0|_J == 0 before
 *      dropping J and verifying rank(G_0) == r_chk.
 *   2. A different distance algorithm: qsort by (syn & 0xFFFF, syn) into a
 *      65,536-bucket offset table and exact sorted-slice scan for every pair
 *      (i, j) — NO hash function and NO Bloom filter.
 *   3. Direct parent-level harmfulness check for any weight-4 witness e: verifies
 *      G_0 e == 0 on the check matrix AND finds an explicit raw parent generator
 *      w in W = {(m_S, m_S) : |S| <= r} U {(0, b) : b in RM(1, L)} with <w, e> = 1
 *      (which is mathematically equivalent to G_1 e != 0 whenever G_0 e == 0).
 *
 * Modes:
 *   --design FILE [--count-a4] [--buckets B] [--threads 1..3]
 *   --from-cols FILE [--count-a4] [--buckets B] [--threads 1..3]
 *
 * Build:
 *   cc -std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined \
 *      -fno-sanitize-recover=all -pthread -o verify_sort scripts/msd_uuv_phase3_verify_sort.c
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

/* ---------------------------------------------------------------- Design JSON parser */

typedef struct {
    uint32_t L, r, k;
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
    if (!p || !isdigit((unsigned char)*p)) die(what);
    char *end = NULL;
    errno = 0;
    long long v = strtoll(p, &end, 10);
    if (errno != 0 || end == p || v < (long long)lo || v > (long long)hi) die(what);
    return (uint32_t)v;
}

static design_t parse_design_file(const char *path) {
    size_t sz = 0;
    char *buf = read_whole_file(path, &sz);
    design_t d;
    memset(&d, 0, sizeof(d));
    d.L = parse_json_u32(find_json_key(buf, "L"), 6, 16, "L");
    d.r = parse_json_u32(find_json_key(buf, "r"), 1, 7, "r");
    if (2u * d.r + 1u >= d.L) die("need 2r + 1 < L");
    uint32_t M = 1u << d.L;

    const char *pp = find_json_key(buf, "points");
    if (!pp || *pp != '[') die("missing points");
    pp++;
    uint32_t cap = 1024, cnt = 0;
    uint32_t *pts = xcalloc(cap, sizeof(uint32_t));
    while (1) {
        while (*pp && isspace((unsigned char)*pp)) pp++;
        if (*pp == ']') { pp++; break; }
        if (cnt > 0) {
            if (*pp != ',') die("expected ',' in points");
            pp++;
            while (*pp && isspace((unsigned char)*pp)) pp++;
        }
        if (!isdigit((unsigned char)*pp)) die("bad point int");
        char *end = NULL;
        errno = 0;
        long long v = strtoll(pp, &end, 10);
        if (errno != 0 || end == pp || v < 0 || v >= (long long)M) die("point out of range");
        if (cnt > 0 && (uint32_t)v <= pts[cnt - 1]) die("points not strictly increasing");
        if (cnt == cap) {
            cap *= 2;
            uint32_t *np = realloc(pts, (size_t)cap * sizeof(uint32_t));
            if (!np) die("out of memory");
            pts = np;
        }
        pts[cnt++] = (uint32_t)v;
        pp = end;
    }
    if (cnt == 0) die("empty points");
    d.k = cnt;
    d.points = pts;
    d.copies = xcalloc(d.k, 1);

    const char *pcb = find_json_key(buf, "copies_bits");
    if (pcb != NULL) {
        if (*pcb != '"') die("expected string for copies_bits");
        pcb++;
        for (uint32_t i = 0; i < d.k; i++) {
            if (pcb[i] == '0') d.copies[i] = 0;
            else if (pcb[i] == '1') d.copies[i] = 1;
            else die("bad copies_bits");
        }
        if (pcb[d.k] != '"') die("copies_bits length mismatch");
    } else {
        const char *pc = find_json_key(buf, "copies");
        if (!pc || *pc != '[') die("missing copies");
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
            else die("bad copies entry");
            pc++;
        }
        while (*pc && isspace((unsigned char)*pc)) pc++;
        if (*pc != ']') die("copies length mismatch");
    }
    free(buf);
    return d;
}

/* ---------------------------------------------------------------- Right-to-Left M4RI RREF */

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
    uint32_t nw = t->nwords, b = t->b;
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

/* High-bit-first (right-to-left) RREF on columns 0..lim_cols-1 */
static uint32_t rref_rtl_rank(uint64_t *mat, uint32_t nrows, uint32_t lim_cols, uint32_t nwords,
                              uint32_t *piv_col, uint32_t nthreads) {
    uint32_t w_lim = (lim_cols + 63u) / 64u;
    uint64_t tail_mask = (lim_cols & 63u) ? ((1ULL << (lim_cols & 63u)) - 1ULL) : ~0ULL;
    uint64_t *tab = xcalloc((size_t)256 * nwords, sizeof(uint64_t));

    uint32_t rank = 0;
    uint32_t scan = 0;
    while (scan < nrows) {
        uint32_t r_start = rank;
        uint32_t b = 0;
        uint32_t bcols[8];
        while (b < 8 && scan < nrows) {
            if (scan != rank) {
                uint64_t *a = &mat[(size_t)scan * nwords];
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
            /* Pick HIGHEST set bit < lim_cols (independent pivoting direction from Engine 1) */
            uint32_t found = UINT32_MAX;
            for (uint32_t wi = w_lim; wi > 0; wi--) {
                uint32_t w = wi - 1;
                uint64_t v = row[w];
                if (w + 1 == w_lim) v &= tail_mask;
                if (v != 0) {
                    found = (w << 6) + (63u - (uint32_t)__builtin_clzll(v));
                    break;
                }
            }
            scan++;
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

/* ---------------------------------------------------------------- Engine 2: Radix-Bucketed Sorted Search */

typedef struct {
    uint64_t syn;
    uint32_t idx;
} entry_t;

static int cmp_entry_asc(const void *a, const void *b) {
    const entry_t *x = (const entry_t *)a;
    const entry_t *y = (const entry_t *)b;
    if (x->syn != y->syn) return x->syn < y->syn ? -1 : 1;
    return (x->idx > y->idx) - (x->idx < y->idx);
}

typedef struct {
    const uint64_t *syn;
    const entry_t *sorted;
    const uint32_t *off;
    uint32_t shift;
    uint32_t n;
    uint32_t tid;
    uint32_t nthreads;
    uint64_t acc3;
    int has_wit;
    uint32_t wit[3];
} sort_w3_task_t;

static void *sort_w3_worker(void *arg) {
    sort_w3_task_t *t = (sort_w3_task_t *)arg;
    const uint64_t *syn = t->syn;
    const entry_t *sorted = t->sorted;
    const uint32_t *off = t->off;
    uint32_t shift = t->shift;
    uint32_t n = t->n;
    uint64_t acc = 0;

    for (uint32_t i = t->tid; i < n; i += t->nthreads) {
        uint64_t si = syn[i];
        for (uint32_t j = i + 1; j < n; j++) {
            uint64_t key = si ^ syn[j];
            uint32_t bk = (uint32_t)((key >> shift) & 0xFFFFu);
            uint32_t lo = off[bk];
            uint32_t hi = off[bk + 1];
            if (hi - lo <= 8) {
                for (uint32_t p = lo; p < hi; p++) {
                    uint64_t s = sorted[p].syn;
                    if (s < key) continue;
                    if (s == key) {
                        uint32_t l = sorted[p].idx;
                        if (l > j) {
                            acc++;
                            if (!t->has_wit) {
                                t->has_wit = 1;
                                t->wit[0] = i;
                                t->wit[1] = j;
                                t->wit[2] = l;
                            }
                        }
                    }
                    break;
                }
            } else {
                uint32_t a = lo, b = hi;
                while (a < b) {
                    uint32_t mid = a + ((b - a) >> 1);
                    if (sorted[mid].syn < key) a = mid + 1;
                    else b = mid;
                }
                if (a < hi && sorted[a].syn == key) {
                    uint32_t l = sorted[a].idx;
                    if (l > j) {
                        acc++;
                        if (!t->has_wit) {
                            t->has_wit = 1;
                            t->wit[0] = i;
                            t->wit[1] = j;
                            t->wit[2] = l;
                        }
                    }
                }
            }
        }
    }
    t->acc3 = acc;
    return NULL;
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

/* Check directly against raw parent W = {(m_S, m_S) : |S| <= r} U {(0, b) : b in RM(1, L)}
 * whether there exists w in W with <w, e> = 1. Returns parent generator tag >= 0 if harmful, else -1. */
static int parent_harmful_witness(uint32_t L, uint32_t r, const uint32_t *kept_x, const uint8_t *kept_y,
                                  const uint32_t *cols, uint32_t m, uint32_t *out_mask, int *out_is_b) {
    /* First check (0, b) for b = 1, x_0..x_{L-1} */
    for (uint32_t b = 0; b <= L; b++) {
        int par = 0;
        for (uint32_t t = 0; t < m; t++) {
            uint32_t c = cols[t];
            if (kept_y[c] == 1) {
                uint32_t x = kept_x[c];
                int bv = (b == 0) ? 1 : (int)((x >> (b - 1)) & 1u);
                par ^= bv;
            }
        }
        if (par) {
            *out_is_b = 1;
            *out_mask = b;
            return 1;
        }
    }
    /* Check (m_S, m_S) for |S| <= r */
    uint32_t M = 1u << L;
    for (uint32_t s = 0; s < M; s++) {
        if ((uint32_t)__builtin_popcount(s) > r) continue;
        int par = 0;
        for (uint32_t t = 0; t < m; t++) {
            uint32_t x = kept_x[cols[t]];
            if ((x & s) == s) par ^= 1;
        }
        if (par) {
            *out_is_b = 0;
            *out_mask = s;
            return 1;
        }
    }
    return 0;
}

static int g0_accepts(const uint64_t *G0, uint32_t r_chk, uint32_t wN, const uint32_t *cols, uint32_t m) {
    for (uint32_t b = 0; b < r_chk; b++) {
        const uint64_t *row = &G0[(size_t)b * wN];
        int p = 0;
        for (uint32_t t = 0; t < m; t++) p ^= get_bit(row, cols[t]);
        if (p) return 0;
    }
    return 1;
}

/* ---------------------------------------------------------------- --from-cols regression mode */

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

static int col_label_xor_nonzero(const uint64_t *lab, uint32_t wK, const uint32_t *cols, uint32_t m) {
    for (uint32_t w = 0; w < wK; w++) {
        uint64_t acc = 0;
        for (uint32_t t = 0; t < m; t++) acc ^= lab[(size_t)cols[t] * wK + w];
        if (acc != 0) return 1;
    }
    return 0;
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

    entry_t *sorted = xcalloc(n, sizeof(entry_t));
    uint64_t w1_acc = 0, w1_harm = 0, w2_acc = 0, w2_harm = 0;
    for (uint32_t j = 0; j < n; j++) {
        if (syn[j] == 0) {
            w1_acc++;
            if (col_label_xor_nonzero(lab, wK, &j, 1)) w1_harm++;
        }
        sorted[j].syn = syn[j];
        sorted[j].idx = j;
    }
    qsort(sorted, n, sizeof(entry_t), cmp_entry_asc);
    for (uint32_t a = 0; a < n; a++) {
        for (uint32_t b = a + 1; b < n && sorted[b].syn == sorted[a].syn; b++) {
            w2_acc++;
            uint32_t c2[2] = {sorted[a].idx, sorted[b].idx};
            if (col_label_xor_nonzero(lab, wK, c2, 2)) w2_harm++;
        }
    }
    uint32_t shift = (r > 16u) ? (r - 16u) : 0u;
    uint32_t *off = xcalloc(65537, sizeof(uint32_t));
    for (uint32_t j = 0; j < n; j++) off[((sorted[j].syn >> shift) & 0xFFFFu) + 1u]++;
    for (uint32_t b = 1; b <= 65536; b++) off[b] += off[b - 1];

    uint64_t w3_acc = 0, w3_harm = 0;
    uint32_t w3_wit[3] = {0, 0, 0};
    int has_w3_wit = 0;
    if (w1_acc == 0 && w2_acc == 0) {
        pthread_t th[3];
        sort_w3_task_t tasks[3];
        uint32_t nt = (n < 1000) ? 1 : nthreads;
        for (uint32_t tid = 0; tid < nt; tid++) {
            tasks[tid] = (sort_w3_task_t){syn, sorted, off, shift, n, tid, nt, 0, 0, {0}};
            if (tid + 1 < nt) {
                if (pthread_create(&th[tid], NULL, sort_w3_worker, &tasks[tid]) != 0) die("pthread_create failed");
            } else {
                sort_w3_worker(&tasks[tid]);
            }
        }
        for (uint32_t tid = 0; tid + 1 < nt; tid++) pthread_join(th[tid], NULL);
        for (uint32_t tid = 0; tid < nt; tid++) {
            w3_acc += tasks[tid].acc3;
            if (tasks[tid].has_wit && !has_w3_wit) {
                has_w3_wit = 1;
                memcpy(w3_wit, tasks[tid].wit, sizeof(w3_wit));
                if (col_label_xor_nonzero(lab, wK, w3_wit, 3)) w3_harm = 1;
            }
        }
    }
    free(sorted);
    free(off);

    uint64_t w4_acc = 0, w4_harm = 0;
    uint32_t w4_wit[4] = {0, 0, 0, 0};
    int has_w4_wit = 0;
    if (count_a4 && w1_acc == 0 && w2_acc == 0 && w3_acc == 0) {
        uint64_t acc3 = 0, harm3 = 0;
        size_t cap = ((size_t)n * (n - 1) / 2) / nbuckets + n + 1024;
        pair_t *pairs = xcalloc(cap, sizeof(pair_t));
        for (uint32_t bk = 0; bk < nbuckets; bk++) {
            size_t len = 0;
            for (uint32_t i = 0; i < n; i++) {
                uint64_t si = syn[i];
                for (uint32_t j = i + 1; j < n; j++) {
                    uint64_t x = si ^ syn[j];
                    if ((uint32_t)(x % nbuckets) == bk) {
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
            for (size_t s = 0; s < len; ) {
                size_t e = s + 1;
                while (e < len && pairs[e].key == pairs[s].key) e++;
                for (size_t a = s; a < e; a++) {
                    for (size_t b = a + 1; b < e; b++) {
                        uint32_t c4[4] = {pairs[a].i, pairs[a].j, pairs[b].i, pairs[b].j};
                        if (c4[0] == c4[2] || c4[0] == c4[3] || c4[1] == c4[2] || c4[1] == c4[3]) continue;
                        acc3++;
                        if (col_label_xor_nonzero(lab, wK, c4, 4)) {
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

    printf("{\"engine\":\"msd_uuv_phase3_verify_sort\",\"mode\":\"from_cols\","
           "\"n\":%u,\"k\":%u,\"r\":%u,"
           "\"w1_accepted\":%" PRIu64 ",\"w2_accepted\":%" PRIu64 ",\"w3_accepted\":%" PRIu64 ","
           "\"w1_harmful\":%" PRIu64 ",\"w2_harmful\":%" PRIu64 ",\"w3_harmful\":%" PRIu64,
           n, k, r, w1_acc, w2_acc, w3_acc, w1_harm, w2_harm, w3_harm);
    if (count_a4 && w1_acc == 0 && w2_acc == 0 && w3_acc == 0) {
        printf(",\"w4_accepted\":%" PRIu64 ",\"A_4\":%" PRIu64, w4_acc, w4_harm);
    }
    if (has_w4_wit) printf(",\"d_Z\":4,\"witness\":[%u,%u,%u,%u]", w4_wit[0], w4_wit[1], w4_wit[2], w4_wit[3]);
    else if (has_w3_wit) printf(",\"d_Z\":3,\"witness\":[%u,%u,%u]", w3_wit[0], w3_wit[1], w3_wit[2]);
    printf(",\"seconds\":%.3f}\n", now_sec() - t0);
    free(lab);
    free(syn);
}

int main(int argc, char **argv) {
    const char *design_path = NULL;
    const char *cols_path = NULL;
    int count_a4 = 0;
    uint32_t nbuckets = 32;
    uint32_t nthreads = 3;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--design") == 0 && i + 1 < argc) {
            design_path = argv[++i];
        } else if (strcmp(argv[i], "--from-cols") == 0 && i + 1 < argc) {
            cols_path = argv[++i];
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
        fprintf(stderr, "usage: %s (--design FILE | --from-cols FILE) [--count-a4] [--buckets B] [--threads 1..3]\n", argv[0]);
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

    /* 1. Build monomials and A_mat directly */
    uint32_t dimA = 0;
    for (uint32_t s = 0; s < M; s++) if ((uint32_t)__builtin_popcount(s) <= r) dimA++;
    if (k >= dimA) die("k >= dimA");
    uint32_t t_dim = dimA - k;
    uint32_t r_chk = t_dim + L + 1u;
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

    /* 2. Build transposed k x (dimA + L + 1) matrix [M_P | h*b|_P] and run RIGHT-TO-LEFT RREF */
    uint32_t aug_cols = dimA + L + 1u;
    uint32_t aug_nw = (aug_cols + 63u) / 64u;
    uint64_t *aug = xcalloc((size_t)k * aug_nw, sizeof(uint64_t));
    for (uint32_t i = 0; i < k; i++) {
        uint32_t p = d.points[i];
        uint64_t *row = &aug[(size_t)i * aug_nw];
        uint32_t pw = p >> 6;
        uint64_t pb = 1ULL << (p & 63u);
        for (uint32_t m = 0; m < dimA; m++) {
            if (A_mat[(size_t)m * wM + pw] & pb) set_bit(row, m);
        }
        if (d.copies[i] == 1) {
            set_bit(row, dimA); /* b = 1 */
            for (uint32_t b = 0; b < L; b++) {
                if ((p >> b) & 1u) set_bit(row, dimA + 1u + b);
            }
        }
    }

    uint32_t *piv_col = xcalloc(k, sizeof(uint32_t));
    uint32_t rank_ap = rref_rtl_rank(aug, k, dimA, aug_nw, piv_col, nthreads);
    if (rank_ap != k) die("P is NOT independent for RM(r, L)");

    /* 3. Build check matrix G_0 on FULL 2^(L+1) parent coordinates, verify G_0|_J == 0, then drop J */
    uint8_t *is_piv = xcalloc(dimA, 1);
    for (uint32_t i = 0; i < k; i++) is_piv[piv_col[i]] = 1;
    uint32_t *free_col = xcalloc(t_dim, sizeof(uint32_t));
    uint32_t nf = 0;
    for (uint32_t c = 0; c < dimA; c++) if (!is_piv[c]) free_col[nf++] = c;
    free(is_piv);

    uint64_t *G0_full0 = xcalloc((size_t)r_chk * wM, sizeof(uint64_t));
    uint64_t *G0_full1 = xcalloc((size_t)r_chk * wM, sizeof(uint64_t));

    /* First t_dim rows: (a_u, a_u) for a_u in A_P */
    for (uint32_t u = 0; u < t_dim; u++) {
        uint32_t fc = free_col[u];
        uint64_t *r0 = &G0_full0[(size_t)u * wM];
        memcpy(r0, &A_mat[(size_t)fc * wM], (size_t)wM * sizeof(uint64_t));
        for (uint32_t i = 0; i < k; i++) {
            if (get_bit(&aug[(size_t)i * aug_nw], fc)) {
                xor_rows(r0, &A_mat[(size_t)piv_col[i] * wM], wM);
            }
        }
        memcpy(&G0_full1[(size_t)u * wM], r0, (size_t)wM * sizeof(uint64_t));
    }
    /* Last L+1 rows: (a_b, a_b + b) */
    for (uint32_t b = 0; b <= L; b++) {
        uint64_t *r0 = &G0_full0[(size_t)(t_dim + b) * wM];
        uint64_t *r1 = &G0_full1[(size_t)(t_dim + b) * wM];
        uint32_t col = dimA + b;
        for (uint32_t i = 0; i < k; i++) {
            if (get_bit(&aug[(size_t)i * aug_nw], col)) {
                xor_rows(r0, &A_mat[(size_t)piv_col[i] * wM], wM);
            }
        }
        memcpy(r1, r0, (size_t)wM * sizeof(uint64_t));
        for (uint32_t x = 0; x < M; x++) {
            int bv = (b == 0) ? 1 : (int)((x >> (b - 1)) & 1u);
            if (bv) r1[x >> 6] ^= 1ULL << (x & 63u);
        }
    }
    free(aug);
    free(piv_col);
    free(free_col);
    free(A_mat);

    /* Explicitly verify G_0 vanishes on EVERY punctured coordinate J = {h(p)*M + p} */
    for (uint32_t row = 0; row < r_chk; row++) {
        const uint64_t *r0 = &G0_full0[(size_t)row * wM];
        const uint64_t *r1 = &G0_full1[(size_t)row * wM];
        for (uint32_t i = 0; i < k; i++) {
            uint32_t p = d.points[i];
            int val = d.copies[i] ? get_bit(r1, p) : get_bit(r0, p);
            if (val != 0) die("internal: G_0 does not vanish on punctured coordinate J");
        }
    }

    /* Project G_0 onto kept coordinates (increasing y*M + x) */
    uint8_t *is_p = xcalloc(M, 1);
    uint8_t *h_at = xcalloc(M, 1);
    for (uint32_t i = 0; i < k; i++) {
        is_p[d.points[i]] = 1;
        h_at[d.points[i]] = d.copies[i];
    }
    uint32_t *kept_x = xcalloc(n_cols, sizeof(uint32_t));
    uint8_t *kept_y = xcalloc(n_cols, 1);
    uint32_t col = 0;
    for (uint32_t y = 0; y < 2; y++) {
        for (uint32_t x = 0; x < M; x++) {
            if (is_p[x] && h_at[x] == y) continue;
            kept_x[col] = x;
            kept_y[col] = (uint8_t)y;
            col++;
        }
    }
    free(is_p);
    free(h_at);
    if (col != n_cols) die("internal: kept count mismatch");

    uint64_t *G0 = xcalloc((size_t)r_chk * wN, sizeof(uint64_t));
    uint64_t *syn = xcalloc(n_cols, sizeof(uint64_t));
    for (uint32_t c = 0; c < n_cols; c++) {
        uint32_t x = kept_x[c];
        uint8_t y = kept_y[c];
        uint64_t sv = 0;
        for (uint32_t b = 0; b < r_chk; b++) {
            const uint64_t *src = y ? &G0_full1[(size_t)b * wM] : &G0_full0[(size_t)b * wM];
            if (get_bit(src, x)) {
                set_bit(&G0[(size_t)b * wN], c);
                sv |= 1ULL << b;
            }
        }
        syn[c] = sv;
    }
    free(G0_full0);
    free(G0_full1);

    /* Check rank(G_0) == r_chk on kept columns */
    uint64_t *G0_copy = xcalloc((size_t)r_chk * wN, sizeof(uint64_t));
    memcpy(G0_copy, G0, (size_t)r_chk * wN * sizeof(uint64_t));
    uint32_t rank_g0 = rref_rtl_rank(G0_copy, r_chk, n_cols, wN, NULL, 1);
    free(G0_copy);
    if (rank_g0 != r_chk) die("G_0 is not full rank on kept columns");

    double t_build = now_sec() - t0;

    /* 4. Engine 2: 16-bit radix-bucketed qsort sorted-array search (NO hash table!) */
    double td0 = now_sec();
    entry_t *sorted = xcalloc(n_cols, sizeof(entry_t));
    uint64_t w1_acc = 0, w2_acc = 0;
    for (uint32_t c = 0; c < n_cols; c++) {
        if (syn[c] == 0) w1_acc++;
        sorted[c].syn = syn[c];
        sorted[c].idx = c;
    }
    qsort(sorted, n_cols, sizeof(entry_t), cmp_entry_asc);
    for (uint32_t a = 0; a < n_cols; a++) {
        for (uint32_t b = a + 1; b < n_cols && sorted[b].syn == sorted[a].syn; b++) {
            w2_acc++;
        }
    }
    uint32_t shift = (r_chk > 16u) ? (r_chk - 16u) : 0u;
    uint32_t *off = xcalloc(65537, sizeof(uint32_t));
    for (uint32_t c = 0; c < n_cols; c++) off[((sorted[c].syn >> shift) & 0xFFFFu) + 1u]++;
    for (uint32_t b = 1; b <= 65536; b++) off[b] += off[b - 1];

    uint64_t w3_acc = 0;
    uint32_t w3_wit[3] = {0, 0, 0};
    int has_w3_wit = 0;
    if (w1_acc == 0 && w2_acc == 0) {
        pthread_t th[3];
        sort_w3_task_t tasks[3];
        uint32_t nt = (n_cols < 1000) ? 1 : nthreads;
        for (uint32_t tid = 0; tid < nt; tid++) {
            tasks[tid] = (sort_w3_task_t){syn, sorted, off, shift, n_cols, tid, nt, 0, 0, {0}};
            if (tid + 1 < nt) {
                if (pthread_create(&th[tid], NULL, sort_w3_worker, &tasks[tid]) != 0) die("pthread_create failed");
            } else {
                sort_w3_worker(&tasks[tid]);
            }
        }
        for (uint32_t tid = 0; tid + 1 < nt; tid++) pthread_join(th[tid], NULL);
        for (uint32_t tid = 0; tid < nt; tid++) {
            w3_acc += tasks[tid].acc3;
            if (tasks[tid].has_wit && !has_w3_wit) {
                has_w3_wit = 1;
                memcpy(w3_wit, tasks[tid].wit, sizeof(w3_wit));
            }
        }
    }
    free(sorted);
    free(off);

    /* 5. Weight-4 witness via independent high-index pair scan + parent-level harmfulness proof */
    uint32_t w4_wit[4] = {0, 0, 0, 0};
    int has_w4_wit = 0;
    uint32_t harm_gen_mask = 0;
    int harm_gen_is_b = 0;
    int wit_verified = 0;
    if (w1_acc == 0 && w2_acc == 0 && w3_acc == 0) {
        uint64_t lo_mask = (t_dim < 64u) ? ((1ULL << t_dim) - 1ULL) : ~0ULL;
        size_t cap = 200000;
        pair_t *pairs = xcalloc(cap, sizeof(pair_t));
        size_t len = 0;
        /* Scan backwards from n_cols - 1 to pick an independent witness from Engine 1 */
        for (uint32_t ii = n_cols; ii > 0 && len < cap; ii--) {
            uint32_t i = ii - 1;
            if ((syn[i] & lo_mask) != 0) continue;
            uint64_t si = syn[i];
            for (uint32_t jj = i; jj > 0 && len < cap; jj--) {
                uint32_t j = jj - 1;
                if ((syn[j] & lo_mask) != 0) continue;
                pairs[len].key = si ^ syn[j];
                pairs[len].i = j;
                pairs[len].j = i;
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
                    if (g0_accepts(G0, r_chk, wN, c4, 4) &&
                        parent_harmful_witness(L, r, kept_x, kept_y, c4, 4, &harm_gen_mask, &harm_gen_is_b)) {
                        has_w4_wit = 1;
                        memcpy(w4_wit, c4, sizeof(w4_wit));
                        wit_verified = 1;
                    }
                }
            }
            s = e;
        }
        free(pairs);
    }
    double t_dist = now_sec() - td0;

    int dz = 0;
    if (w1_acc == 0 && w2_acc == 0 && w3_acc == 0 && has_w4_wit && wit_verified) dz = 4;
    else if (w1_acc > 0) dz = 1;
    else if (w2_acc > 0) dz = 2;
    else if (w3_acc > 0) dz = 3;

    printf("{\"engine\":\"msd_uuv_phase3_verify_sort\",\"mode\":\"design\","
           "\"L\":%u,\"r_rm\":%u,\"n\":%u,\"k\":%u,\"r_chk\":%u,\"N\":%u,"
           "\"rank_A_P\":%u,\"rank_G0\":%u,\"g0_vanishes_on_J\":true,"
           "\"reduced\":%s,"
           "\"w1_accepted\":%" PRIu64 ",\"w2_accepted\":%" PRIu64 ",\"w3_accepted\":%" PRIu64 ","
           "\"d_Z\":%d",
           L, r, n_cols, k, r_chk, k + r_chk,
           rank_ap, rank_g0,
           (w1_acc == 0 && w2_acc == 0) ? "true" : "false",
           w1_acc, w2_acc, w3_acc, dz);
    if (has_w4_wit) {
        printf(",\"witness\":[%u,%u,%u,%u],\"witness_parent_verified\":true,"
               "\"harmful_parent_generator\":\"%s:%u\"",
               w4_wit[0], w4_wit[1], w4_wit[2], w4_wit[3],
               harm_gen_is_b ? "B_lin" : "A_mono", harm_gen_mask);
    } else if (has_w3_wit) {
        printf(",\"witness\":[%u,%u,%u]", w3_wit[0], w3_wit[1], w3_wit[2]);
    }
    printf(",\"build_seconds\":%.3f,\"distance_seconds\":%.3f,\"total_seconds\":%.3f}\n",
           t_build, t_dist, now_sec() - t0);

    free(G0);
    free(syn);
    free(kept_x);
    free(kept_y);
    free(d.points);
    free(d.copies);
    return (dz == 4) ? 0 : 1;
}
