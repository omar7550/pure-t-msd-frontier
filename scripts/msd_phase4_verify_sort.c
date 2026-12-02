/*
 * msd_phase4_verify_sort.c -- exact d_Z <= 3 verifier using qsort + binary search (C11).
 *
 * Independent verifier #2 for Phase 4 distance-3 pure-T magic-state factories.
 * Uses no hash tables: sorts (syndrome, column_index) tuples via qsort, scans runs
 * for w = 1 and w = 2, and uses binary search on the sorted syndrome array for w = 3.
 *
 * Usage: msd_phase4_verify_sort INPUT_COLUMNS [THREADS]   (THREADS in 1..3, default 1)
 * Build:
 *   cc -std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined \
 *      -fno-sanitize-recover=all -pthread -o msd_phase4_verify_sort msd_phase4_verify_sort.c
 */
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint32_t syn;
    uint32_t idx;
} syn_entry_t;

static size_t g_n_cols;
static size_t g_k_out;
static size_t g_r_chk;
static size_t g_words;
static uint64_t *g_lab;
static uint32_t *g_syn;
static syn_entry_t *g_sorted;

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

static int hexval(char c) {
    if (c >= '0' && c <= '9') {
        return c - '0';
    }
    if (c >= 'a' && c <= 'f') {
        return c - 'a' + 10;
    }
    if (c >= 'A' && c <= 'F') {
        return c - 'A' + 10;
    }
    return -1;
}

static void parse_hex(const char *tok, uint64_t *out, size_t nw, size_t nbits, const char *what) {
    size_t len = strlen(tok);
    if (len == 0) {
        die(what);
    }
    memset(out, 0, nw * sizeof(uint64_t));
    for (size_t pos = 0; pos < len; pos++) {
        int v = hexval(tok[len - 1 - pos]);
        if (v < 0) {
            fprintf(stderr, "error: bad hex digit in %s: '%s'\n", what, tok);
            exit(2);
        }
        for (int b = 0; b < 4; b++) {
            if ((v >> b) & 1) {
                size_t bit = 4 * pos + (size_t)b;
                if (bit >= nbits) {
                    fprintf(stderr, "error: %s bit out of range: '%s'\n", what, tok);
                    exit(2);
                }
                out[bit / 64] |= (uint64_t)1 << (bit % 64);
            }
        }
    }
}

static char *next_tok(char **cursor) {
    char *p = *cursor;
    while (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r') {
        p++;
    }
    if (*p == '\0') {
        return NULL;
    }
    char *start = p;
    while (*p != '\0' && *p != ' ' && *p != '\t' && *p != '\n' && *p != '\r') {
        p++;
    }
    if (*p != '\0') {
        *p = '\0';
        p++;
    }
    *cursor = p;
    return start;
}

static int cmp_entry(const void *a, const void *b) {
    const syn_entry_t *x = a;
    const syn_entry_t *y = b;
    if (x->syn != y->syn) {
        return x->syn < y->syn ? -1 : 1;
    }
    return x->idx < y->idx ? -1 : (x->idx > y->idx ? 1 : 0);
}

static inline int label_nz1(size_t i) {
    const uint64_t *a = &g_lab[i * g_words];
    for (size_t w = 0; w < g_words; w++) {
        if (a[w] != 0) {
            return 1;
        }
    }
    return 0;
}

static inline int label_nz2(size_t i, size_t j) {
    const uint64_t *a = &g_lab[i * g_words];
    const uint64_t *b = &g_lab[j * g_words];
    for (size_t w = 0; w < g_words; w++) {
        if ((a[w] ^ b[w]) != 0) {
            return 1;
        }
    }
    return 0;
}

static inline int label_nz3(size_t i, size_t j, size_t l) {
    const uint64_t *a = &g_lab[i * g_words];
    const uint64_t *b = &g_lab[j * g_words];
    const uint64_t *c = &g_lab[l * g_words];
    for (size_t w = 0; w < g_words; w++) {
        if ((a[w] ^ b[w] ^ c[w]) != 0) {
            return 1;
        }
    }
    return 0;
}

static inline size_t lower_bound_syn(uint32_t key) {
    size_t lo = 0;
    size_t hi = g_n_cols;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (g_sorted[mid].syn < key) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

typedef struct {
    size_t tid;
    size_t nthreads;
    uint64_t acc3;
    uint64_t harm3;
    int has_wit;
    size_t wit[3];
} w3_task_t;

static void *w3_worker(void *arg) {
    w3_task_t *t = arg;
    uint64_t acc = 0;
    uint64_t harm = 0;
    int has_w = 0;
    size_t wit[3] = {0, 0, 0};

    for (size_t i = t->tid; i < g_n_cols; i += t->nthreads) {
        uint32_t si = g_syn[i];
        for (size_t j = i + 1; j < g_n_cols; j++) {
            uint32_t key = si ^ g_syn[j];
            size_t pos = lower_bound_syn(key);
            while (pos < g_n_cols && g_sorted[pos].syn == key) {
                size_t l = (size_t)g_sorted[pos].idx;
                if (l > j) {
                    acc++;
                    if (label_nz3(i, j, l)) {
                        if (!has_w) {
                            wit[0] = i;
                            wit[1] = j;
                            wit[2] = l;
                            has_w = 1;
                        }
                        harm++;
                    }
                }
                pos++;
            }
        }
    }
    t->acc3 = acc;
    t->harm3 = harm;
    t->has_wit = has_w;
    t->wit[0] = wit[0];
    t->wit[1] = wit[1];
    t->wit[2] = wit[2];
    return NULL;
}

static int wit3_less(const size_t a[3], const size_t b[3]) {
    if (a[0] != b[0]) {
        return a[0] < b[0];
    }
    if (a[1] != b[1]) {
        return a[1] < b[1];
    }
    return a[2] < b[2];
}

int main(int argc, char **argv) {
    if (argc != 2 && argc != 3) {
        fprintf(stderr, "usage: %s INPUT_COLUMNS [THREADS]\n", argv[0]);
        return 2;
    }
    size_t nthreads = 1;
    if (argc == 3) {
        nthreads = (size_t)parse_ll(argv[2], 1, 3, "THREADS");
    }

    FILE *f = fopen(argv[1], "rb");
    if (f == NULL) {
        die("cannot open input");
    }
    if (fseek(f, 0, SEEK_END) != 0) {
        die("seek failed");
    }
    long sz = ftell(f);
    if (sz < 0) {
        die("tell failed");
    }
    if (fseek(f, 0, SEEK_SET) != 0) {
        die("seek failed");
    }
    char *buf = xcalloc((size_t)sz + 1, 1);
    if (fread(buf, 1, (size_t)sz, f) != (size_t)sz) {
        die("read failed");
    }
    fclose(f);
    if (memchr(buf, '\0', (size_t)sz) != NULL) {
        die("NUL byte in input");
    }
    buf[sz] = '\0';

    char *cur = buf;
    char *t1 = next_tok(&cur);
    char *t2 = next_tok(&cur);
    char *t3 = next_tok(&cur);
    if (t1 == NULL || t2 == NULL || t3 == NULL) {
        die("missing header");
    }
    g_n_cols = (size_t)parse_ll(t1, 1, 2000000, "n");
    g_k_out = (size_t)parse_ll(t2, 1, 65536, "k");
    g_r_chk = (size_t)parse_ll(t3, 0, 32, "r");
    g_words = (g_k_out + 63) / 64;

    g_lab = xcalloc(g_n_cols * g_words, sizeof(uint64_t));
    g_syn = xcalloc(g_n_cols, sizeof(uint32_t));
    g_sorted = xcalloc(g_n_cols, sizeof(syn_entry_t));

    for (size_t j = 0; j < g_n_cols; j++) {
        char *tl = next_tok(&cur);
        char *ts = next_tok(&cur);
        if (tl == NULL || ts == NULL) {
            die("truncated column list");
        }
        parse_hex(tl, &g_lab[j * g_words], g_words, g_k_out, "label");
        uint64_t s = 0;
        parse_hex(ts, &s, 1, g_r_chk, "syndrome");
        g_syn[j] = (uint32_t)s;
        g_sorted[j].syn = (uint32_t)s;
        g_sorted[j].idx = (uint32_t)j;
    }
    if (next_tok(&cur) != NULL) {
        die("trailing data after last column");
    }
    free(buf);

    qsort(g_sorted, g_n_cols, sizeof(syn_entry_t), cmp_entry);

    /* w = 1: leading zero-syndrome run */
    uint64_t acc1 = 0, harm1 = 0, zero_cols = 0;
    size_t wit1 = 0;
    for (size_t p = 0; p < g_n_cols && g_sorted[p].syn == 0; p++) {
        size_t j = (size_t)g_sorted[p].idx;
        acc1++;
        if (label_nz1(j)) {
            if (harm1 == 0) {
                wit1 = j;
            }
            harm1++;
        } else {
            zero_cols++;
        }
    }

    /* w = 2: contiguous equal-syndrome runs */
    uint64_t acc2 = 0, harm2 = 0, dup_cols = 0;
    size_t wit2[2] = {0, 0};
    for (size_t s = 0; s < g_n_cols; ) {
        size_t e = s + 1;
        while (e < g_n_cols && g_sorted[e].syn == g_sorted[s].syn) {
            e++;
        }
        for (size_t a = s; a < e; a++) {
            for (size_t b = a + 1; b < e; b++) {
                size_t i = (size_t)g_sorted[a].idx;
                size_t j = (size_t)g_sorted[b].idx;
                acc2++;
                if (label_nz2(i, j)) {
                    if (harm2 == 0 || i < wit2[0] || (i == wit2[0] && j < wit2[1])) {
                        wit2[0] = i;
                        wit2[1] = j;
                    }
                    harm2++;
                } else {
                    dup_cols++;
                }
            }
        }
        s = e;
    }

    int reduced = (zero_cols == 0 && dup_cols == 0) ? 1 : 0;

    /* w = 3 */
    uint64_t acc3 = 0, harm3 = 0;
    size_t wit3[3] = {0, 0, 0};
    int has_wit3 = 0;
    int ran_w3 = 0;
    if (harm1 == 0 && harm2 == 0) {
        ran_w3 = 1;
        w3_task_t tasks[3];
        pthread_t threads[3];
        for (size_t t = 0; t < nthreads; t++) {
            tasks[t].tid = t;
            tasks[t].nthreads = nthreads;
            tasks[t].acc3 = 0;
            tasks[t].harm3 = 0;
            tasks[t].has_wit = 0;
        }
        if (nthreads == 1) {
            w3_worker(&tasks[0]);
        } else {
            for (size_t t = 0; t < nthreads; t++) {
                if (pthread_create(&threads[t], NULL, w3_worker, &tasks[t]) != 0) {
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
            acc3 += tasks[t].acc3;
            harm3 += tasks[t].harm3;
            if (tasks[t].has_wit && (!has_wit3 || wit3_less(tasks[t].wit, wit3))) {
                wit3[0] = tasks[t].wit[0];
                wit3[1] = tasks[t].wit[1];
                wit3[2] = tasks[t].wit[2];
                has_wit3 = 1;
            }
        }
    }

    printf("{\"engine\": \"msd_phase4_verify_sort\", \"n\": %zu, \"k\": %zu, \"r\": %zu, "
           "\"reduced\": %s, \"zero_columns\": %" PRIu64 ", \"duplicate_columns\": %" PRIu64 ", "
           "\"w1_accepted\": %" PRIu64 ", \"w1_harmful\": %" PRIu64 ", "
           "\"w2_accepted\": %" PRIu64 ", \"w2_harmful\": %" PRIu64,
           g_n_cols, g_k_out, g_r_chk, reduced ? "true" : "false", zero_cols, dup_cols,
           acc1, harm1, acc2, harm2);
    if (ran_w3) {
        printf(", \"w3_accepted\": %" PRIu64 ", \"w3_harmful\": %" PRIu64, acc3, harm3);
    }
    if (harm1 > 0) {
        printf(", \"d_Z\": 1, \"A_d\": %" PRIu64 ", \"witness\": [%zu]", harm1, wit1);
    } else if (harm2 > 0) {
        printf(", \"d_Z\": 2, \"A_d\": %" PRIu64 ", \"witness\": [%zu, %zu]", harm2, wit2[0], wit2[1]);
    } else if (harm3 > 0) {
        printf(", \"d_Z\": 3, \"A_3\": %" PRIu64 ", \"witness\": [%zu, %zu, %zu]",
               harm3, wit3[0], wit3[1], wit3[2]);
    } else {
        printf(", \"d_Z\": null, \"d_Z_lower_bound\": 4, \"A_3\": 0, \"witness\": null");
    }
    printf("}\n");

    free(g_sorted);
    free(g_lab);
    free(g_syn);
    return 0;
}
