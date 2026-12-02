/*
 * msd_dz_enum.c -- exact Z-distance enumerator for magic-state factories (C11).
 *
 * A factory column j is a pair (P_j, S_j): its label over the k outputs and its syndrome over
 * the r checks.  A fault set F is accepted when XOR_{j in F} S_j = 0 and harmful when
 * XOR_{j in F} P_j != 0.  The Z distance d_Z is the smallest size of an accepted harmful set.
 *
 * For w = 1, 2, ..., wmax (wmax <= 5) the program counts, exactly and exhaustively, the accepted
 * fault sets of size w and the accepted harmful ones (A_w).  It stops at the first w with A_w > 0,
 * which is then d_Z exactly (every smaller size was excluded by the same exhaustive count), and
 * prints one witness.  If A_w = 0 for every w <= wmax it prints the proven bound d_Z >= wmax + 1.
 *
 *   w = 1: columns with S_j = 0.
 *   w = 2: pairs with S_i = S_j (syndromes sorted).
 *   w = 3: for each pair i < j, the columns l > j with S_l = S_i ^ S_j (binary search).
 *   w = 4: pairs grouped by S_i ^ S_j; two disjoint pairs in a group form a 4-set, and each
 *          4-set arises from exactly 3 of its pair splits.
 *   w = 5: for each triple i < j < l, the pairs (m, o) with S_m ^ S_o = S_i ^ S_j ^ S_l and
 *          {m, o} disjoint from {i, j, l}; each 5-set arises from exactly 10 (triple, pair) splits.
 *
 * Input file (whitespace separated): "n k r", then n lines "LABEL SYNDROME" in hexadecimal.  The
 * label is the k-bit output part (bit a = output a) and the syndrome the r-bit check part
 * (bit b = check b); r <= 64 and k <= 65536.
 *
 * Usage: msd_dz_enum INPUT WMAX
 * Build: cc -std=c11 -O2 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined \
 *            -fno-sanitize-recover=all -o msd_dz_enum msd_dz_enum.c
 */
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint64_t key;
    uint32_t i;
    uint32_t j;
} pair_t;

static size_t n_cols;
static size_t k_out;
static size_t r_chk;
static size_t words;    /* uint64 words per label */
static uint64_t *lab;   /* n_cols * words */
static uint64_t *syn;   /* n_cols */

static void die(const char *msg) {
    fprintf(stderr, "error: %s\n", msg);
    exit(2);
}

static void *xcalloc(size_t count, size_t size) {
    if (count == 0) {
        count = 1;
    }
    if (size != 0 && count > SIZE_MAX / size) {
        die("allocation size overflow");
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

/* Parse a hex token into nw little-endian words; reject bits at or beyond nbits. */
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
                    fprintf(stderr, "error: %s has a bit beyond its width: '%s'\n", what, tok);
                    exit(2);
                }
                out[bit / 64] |= (uint64_t)1 << (bit % 64);
            }
        }
    }
}

static char *next_token(char **cursor) {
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

static void read_input(const char *path) {
    FILE *f = fopen(path, "rb");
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
    char *t1 = next_token(&cur);
    char *t2 = next_token(&cur);
    char *t3 = next_token(&cur);
    if (t1 == NULL || t2 == NULL || t3 == NULL) {
        die("missing header");
    }
    n_cols = (size_t)parse_ll(t1, 1, 2000000, "n");
    k_out = (size_t)parse_ll(t2, 1, 65536, "k");
    r_chk = (size_t)parse_ll(t3, 0, 64, "r");
    words = (k_out + 63) / 64;
    lab = xcalloc(n_cols * words, sizeof(uint64_t));
    syn = xcalloc(n_cols, sizeof(uint64_t));
    for (size_t j = 0; j < n_cols; j++) {
        char *tl = next_token(&cur);
        char *ts = next_token(&cur);
        if (tl == NULL || ts == NULL) {
            die("truncated column list");
        }
        parse_hex(tl, &lab[j * words], words, k_out, "label");
        uint64_t s = 0;
        parse_hex(ts, &s, 1, r_chk, "syndrome");
        syn[j] = s;
    }
    if (next_token(&cur) != NULL) {
        die("trailing data after the last column");
    }
    free(buf);
}

static int label_xor_nonzero(const size_t *idx, size_t m) {
    for (size_t w = 0; w < words; w++) {
        uint64_t acc = 0;
        for (size_t t = 0; t < m; t++) {
            acc ^= lab[idx[t] * words + w];
        }
        if (acc != 0) {
            return 1;
        }
    }
    return 0;
}

static int cmp_u64_idx(const void *a, const void *b) {
    const uint64_t *x = a;
    const uint64_t *y = b;
    if (x[0] != y[0]) {
        return x[0] < y[0] ? -1 : 1;
    }
    return x[1] < y[1] ? -1 : (x[1] > y[1] ? 1 : 0);
}

static int cmp_pair(const void *a, const void *b) {
    const pair_t *x = a;
    const pair_t *y = b;
    if (x->key != y->key) {
        return x->key < y->key ? -1 : 1;
    }
    if (x->i != y->i) {
        return x->i < y->i ? -1 : 1;
    }
    return x->j < y->j ? -1 : (x->j > y->j ? 1 : 0);
}

/* sorted (syndrome, index) table for lookups */
static uint64_t *stab_sorted; /* 2 * n_cols */

static size_t lower_bound_syn(uint64_t key) {
    size_t lo = 0;
    size_t hi = n_cols;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (stab_sorted[2 * mid] < key) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return lo;
}

static void print_result(size_t w, uint64_t accepted, uint64_t harmful, const size_t *wit) {
    printf("{\"n\": %zu, \"k\": %zu, \"r\": %zu, \"weight\": %zu, \"accepted\": %" PRIu64
           ", \"accepted_harmful\": %" PRIu64,
           n_cols, k_out, r_chk, w, accepted, harmful);
    if (harmful > 0) {
        printf(", \"d_Z\": %zu, \"witness\": [", w);
        for (size_t t = 0; t < w; t++) {
            printf("%s%zu", t ? ", " : "", wit[t]);
        }
        printf("]");
    }
    printf("}\n");
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: %s INPUT WMAX   (WMAX in 1..5)\n", argv[0]);
        return 2;
    }
    size_t wmax = (size_t)parse_ll(argv[2], 1, 5, "WMAX");
    read_input(argv[1]);

    stab_sorted = xcalloc(2 * n_cols, sizeof(uint64_t));
    for (size_t j = 0; j < n_cols; j++) {
        stab_sorted[2 * j] = syn[j];
        stab_sorted[2 * j + 1] = j;
    }
    qsort(stab_sorted, n_cols, 2 * sizeof(uint64_t), cmp_u64_idx);

    size_t wit[5] = {0, 0, 0, 0, 0};
    for (size_t w = 1; w <= wmax; w++) {
        uint64_t accepted = 0;
        uint64_t harmful = 0;
        size_t idx[5];
        if (w == 1) {
            for (size_t j = 0; j < n_cols; j++) {
                if (syn[j] == 0) {
                    accepted++;
                    idx[0] = j;
                    if (label_xor_nonzero(idx, 1)) {
                        if (harmful == 0) {
                            wit[0] = j;
                        }
                        harmful++;
                    }
                }
            }
        } else if (w == 2) {
            for (size_t a = 0; a + 1 < n_cols; a++) {
                for (size_t b = a + 1; b < n_cols && stab_sorted[2 * b] == stab_sorted[2 * a]; b++) {
                    accepted++;
                    idx[0] = (size_t)stab_sorted[2 * a + 1];
                    idx[1] = (size_t)stab_sorted[2 * b + 1];
                    if (label_xor_nonzero(idx, 2)) {
                        if (harmful == 0) {
                            wit[0] = idx[0];
                            wit[1] = idx[1];
                        }
                        harmful++;
                    }
                }
            }
        } else if (w == 3) {
            for (size_t i = 0; i < n_cols; i++) {
                for (size_t j = i + 1; j < n_cols; j++) {
                    uint64_t key = syn[i] ^ syn[j];
                    for (size_t pos = lower_bound_syn(key); pos < n_cols && stab_sorted[2 * pos] == key; pos++) {
                        size_t l = (size_t)stab_sorted[2 * pos + 1];
                        if (l <= j) {
                            continue;
                        }
                        accepted++;
                        idx[0] = i;
                        idx[1] = j;
                        idx[2] = l;
                        if (label_xor_nonzero(idx, 3)) {
                            if (harmful == 0) {
                                wit[0] = i;
                                wit[1] = j;
                                wit[2] = l;
                            }
                            harmful++;
                        }
                    }
                }
            }
        } else {
            size_t npairs = n_cols * (n_cols - 1) / 2;
            pair_t *pairs = xcalloc(npairs, sizeof(pair_t));
            size_t t = 0;
            for (size_t i = 0; i < n_cols; i++) {
                for (size_t j = i + 1; j < n_cols; j++) {
                    pairs[t].key = syn[i] ^ syn[j];
                    pairs[t].i = (uint32_t)i;
                    pairs[t].j = (uint32_t)j;
                    t++;
                }
            }
            qsort(pairs, npairs, sizeof(pair_t), cmp_pair);
            if (w == 4) {
                uint64_t acc3 = 0;
                uint64_t harm3 = 0;
                size_t start = 0;
                while (start < npairs) {
                    size_t end = start;
                    while (end < npairs && pairs[end].key == pairs[start].key) {
                        end++;
                    }
                    for (size_t x = start; x < end; x++) {
                        for (size_t y = x + 1; y < end; y++) {
                            size_t a0 = pairs[x].i, a1 = pairs[x].j, b0 = pairs[y].i, b1 = pairs[y].j;
                            if (a0 == b0 || a0 == b1 || a1 == b0 || a1 == b1) {
                                continue;
                            }
                            acc3++;
                            idx[0] = a0;
                            idx[1] = a1;
                            idx[2] = b0;
                            idx[3] = b1;
                            if (label_xor_nonzero(idx, 4)) {
                                if (harm3 == 0) {
                                    memcpy(wit, idx, 4 * sizeof(size_t));
                                }
                                harm3++;
                            }
                        }
                    }
                    start = end;
                }
                if (acc3 % 3 != 0 || harm3 % 3 != 0) {
                    die("internal: 4-set split count not divisible by 3");
                }
                accepted = acc3 / 3;
                harmful = harm3 / 3;
            } else {
                uint64_t acc10 = 0;
                uint64_t harm10 = 0;
                for (size_t i = 0; i < n_cols; i++) {
                    for (size_t j = i + 1; j < n_cols; j++) {
                        for (size_t l = j + 1; l < n_cols; l++) {
                            uint64_t key = syn[i] ^ syn[j] ^ syn[l];
                            size_t lo = 0;
                            size_t hi = npairs;
                            while (lo < hi) {
                                size_t mid = lo + (hi - lo) / 2;
                                if (pairs[mid].key < key) {
                                    lo = mid + 1;
                                } else {
                                    hi = mid;
                                }
                            }
                            for (size_t pos = lo; pos < npairs && pairs[pos].key == key; pos++) {
                                size_t m = pairs[pos].i, o = pairs[pos].j;
                                if (m == i || m == j || m == l || o == i || o == j || o == l) {
                                    continue;
                                }
                                acc10++;
                                idx[0] = i;
                                idx[1] = j;
                                idx[2] = l;
                                idx[3] = m;
                                idx[4] = o;
                                if (label_xor_nonzero(idx, 5)) {
                                    if (harm10 == 0) {
                                        memcpy(wit, idx, 5 * sizeof(size_t));
                                    }
                                    harm10++;
                                }
                            }
                        }
                    }
                }
                if (acc10 % 10 != 0 || harm10 % 10 != 0) {
                    die("internal: 5-set split count not divisible by 10");
                }
                accepted = acc10 / 10;
                harmful = harm10 / 10;
            }
            free(pairs);
        }
        print_result(w, accepted, harmful, wit);
        if (harmful > 0) {
            free(stab_sorted);
            free(lab);
            free(syn);
            return 0;
        }
    }
    printf("{\"n\": %zu, \"k\": %zu, \"r\": %zu, \"d_Z_lower_bound\": %zu}\n", n_cols, k_out, r_chk, wmax + 1);
    free(stab_sorted);
    free(lab);
    free(syn);
    return 0;
}
