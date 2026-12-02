/*
 * msd_phase4_verify_hash.c -- exact d_Z <= 3 verifier using open-addressed syndrome buckets (C11).
 *
 * Independent verifier #1 for Phase 4 distance-3 pure-T magic-state factories.
 * Reads the standard column format:
 *   header: "n k r"  (1 <= n <= 2000000, 1 <= k <= 65536, 0 <= r <= 32)
 *   n lines: "LABEL_HEX SYNDROME_HEX"
 *
 * Exhaustively computes:
 *   w = 1: accepted (S_j = 0) and accepted harmful (S_j = 0, P_j != 0)
 *   w = 2: accepted (S_i = S_j) and accepted harmful (S_i = S_j, P_i != P_j)
 *   w = 3: exact accepted (S_i ^ S_j ^ S_l = 0) and exact A_3 = accepted harmful
 *          (S_i ^ S_j ^ S_l = 0, P_i ^ P_j ^ P_l != 0), plus lexicographically first witness.
 *
 * Build:
 *   cc -std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined \
 *      -fno-sanitize-recover=all -o msd_phase4_verify_hash msd_phase4_verify_hash.c
 */
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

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

static inline uint32_t hash_u32(uint32_t x) {
    x ^= x >> 16;
    x *= 0x7feb352du;
    x ^= x >> 15;
    x *= 0x846ca68bu;
    x ^= x >> 16;
    return x;
}

static inline int label_nz1(const uint64_t *lab, size_t words, size_t i) {
    const uint64_t *a = &lab[i * words];
    for (size_t w = 0; w < words; w++) {
        if (a[w] != 0) {
            return 1;
        }
    }
    return 0;
}

static inline int label_nz2(const uint64_t *lab, size_t words, size_t i, size_t j) {
    const uint64_t *a = &lab[i * words];
    const uint64_t *b = &lab[j * words];
    for (size_t w = 0; w < words; w++) {
        if ((a[w] ^ b[w]) != 0) {
            return 1;
        }
    }
    return 0;
}

static inline int label_nz3(const uint64_t *lab, size_t words, size_t i, size_t j, size_t l) {
    const uint64_t *a = &lab[i * words];
    const uint64_t *b = &lab[j * words];
    const uint64_t *c = &lab[l * words];
    for (size_t w = 0; w < words; w++) {
        if ((a[w] ^ b[w] ^ c[w]) != 0) {
            return 1;
        }
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "usage: %s INPUT_COLUMNS\n", argv[0]);
        return 2;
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
    size_t n_cols = (size_t)parse_ll(t1, 1, 2000000, "n");
    size_t k_out = (size_t)parse_ll(t2, 1, 65536, "k");
    size_t r_chk = (size_t)parse_ll(t3, 0, 32, "r");
    size_t words = (k_out + 63) / 64;

    uint64_t *lab = xcalloc(n_cols * words, sizeof(uint64_t));
    uint32_t *syn = xcalloc(n_cols, sizeof(uint32_t));

    for (size_t j = 0; j < n_cols; j++) {
        char *tl = next_tok(&cur);
        char *ts = next_tok(&cur);
        if (tl == NULL || ts == NULL) {
            die("truncated column list");
        }
        parse_hex(tl, &lab[j * words], words, k_out, "label");
        uint64_t s = 0;
        parse_hex(ts, &s, 1, r_chk, "syndrome");
        syn[j] = (uint32_t)s;
    }
    if (next_tok(&cur) != NULL) {
        die("trailing data after last column");
    }
    free(buf);

    /* Build chained hash table keyed by syndrome; insert reverse so chains are sorted ascending. */
    size_t cap = 16;
    while (cap < 4 * n_cols) {
        cap <<= 1;
    }
    size_t mask = cap - 1;
    uint32_t *head = xcalloc(cap, sizeof(uint32_t));
    uint32_t *next_col = xcalloc(n_cols, sizeof(uint32_t));
    for (size_t s = 0; s < cap; s++) {
        head[s] = UINT32_MAX;
    }
    for (size_t idx = n_cols; idx > 0; idx--) {
        size_t j = idx - 1;
        size_t slot = (size_t)(hash_u32(syn[j]) & (uint32_t)mask);
        next_col[j] = head[slot];
        head[slot] = (uint32_t)j;
    }

    /* w = 1 */
    uint64_t acc1 = 0, harm1 = 0, zero_cols = 0;
    size_t wit1 = 0;
    for (size_t j = 0; j < n_cols; j++) {
        if (syn[j] == 0) {
            acc1++;
            if (label_nz1(lab, words, j)) {
                if (harm1 == 0) {
                    wit1 = j;
                }
                harm1++;
            } else {
                zero_cols++;
            }
        }
    }

    /* w = 2 */
    uint64_t acc2 = 0, harm2 = 0, dup_cols = 0;
    size_t wit2[2] = {0, 0};
    for (size_t i = 0; i < n_cols; i++) {
        uint32_t si = syn[i];
        size_t slot = (size_t)(hash_u32(si) & (uint32_t)mask);
        for (uint32_t j = head[slot]; j != UINT32_MAX; j = next_col[j]) {
            if ((size_t)j > i && syn[j] == si) {
                acc2++;
                if (label_nz2(lab, words, i, (size_t)j)) {
                    if (harm2 == 0) {
                        wit2[0] = i;
                        wit2[1] = (size_t)j;
                    }
                    harm2++;
                } else {
                    dup_cols++;
                }
            }
        }
    }

    int reduced = (zero_cols == 0 && dup_cols == 0) ? 1 : 0;

    /* w = 3 (always run if w1 and w2 are clean) */
    uint64_t acc3 = 0, harm3 = 0;
    size_t wit3[3] = {0, 0, 0};
    int ran_w3 = 0;
    if (harm1 == 0 && harm2 == 0) {
        ran_w3 = 1;
        for (size_t i = 0; i < n_cols; i++) {
            uint32_t si = syn[i];
            for (size_t j = i + 1; j < n_cols; j++) {
                uint32_t key = si ^ syn[j];
                size_t slot = (size_t)(hash_u32(key) & (uint32_t)mask);
                for (uint32_t l = head[slot]; l != UINT32_MAX; l = next_col[l]) {
                    if ((size_t)l > j && syn[l] == key) {
                        acc3++;
                        if (label_nz3(lab, words, i, j, (size_t)l)) {
                            if (harm3 == 0) {
                                wit3[0] = i;
                                wit3[1] = j;
                                wit3[2] = (size_t)l;
                            }
                            harm3++;
                        }
                    }
                }
            }
        }
    }

    printf("{\"engine\": \"msd_phase4_verify_hash\", \"n\": %zu, \"k\": %zu, \"r\": %zu, "
           "\"reduced\": %s, \"zero_columns\": %" PRIu64 ", \"duplicate_columns\": %" PRIu64 ", "
           "\"w1_accepted\": %" PRIu64 ", \"w1_harmful\": %" PRIu64 ", "
           "\"w2_accepted\": %" PRIu64 ", \"w2_harmful\": %" PRIu64,
           n_cols, k_out, r_chk, reduced ? "true" : "false", zero_cols, dup_cols,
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

    free(head);
    free(next_col);
    free(lab);
    free(syn);
    return 0;
}
