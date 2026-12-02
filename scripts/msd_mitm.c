/*
 * msd_mitm.c -- exact Z-distance of a magic-state factory by meet-in-the-middle on syndromes (C11).
 *
 * A factory column j is a pair (P_j, S_j): its label over the k outputs and its syndrome over
 * the r checks.  A fault set F is accepted when XOR_{j in F} S_j = 0 and harmful when
 * XOR_{j in F} P_j != 0.  The Z distance d_Z is the smallest size of an accepted harmful set.
 *
 * For w = 1, 2, ..., WMAX (WMAX <= 8) the program counts, exactly and exhaustively, the accepted
 * fault sets of size w and the accepted harmful ones (A_w).  It stops at the first w with A_w > 0,
 * which is then d_Z exactly (every smaller size was excluded by the same exhaustive count), and
 * prints one witness.  If A_w = 0 for every w <= WMAX it prints the proven bound d_Z >= WMAX + 1.
 *
 * Completeness.  Fix w >= 2 and put a = ceil(w/2), b = floor(w/2).  A w-set F is accepted iff for
 * one (equivalently, every) split F = A u B into disjoint parts with |A| = a, |B| = b the
 * syndromes agree, S(A) = S(B).  The program stores every b-subset, sorted by syndrome, and then
 * meets every a-subset with the stored b-subsets of equal syndrome (for a = b the stored list is
 * joined with itself, each unordered pair once).  A disjoint pair (A, B) is the split of the
 * accepted w-set A u B; an overlapping pair is skipped (it is not a split of any w-set).  Every
 * accepted w-set therefore arises from each of its splits exactly once, that is
 *     C(w, a) times when a != b,   C(w, a) / 2 times when a = b (unordered pairs of a-sets),
 * and the raw counts are divided by that multiplicity; a remainder is an internal error.  To bound
 * memory the subsets are processed in BUCKETS passes by a hash of the syndrome; equal syndromes
 * share a bucket, so the split into passes loses nothing.
 *
 * Input file (whitespace separated): "n k r", then n lines "LABEL SYNDROME" in hexadecimal.  The
 * label is the k-bit output part (bit a = output a) and the syndrome the r-bit check part
 * (bit b = check b); 1 <= n <= 65535, 1 <= k <= 65536, 0 <= r <= 128.
 *
 * Usage: msd_mitm INPUT WMAX [BUCKETS]     (WMAX in 1..8, BUCKETS in 1..4096, default 1)
 * Build: cc -std=c11 -O2 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined \
 *            -fno-sanitize-recover=all -o msd_mitm msd_mitm.c
 * Output: one JSON line per weight, then a summary line.
 */
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint64_t hi;
    uint64_t lo;
    uint64_t idx; /* up to four 16-bit column indices, packed */
} entry_t;

static size_t n_cols;
static size_t k_out;
static size_t r_chk;
static size_t words;    /* uint64 words per label */
static uint64_t *lab;   /* n_cols * words */
static uint64_t *syn_hi;
static uint64_t *syn_lo;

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

static void *xrealloc(void *ptr, size_t count, size_t size) {
    if (count == 0) {
        count = 1;
    }
    if (size != 0 && count > SIZE_MAX / size) {
        die("allocation size overflow");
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
    n_cols = (size_t)parse_ll(t1, 1, 65535, "n");
    k_out = (size_t)parse_ll(t2, 1, 65536, "k");
    r_chk = (size_t)parse_ll(t3, 0, 128, "r");
    words = (k_out + 63) / 64;
    lab = xcalloc(n_cols * words, sizeof(uint64_t));
    syn_hi = xcalloc(n_cols, sizeof(uint64_t));
    syn_lo = xcalloc(n_cols, sizeof(uint64_t));
    for (size_t j = 0; j < n_cols; j++) {
        char *tl = next_token(&cur);
        char *ts = next_token(&cur);
        if (tl == NULL || ts == NULL) {
            die("truncated column list");
        }
        parse_hex(tl, &lab[j * words], words, k_out, "label");
        uint64_t s[2] = {0, 0};
        parse_hex(ts, s, 2, r_chk, "syndrome");
        syn_lo[j] = s[0];
        syn_hi[j] = s[1];
    }
    if (next_token(&cur) != NULL) {
        die("trailing data after the last column");
    }
    free(buf);
}

/* ---------------------------------------------------------------- subsets and buckets */

static size_t idx_get(uint64_t packed, size_t t) { return (size_t)((packed >> (16 * t)) & 0xFFFFu); }

static uint64_t bucket_of(uint64_t hi, uint64_t lo, uint64_t nb) {
    uint64_t h = lo * 0x9E3779B97F4A7C15ull ^ (hi + 0x632BE59BD9B4E019ull) * 0xC2B2AE3D27D4EB4Full;
    h ^= h >> 29;
    return nb == 1 ? 0 : h % nb;
}

static entry_t *list_a;
static size_t len_a;
static size_t cap_a;

static void push_a(uint64_t hi, uint64_t lo, uint64_t idx) {
    if (len_a == cap_a) {
        cap_a = cap_a ? 2 * cap_a : 1u << 16;
        list_a = xrealloc(list_a, cap_a, sizeof(entry_t));
    }
    list_a[len_a].hi = hi;
    list_a[len_a].lo = lo;
    list_a[len_a].idx = idx;
    len_a++;
}

static int cmp_entry(const void *x, const void *y) {
    const entry_t *a = x;
    const entry_t *b = y;
    if (a->hi != b->hi) {
        return a->hi < b->hi ? -1 : 1;
    }
    if (a->lo != b->lo) {
        return a->lo < b->lo ? -1 : 1;
    }
    return a->idx < b->idx ? -1 : (a->idx > b->idx ? 1 : 0);
}

/* Enumerate every m-subset (m in 1..4) i0 < i1 < ..; call back with its syndrome and packing. */
typedef void (*subset_fn)(uint64_t hi, uint64_t lo, uint64_t idx, void *ctx);

static void for_subsets(size_t m, subset_fn fn, void *ctx) {
    size_t n = n_cols;
    if (m == 1) {
        for (size_t i = 0; i < n; i++) {
            fn(syn_hi[i], syn_lo[i], (uint64_t)i, ctx);
        }
    } else if (m == 2) {
        for (size_t i = 0; i < n; i++) {
            for (size_t j = i + 1; j < n; j++) {
                fn(syn_hi[i] ^ syn_hi[j], syn_lo[i] ^ syn_lo[j], (uint64_t)i | (uint64_t)j << 16, ctx);
            }
        }
    } else if (m == 3) {
        for (size_t i = 0; i < n; i++) {
            for (size_t j = i + 1; j < n; j++) {
                uint64_t h2 = syn_hi[i] ^ syn_hi[j];
                uint64_t l2 = syn_lo[i] ^ syn_lo[j];
                uint64_t p2 = (uint64_t)i | (uint64_t)j << 16;
                for (size_t l = j + 1; l < n; l++) {
                    fn(h2 ^ syn_hi[l], l2 ^ syn_lo[l], p2 | (uint64_t)l << 32, ctx);
                }
            }
        }
    } else {
        for (size_t i = 0; i < n; i++) {
            for (size_t j = i + 1; j < n; j++) {
                uint64_t h2 = syn_hi[i] ^ syn_hi[j];
                uint64_t l2 = syn_lo[i] ^ syn_lo[j];
                uint64_t p2 = (uint64_t)i | (uint64_t)j << 16;
                for (size_t l = j + 1; l < n; l++) {
                    uint64_t h3 = h2 ^ syn_hi[l];
                    uint64_t l3 = l2 ^ syn_lo[l];
                    uint64_t p3 = p2 | (uint64_t)l << 32;
                    for (size_t o = l + 1; o < n; o++) {
                        fn(h3 ^ syn_hi[o], l3 ^ syn_lo[o], p3 | (uint64_t)o << 48, ctx);
                    }
                }
            }
        }
    }
}

typedef struct {
    uint64_t nb;
    uint64_t want;
} bucket_ctx;

static void collect_a(uint64_t hi, uint64_t lo, uint64_t idx, void *vctx) {
    bucket_ctx *c = vctx;
    if (bucket_of(hi, lo, c->nb) == c->want) {
        push_a(hi, lo, idx);
    }
}

/* ---------------------------------------------------------------- collisions */

static size_t cur_a;
static size_t cur_b;
static uint64_t raw_accepted;
static uint64_t raw_harmful;
static size_t witness[8];
static int have_witness;

static int disjoint_and_harm(uint64_t pa, uint64_t pb, int *harm) {
    size_t ia[4];
    size_t ib[4];
    for (size_t t = 0; t < cur_a; t++) {
        ia[t] = idx_get(pa, t);
    }
    for (size_t t = 0; t < cur_b; t++) {
        ib[t] = idx_get(pb, t);
    }
    for (size_t s = 0; s < cur_a; s++) {
        for (size_t t = 0; t < cur_b; t++) {
            if (ia[s] == ib[t]) {
                return 0;
            }
        }
    }
    int h = 0;
    for (size_t w = 0; w < words && !h; w++) {
        uint64_t acc = 0;
        for (size_t t = 0; t < cur_a; t++) {
            acc ^= lab[ia[t] * words + w];
        }
        for (size_t t = 0; t < cur_b; t++) {
            acc ^= lab[ib[t] * words + w];
        }
        if (acc != 0) {
            h = 1;
        }
    }
    *harm = h;
    if (h && !have_witness) {
        for (size_t t = 0; t < cur_a; t++) {
            witness[t] = ia[t];
        }
        for (size_t t = 0; t < cur_b; t++) {
            witness[cur_a + t] = ib[t];
        }
        have_witness = 1;
    }
    return 1;
}

static void record_pair(uint64_t pa, uint64_t pb) {
    int harm = 0;
    if (disjoint_and_harm(pa, pb, &harm)) {
        raw_accepted++;
        if (harm) {
            raw_harmful++;
        }
    }
}

typedef struct {
    uint64_t nb;
    uint64_t want;
} probe_ctx;

/* Open-addressing index over the groups of equal syndromes of the sorted list: slot -> 1 + start. */
static uint32_t *gtab;
static size_t gmask;

static uint64_t slot_hash(uint64_t hi, uint64_t lo) {
    uint64_t h = (lo ^ (hi * 0xD6E8FEB86659FD93ull)) * 0xA0761D6478BD642Full;
    h ^= h >> 32;
    return h;
}

static void build_index(void) {
    size_t groups = 0;
    for (size_t s = 0; s < len_a; s++) {
        if (s == 0 || list_a[s].hi != list_a[s - 1].hi || list_a[s].lo != list_a[s - 1].lo) {
            groups++;
        }
    }
    if (len_a >= (size_t)UINT32_MAX) {
        die("stored list too long for the index; use more buckets");
    }
    size_t size = 16;
    while (size < 2 * groups) {
        size <<= 1;
    }
    free(gtab);
    gtab = xcalloc(size, sizeof(uint32_t));
    gmask = size - 1;
    for (size_t s = 0; s < len_a; s++) {
        if (s == 0 || list_a[s].hi != list_a[s - 1].hi || list_a[s].lo != list_a[s - 1].lo) {
            size_t slot = (size_t)(slot_hash(list_a[s].hi, list_a[s].lo) & gmask);
            while (gtab[slot] != 0) {
                slot = (slot + 1) & gmask;
            }
            gtab[slot] = (uint32_t)(s + 1);
        }
    }
}

static void probe_b(uint64_t hi, uint64_t lo, uint64_t idx, void *vctx) {
    probe_ctx *c = vctx;
    if (c->nb != 1 && bucket_of(hi, lo, c->nb) != c->want) {
        return;
    }
    size_t slot = (size_t)(slot_hash(hi, lo) & gmask);
    while (gtab[slot] != 0) {
        size_t start = (size_t)gtab[slot] - 1;
        if (list_a[start].hi == hi && list_a[start].lo == lo) {
            for (size_t p = start; p < len_a && list_a[p].hi == hi && list_a[p].lo == lo; p++) {
                record_pair(list_a[p].idx, idx);
            }
            return;
        }
        slot = (slot + 1) & gmask;
    }
}

static uint64_t binom(uint64_t n, uint64_t m) {
    uint64_t r = 1;
    for (uint64_t t = 1; t <= m; t++) {
        r = r * (n - m + t) / t;
    }
    return r;
}

static void print_weight(size_t w, uint64_t accepted, uint64_t harmful) {
    printf("{\"n\": %zu, \"k\": %zu, \"r\": %zu, \"weight\": %zu, \"accepted\": %" PRIu64
           ", \"accepted_harmful\": %" PRIu64,
           n_cols, k_out, r_chk, w, accepted, harmful);
    if (harmful > 0) {
        printf(", \"d_Z\": %zu, \"witness\": [", w);
        for (size_t t = 0; t < w; t++) {
            printf("%s%zu", t ? ", " : "", witness[t]);
        }
        printf("]");
    }
    printf("}\n");
    fflush(stdout);
}

int main(int argc, char **argv) {
    if (argc != 3 && argc != 4) {
        fprintf(stderr, "usage: %s INPUT WMAX [BUCKETS]   (WMAX in 1..8, BUCKETS in 1..4096)\n", argv[0]);
        return 2;
    }
    size_t wmax = (size_t)parse_ll(argv[2], 1, 8, "WMAX");
    uint64_t nb = argc == 4 ? (uint64_t)parse_ll(argv[3], 1, 4096, "BUCKETS") : 1;
    read_input(argv[1]);

    for (size_t w = 1; w <= wmax; w++) {
        uint64_t accepted = 0;
        uint64_t harmful = 0;
        have_witness = 0;
        if (w == 1) {
            for (size_t j = 0; j < n_cols; j++) {
                if (syn_hi[j] == 0 && syn_lo[j] == 0) {
                    accepted++;
                    int nz = 0;
                    for (size_t q = 0; q < words; q++) {
                        nz |= lab[j * words + q] != 0;
                    }
                    if (nz) {
                        if (!have_witness) {
                            witness[0] = j;
                            have_witness = 1;
                        }
                        harmful++;
                    }
                }
            }
        } else {
            /* stored subsets have size cur_a = floor(w/2), probes have size cur_b = ceil(w/2) */
            cur_a = w / 2;
            cur_b = (w + 1) / 2;
            if (cur_b > n_cols) {
                print_weight(w, 0, 0);
                continue;
            }
            raw_accepted = 0;
            raw_harmful = 0;
            for (uint64_t bk = 0; bk < nb; bk++) {
                len_a = 0;
                bucket_ctx bc = {nb, bk};
                for_subsets(cur_a, collect_a, &bc);
                qsort(list_a, len_a, sizeof(entry_t), cmp_entry);
                if (cur_a == cur_b) {
                    size_t s = 0;
                    while (s < len_a) {
                        size_t e = s + 1;
                        while (e < len_a && list_a[e].hi == list_a[s].hi && list_a[e].lo == list_a[s].lo) {
                            e++;
                        }
                        for (size_t x = s; x < e; x++) {
                            for (size_t y = x + 1; y < e; y++) {
                                record_pair(list_a[x].idx, list_a[y].idx);
                            }
                        }
                        s = e;
                    }
                } else {
                    build_index();
                    probe_ctx pc = {nb, bk};
                    for_subsets(cur_b, probe_b, &pc);
                }
            }
            uint64_t mult = binom(w, cur_a);
            if (cur_a == cur_b) {
                mult /= 2;
            }
            if (raw_accepted % mult != 0 || raw_harmful % mult != 0) {
                die("internal: split count not divisible by the split multiplicity");
            }
            accepted = raw_accepted / mult;
            harmful = raw_harmful / mult;
        }
        print_weight(w, accepted, harmful);
        if (harmful > 0) {
            free(gtab);
            free(list_a);
            free(lab);
            free(syn_hi);
            free(syn_lo);
            return 0;
        }
    }
    printf("{\"n\": %zu, \"k\": %zu, \"r\": %zu, \"d_Z_lower_bound\": %zu}\n", n_cols, k_out, r_chk, wmax + 1);
    free(gtab);
    free(list_a);
    free(lab);
    free(syn_hi);
    free(syn_lo);
    return 0;
}
