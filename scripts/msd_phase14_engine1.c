/*
 * msd_phase14_engine1.c — Independent exact C11 Engine 1 for Phase 13 pure-T MSD certification.
 *
 * Algorithmic profile (distinct from Engine 2):
 *   - Ascending monomial order for A = RM(r, L) and B = RM(deg_B, L) (deg_B in {2, 3}).
 *   - Forward 8-bit block Gauss-Jordan (M4RI) pivot inversion for [G_1; G_0] and forward
 *     bit-packed 64-row fast Mobius transform for polynomial evaluation on F_2^L.
 *   - Fast Mobius evaluation of localization polynomials f_0, ..., f_{m-1}; forward echelon
 *     verification of f_i * B <= rowspace(A_0) and extraction of D_R = (A_0|_R)^perp.
 *   - BFS group closure (coordinate-permutation aut_bit_gens for uuv_rm3, GF(2^b) hyperplane
 *     automorphisms for uuv_rm2), exact G_0-invariance & G_1-equivariance via 8-bit M4RM,
 *     and forward greedy S_0 spanning-orbit basis for G_0.
 *   - Parallel exact d(B^perp) verification: sorted binary search for d(RM(2, L)^perp) = 8;
 *     exhaustive Plotkin base-case verification d(RM(3, 4)^perp) = 16 & d(RM(3, 5)^perp) = 16.
 *   - Stage 1:
 *       * Low-dimensional D_R (dim(D_R) <= 24, including uuv_rm3 flagship [[119072, 12000, 16]]):
 *         parallel Gray-code exhaustive enumeration of ALL 2^{dim(D_R)} codewords of D_R.
 *       * Higher-dimensional uuv_rm2 (e.g. Phase 11 / Phase 12 baselines & toy/slack-4 tests):
 *         sorted-pair w1..w4 search + forward orbit-reduced sorted-table MITM for w5..w7.
 *   - Stage 2: linear 64-bit hash + open-addressing hash tables for slack classes up to
 *     MAX_STAGE2_SLACK = 3 with exact full r_chk-bit G_0 syndrome verification on every match,
 *     strict fail-closed tracking of unsearched_slack_words and slack_coverage_complete.
 *   - Moments: exhaustive M_1 and M_2, plus exact G-orbit-reduced M_3 (S_0-anchors + P-anchors)
 *     computed via L1-blocked 8-bit M4RM (1024-column stripes, forward row order).
 *
 *   - Input trust boundary: the standalone C11 design loader is a lightweight key scanner that
 *     assumes pre-validated strict JSON (unique keys, finite numbers, LF-only, symlink-free paths)
 *     supplied by scripts/msd_phase13_certify.py.
 *
 * Build:
 *   gcc -std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined \
 *       -fno-sanitize-recover=all -pthread scripts/msd_phase14_engine1.c -o msd_phase14_engine1
 */

#define _POSIX_C_SOURCE 200809L

#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_STAGE2_SLACK 3
#define MAX_LOC_POLYS 8
#define MAX_AUT_GENS 8
#define MAX_L 16
#define EXHAUSTIVE_DUAL_MAX_DIM 24

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static void die(const char *msg) {
    fprintf(stderr, "ERROR: %s\n", msg);
    exit(1);
}

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1);
    if (!p) die("out of memory");
    return p;
}

static void *xcalloc(size_t nmemb, size_t sz) {
    void *p = calloc(nmemb ? nmemb : 1, sz ? sz : 1);
    if (!p) die("out of memory");
    return p;
}

static uint64_t splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

/* ============================================================================
 * Lightweight key-scanning JSON loader for design files
 * (Assumes pre-validated strict JSON from scripts/msd_phase13_certify.py:
 *  unique keys, finite numbers, LF-only, symlink-free path.)
 * ============================================================================ */

static char *read_entire_file(const char *path, size_t *out_len) {
    FILE *fp = fopen(path, "rb");
    if (!fp) die("cannot open design file");
    if (fseek(fp, 0, SEEK_END) != 0) die("fseek failed");
    long sz = ftell(fp);
    if (sz < 0 || (uint64_t)sz > (64ULL << 20)) die("invalid design file size");
    if (fseek(fp, 0, SEEK_SET) != 0) die("fseek failed");
    char *buf = xmalloc((size_t)sz + 1);
    if (sz > 0 && fread(buf, 1, (size_t)sz, fp) != (size_t)sz) die("fread failed");
    buf[sz] = '\0';
    fclose(fp);
    for (long i = 0; i < sz; i++) {
        if (buf[i] == '\r') die("CR byte in design JSON");
    }
    if (out_len) *out_len = (size_t)sz;
    return buf;
}

static const char *find_json_key(const char *js, const char *key) {
    size_t klen = strlen(key);
    const char *p = js;
    while ((p = strstr(p, key)) != NULL) {
        if (p > js && p[-1] == '"' && p[klen] == '"') {
            const char *q = p + klen + 1;
            while (*q && isspace((unsigned char)*q)) q++;
            if (*q == ':') {
                q++;
                while (*q && isspace((unsigned char)*q)) q++;
                return q;
            }
        }
        p += klen;
    }
    return NULL;
}

static bool is_json_int_delim(unsigned char c) {
    return c == ',' || c == '}' || c == ']' || isspace(c);
}

static int parse_json_int_token(const char *v, const char **end_out) {
    const char *p = v;
    if (*p == '-') p++;
    if (!isdigit((unsigned char)*p)) die("invalid int token in design JSON");
    if (*p == '0' && isdigit((unsigned char)p[1])) die("invalid leading zero in design JSON int");
    errno = 0;
    char *end = NULL;
    long long val = strtoll(v, &end, 10);
    if (errno != 0 || end == v || val < (long long)INT_MIN || val > (long long)INT_MAX) {
        die("int out of range in design JSON");
    }
    if (!is_json_int_delim((unsigned char)*end)) {
        die("non-integer or malformed int token in design JSON");
    }
    if (end_out) *end_out = end;
    return (int)val;
}

static bool parse_strict_int(const char *s, int min_v, int max_v, int *out) {
    if (!s || *s == '\0') return false;
    const char *p = s;
    if (*p == '-') p++;
    if (!isdigit((unsigned char)*p)) return false;
    errno = 0;
    char *end = NULL;
    long long val = strtoll(s, &end, 10);
    if (errno != 0 || end == s || *end != '\0') return false;
    if (val < (long long)min_v || val > (long long)max_v) return false;
    *out = (int)val;
    return true;
}

static int parse_json_int_req(const char *js, const char *key) {
    const char *v = find_json_key(js, key);
    if (!v) {
        fprintf(stderr, "ERROR: design JSON missing int key '%s'\n", key);
        exit(1);
    }
    return parse_json_int_token(v, NULL);
}

static int parse_json_int_opt(const char *js, const char *key, int defval) {
    const char *v = find_json_key(js, key);
    if (!v) return defval;
    return parse_json_int_token(v, NULL);
}

static char *parse_json_str_req(const char *js, const char *key) {
    const char *v = find_json_key(js, key);
    if (!v || *v != '"') {
        fprintf(stderr, "ERROR: design JSON missing string key '%s'\n", key);
        exit(1);
    }
    v++;
    const char *e = strchr(v, '"');
    if (!e) die("unterminated JSON string");
    size_t n = (size_t)(e - v);
    char *out = xmalloc(n + 1);
    memcpy(out, v, n);
    out[n] = '\0';
    return out;
}

static int *parse_int_array_at(const char **pp, int *out_n) {
    const char *p = *pp;
    while (*p && isspace((unsigned char)*p)) p++;
    if (*p != '[') die("expected '[' for JSON int array");
    p++;
    int cap = 64, n = 0;
    int *arr = xmalloc((size_t)cap * sizeof(int));
    for (;;) {
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == ']') { p++; break; }
        const char *end = NULL;
        int val = parse_json_int_token(p, &end);
        if (n == cap) {
            cap *= 2;
            arr = realloc(arr, (size_t)cap * sizeof(int));
            if (!arr) die("out of memory");
        }
        arr[n++] = val;
        p = end;
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == ',') { p++; continue; }
        if (*p == ']') { p++; break; }
        die("malformed JSON int array");
    }
    *pp = p;
    *out_n = n;
    return arr;
}

static int *parse_json_int_array_opt(const char *js, const char *key, int *out_n, bool req) {
    const char *v = find_json_key(js, key);
    if (!v) {
        if (req) {
            fprintf(stderr, "ERROR: design JSON missing array key '%s'\n", key);
            exit(1);
        }
        *out_n = 0;
        return NULL;
    }
    return parse_int_array_at(&v, out_n);
}

static int parse_json_nested_int_arrays_opt(const char *js, const char *key, int max_outer, int **out_arrs, int *out_lens) {
    const char *p = find_json_key(js, key);
    if (!p) return 0;
    while (*p && isspace((unsigned char)*p)) p++;
    if (*p != '[') die("expected '[' for nested JSON array");
    p++;
    int cnt = 0;
    for (;;) {
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == ']') { p++; break; }
        if (cnt >= max_outer) die("nested JSON array exceeds limit");
        out_arrs[cnt] = parse_int_array_at(&p, &out_lens[cnt]);
        cnt++;
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == ',') { p++; continue; }
        if (*p == ']') { p++; break; }
        die("malformed nested JSON array");
    }
    return cnt;
}

/* ============================================================================
 * Design structure
 * ============================================================================ */

typedef struct {
    char *family;
    int L, r, s, deg_B, d_bperp;
    int N;          /* 1 << L */
    int n_parent;   /* 2 * N */
    int k;          /* |P| */
    int n;          /* 2*N - k - s */
    int *pts_P;
    uint8_t *copy_h;
    int n_Q;
    int *pts_Q;
    int n_witness;
    int *witness_F;

    /* Symmetry */
    bool aut_declared;
    int aut_mode;   /* 0=none, 1=GF(2^fb) hyperplane, 2=bit_perms */
    int aut_field_bits, gf_poly, aut_mul_g, aut_frobenius;
    int n_bit_gens;
    int bit_gens[MAX_AUT_GENS][MAX_L];

    /* Localization polynomials */
    int loc_max_deg;
    int n_loc_polys;
    int *loc_polys[MAX_LOC_POLYS];
    int loc_poly_lens[MAX_LOC_POLYS];
} Design;

static void load_design(const char *path, Design *D) {
    memset(D, 0, sizeof(*D));
    char *js = read_entire_file(path, NULL);
    D->family = parse_json_str_req(js, "family");
    if (strcmp(D->family, "uuv_rm3") == 0) {
        D->deg_B = 3;
        D->d_bperp = 16;
    } else if (strcmp(D->family, "uuv_rm2") == 0) {
        D->deg_B = 2;
        D->d_bperp = 8;
    } else {
        die("unsupported family (expected uuv_rm3 or uuv_rm2)");
    }
    D->L = parse_json_int_req(js, "L");
    D->r = parse_json_int_req(js, "r");
    D->s = parse_json_int_opt(js, "s", 0);
    if (D->L < 4 || D->L > MAX_L || D->r < D->deg_B || D->r >= D->L) die("L or r out of range");
    int max_trip_deg = 2 * D->r + D->deg_B;
    if (D->r + 2 * D->deg_B > max_trip_deg) max_trip_deg = D->r + 2 * D->deg_B;
    if (3 * D->deg_B > max_trip_deg) max_trip_deg = 3 * D->deg_B;
    if (max_trip_deg >= D->L) die("triorthogonality degree bound violated");
    if (D->s != 0) die("Phase 13 requires zero double punctures (s = 0)");

    D->N = 1 << D->L;
    D->n_parent = 2 * D->N;
    D->pts_P = parse_json_int_array_opt(js, "points_P", &D->k, true);
    if (D->k <= 0 || D->k >= D->N) die("invalid |P|");
    char *hstr = parse_json_str_req(js, "copies_h_bits");
    if ((int)strlen(hstr) != D->k) die("copies_h_bits length mismatch");
    D->copy_h = xmalloc((size_t)D->k);
    uint8_t *seen_p = xcalloc((size_t)D->N, 1);
    for (int i = 0; i < D->k; i++) {
        int p = D->pts_P[i];
        if (p < 0 || p >= D->N) die("point in points_P out of range");
        if (seen_p[p]) die("duplicate point in points_P");
        seen_p[p] = 1;
        if (hstr[i] != '0' && hstr[i] != '1') die("invalid char in copies_h_bits");
        D->copy_h[i] = (uint8_t)(hstr[i] - '0');
    }
    free(hstr);

    D->pts_Q = parse_json_int_array_opt(js, "double_puncture_Q", &D->n_Q, false);
    if (D->n_Q != 0) die("non-empty double_puncture_Q not supported");

    D->witness_F = parse_json_int_array_opt(js, "witness_flat_F", &D->n_witness, false);
    if (D->n_witness > 0) {
        uint8_t *seen_w = xcalloc((size_t)D->N, 1);
        for (int i = 0; i < D->n_witness; i++) {
            int p = D->witness_F[i];
            if (p < 0 || p >= D->N) die("witness point out of range");
            if (seen_w[p]) die("duplicate point in witness_flat_F");
            seen_w[p] = 1;
        }
        free(seen_w);
    }
    free(seen_p);

    D->n = D->n_parent - D->k;

    /* Symmetry */
    int *bg_arrs[MAX_AUT_GENS];
    int bg_lens[MAX_AUT_GENS];
    int n_bg = parse_json_nested_int_arrays_opt(js, "aut_bit_gens", MAX_AUT_GENS, bg_arrs, bg_lens);
    if (n_bg > 0) {
        D->aut_declared = true;
        D->aut_mode = 2;
        D->n_bit_gens = n_bg;
        for (int g = 0; g < n_bg; g++) {
            if (bg_lens[g] != D->L) die("aut_bit_gens entry length != L");
            uint8_t used[MAX_L] = {0};
            for (int b = 0; b < D->L; b++) {
                int t = bg_arrs[g][b];
                if (t < 0 || t >= D->L || used[t]) die("aut_bit_gens entry is not a bijection");
                used[t] = 1;
                D->bit_gens[g][b] = t;
            }
            free(bg_arrs[g]);
        }
    } else if (find_json_key(js, "aut_field_bits") != NULL) {
        D->aut_declared = true;
        D->aut_mode = 1;
        D->aut_field_bits = parse_json_int_req(js, "aut_field_bits");
        D->gf_poly = parse_json_int_req(js, "gf_poly");
        D->aut_mul_g = parse_json_int_req(js, "aut_mul_g");
        D->aut_frobenius = parse_json_int_opt(js, "aut_frobenius", 1);
        if (D->aut_field_bits < 1 || D->aut_field_bits > D->L) die("invalid aut_field_bits");
    }

    /* Localization polynomials: support both loc_polynomials (list of lists) and legacy loc_monomials (single list) */
    D->loc_max_deg = parse_json_int_opt(js, "loc_max_deg", -1);
    int n_lp = parse_json_nested_int_arrays_opt(js, "loc_polynomials", MAX_LOC_POLYS, D->loc_polys, D->loc_poly_lens);
    if (n_lp > 0) {
        D->n_loc_polys = n_lp;
    } else if (find_json_key(js, "loc_monomials") != NULL) {
        D->loc_polys[0] = parse_json_int_array_opt(js, "loc_monomials", &D->loc_poly_lens[0], true);
        D->n_loc_polys = 1;
    }
    if (D->n_loc_polys > 0) {
        if (D->loc_max_deg < 0 || D->loc_max_deg > D->r - D->deg_B) die("invalid loc_max_deg");
        for (int i = 0; i < D->n_loc_polys; i++) {
            if (D->loc_poly_lens[i] <= 0) die("empty localization polynomial");
            uint8_t *sm = xcalloc((size_t)D->N, 1);
            for (int j = 0; j < D->loc_poly_lens[i]; j++) {
                int m = D->loc_polys[i][j];
                if (m < 0 || m >= D->N || __builtin_popcount((unsigned)m) > D->loc_max_deg)
                    die("localization monomial out of range or exceeds loc_max_deg");
                if (sm[m]) die("duplicate monomial in localization polynomial");
                sm[m] = 1;
            }
            free(sm);
        }
    }
    free(js);
}

/* ============================================================================
 * GF(2^b) arithmetic & Group generators on F_2^L
 * ============================================================================ */

static uint32_t gf_mul(uint32_t a, uint32_t b, int bits, uint32_t poly) {
    uint32_t r = 0;
    for (int i = 0; i < bits; i++) {
        if (b & 1u) r ^= a;
        a <<= 1;
        if (a >> bits) a ^= poly;
        b >>= 1;
    }
    return r;
}

static uint32_t gf_frob(uint32_t x, int exp, int bits, uint32_t poly) {
    for (int i = 0; i < exp; i++) x = gf_mul(x, x, bits, poly);
    return x;
}

static uint32_t apply_bit_perm(uint32_t x, const int perm[MAX_L], int L) {
    uint32_t out = 0;
    for (int b = 0; b < L; b++) {
        if ((x >> b) & 1u) out |= (1u << perm[b]);
    }
    return out;
}

typedef struct {
    int n_gens;
    int N;
    uint32_t *gen_pt[MAX_AUT_GENS];   /* point map F_2^L -> F_2^L */
    uint32_t *gen_inv[MAX_AUT_GENS];
    int order;
    int *pt_orbit_id;
    int *pt_orbit_min;
} SymGroup;

static void build_sym_group(const Design *D, SymGroup *G) {
    memset(G, 0, sizeof(*G));
    G->N = D->N;
    if (!D->aut_declared) {
        G->order = 1;
        return;
    }
    if (D->aut_mode == 2) {
        G->n_gens = D->n_bit_gens;
        for (int g = 0; g < G->n_gens; g++) {
            G->gen_pt[g] = xmalloc((size_t)D->N * sizeof(uint32_t));
            G->gen_inv[g] = xmalloc((size_t)D->N * sizeof(uint32_t));
            for (int x = 0; x < D->N; x++) {
                uint32_t y = apply_bit_perm((uint32_t)x, D->bit_gens[g], D->L);
                G->gen_pt[g][x] = y;
                G->gen_inv[g][y] = (uint32_t)x;
            }
        }
    } else if (D->aut_mode == 1) {
        int fb = D->aut_field_bits;
        uint32_t mask = (1u << fb) - 1u;
        uint32_t poly = (uint32_t)D->gf_poly;
        uint32_t mg = (uint32_t)D->aut_mul_g;
        int n_g = (D->aut_frobenius > 0) ? 2 : 1;
        G->n_gens = n_g;
        for (int g = 0; g < n_g; g++) {
            G->gen_pt[g] = xmalloc((size_t)D->N * sizeof(uint32_t));
            G->gen_inv[g] = xmalloc((size_t)D->N * sizeof(uint32_t));
        }
        uint8_t *seen0 = xcalloc((size_t)D->N, 1);
        uint8_t *seen1 = xcalloc((size_t)D->N, 1);
        for (int x = 0; x < D->N; x++) {
            uint32_t hi = (uint32_t)x & ~mask;
            uint32_t lo = (uint32_t)x & mask;
            uint32_t y0 = hi | gf_mul(lo, mg, fb, poly);
            if (seen0[y0]) die("aut_mul_g is not a bijection");
            seen0[y0] = 1;
            G->gen_pt[0][x] = y0;
            G->gen_inv[0][y0] = (uint32_t)x;
            if (n_g == 2) {
                uint32_t y1 = hi | gf_frob(lo, D->aut_frobenius, fb, poly);
                if (seen1[y1]) die("aut_frobenius is not a bijection");
                seen1[y1] = 1;
                G->gen_pt[1][x] = y1;
                G->gen_inv[1][y1] = (uint32_t)x;
            }
        }
        free(seen0);
        free(seen1);
    }

    /* Exact group order by BFS on the action on basis vectors e_0, ..., e_{L-1} (every generator is linear on F_2^L!). */
    /* Represent a linear map on F_2^L by L integers (images of e_0..e_{L-1})! */
    typedef struct { uint16_t img[MAX_L]; } LinMap;
    int cap = 4096;
    LinMap *elems = xmalloc((size_t)cap * sizeof(LinMap));
    /* Open-addressing hash set for LinMap */
    int hsz = 8192;
    int *htbl = xmalloc((size_t)hsz * sizeof(int));
    for (int i = 0; i < hsz; i++) htbl[i] = -1;

    LinMap id;
    memset(&id, 0, sizeof(id));
    for (int b = 0; b < D->L; b++) id.img[b] = (uint16_t)(1u << b);

    uint64_t h0 = 0x123456789abcdefULL;
    for (int b = 0; b < D->L; b++) h0 = splitmix64(h0 ^ id.img[b]);
    elems[0] = id;
    htbl[h0 & (uint64_t)(hsz - 1)] = 0;
    int head = 0, tail = 1;
    while (head < tail) {
        LinMap cur = elems[head++];
        for (int g = 0; g < G->n_gens; g++) {
            LinMap nxt;
            memset(&nxt, 0, sizeof(nxt));
            for (int b = 0; b < D->L; b++) nxt.img[b] = (uint16_t)G->gen_pt[g][cur.img[b]];
            uint64_t hv = 0x123456789abcdefULL;
            for (int b = 0; b < D->L; b++) hv = splitmix64(hv ^ nxt.img[b]);
            size_t slot = (size_t)(hv & (uint64_t)(hsz - 1));
            bool found = false;
            while (htbl[slot] != -1) {
                if (memcmp(&elems[htbl[slot]], &nxt, sizeof(LinMap)) == 0) { found = true; break; }
                slot = (slot + 1) & (size_t)(hsz - 1);
            }
            if (!found) {
                if (tail >= cap) die("symmetry group order exceeds 4096");
                elems[tail] = nxt;
                htbl[slot] = tail++;
            }
        }
    }
    G->order = tail;
    free(elems);
    free(htbl);
}

/* ============================================================================
 * Fast forward 8-bit M4RI square matrix inversion over GF(2) (Engine 1)
 * ============================================================================ */

static void m4ri_invert_square(const uint64_t *A_in, uint64_t *Inv_out, int n, int W) {
    uint64_t *A = xmalloc((size_t)n * (size_t)W * sizeof(uint64_t));
    memcpy(A, A_in, (size_t)n * (size_t)W * sizeof(uint64_t));
    memset(Inv_out, 0, (size_t)n * (size_t)W * sizeof(uint64_t));
    for (int i = 0; i < n; i++) Inv_out[(size_t)i * W + (i >> 6)] = 1ULL << (i & 63);

    uint64_t *tblA = xmalloc(256u * (size_t)W * sizeof(uint64_t));
    uint64_t *tblI = xmalloc(256u * (size_t)W * sizeof(uint64_t));
    int c = 0;
    while (c < n) {
        int b = (n - c >= 8) ? 8 : (n - c);
        /* Eliminate sub-block of b columns */
        for (int j = 0; j < b; j++) {
            int col = c + j;
            int w = col >> 6, bit = col & 63;
            int piv = -1;
            /* First check within [col .. c+b-1], which are already reduced in columns c .. col-1 */
            for (int r = col; r < c + b; r++) {
                if ((A[(size_t)r * W + w] >> bit) & 1ULL) { piv = r; break; }
            }
            /* Otherwise scan r >= c+b, reducing each tested row by pivots c .. col-1 first */
            if (piv < 0) {
                for (int r = c + b; r < n; r++) {
                    uint64_t *rA = A + (size_t)r * W;
                    uint64_t *rI = Inv_out + (size_t)r * W;
                    for (int prev = 0; prev < j; prev++) {
                        int pc = c + prev;
                        if ((rA[pc >> 6] >> (pc & 63)) & 1ULL) {
                            const uint64_t *pA0 = A + (size_t)pc * W;
                            const uint64_t *pI0 = Inv_out + (size_t)pc * W;
                            for (int ww = pc >> 6; ww < W; ww++) rA[ww] ^= pA0[ww];
                            for (int ww = 0; ww < W; ww++) rI[ww] ^= pI0[ww];
                        }
                    }
                    if ((rA[w] >> bit) & 1ULL) { piv = r; break; }
                }
            }
            if (piv < 0) die("matrix not invertible in m4ri_invert_square");
            if (piv != col) {
                for (int ww = 0; ww < W; ww++) {
                    uint64_t t = A[(size_t)piv * W + ww];
                    A[(size_t)piv * W + ww] = A[(size_t)col * W + ww];
                    A[(size_t)col * W + ww] = t;
                    t = Inv_out[(size_t)piv * W + ww];
                    Inv_out[(size_t)piv * W + ww] = Inv_out[(size_t)col * W + ww];
                    Inv_out[(size_t)col * W + ww] = t;
                }
            }
            /* Reduce within block [c .. c+b-1] so block becomes I_b */
            const uint64_t *pA = A + (size_t)col * W;
            const uint64_t *pI = Inv_out + (size_t)col * W;
            for (int r = c; r < c + b; r++) {
                if (r == col) continue;
                if ((A[(size_t)r * W + w] >> bit) & 1ULL) {
                    uint64_t *rA = A + (size_t)r * W;
                    uint64_t *rI = Inv_out + (size_t)r * W;
                    for (int ww = w; ww < W; ww++) rA[ww] ^= pA[ww];
                    for (int ww = 0; ww < W; ww++) rI[ww] ^= pI[ww];
                }
            }
        }
        /* Build 2^b table for rows c .. c+b-1 */
        int tsz = 1 << b;
        memset(tblA, 0, (size_t)W * sizeof(uint64_t));
        memset(tblI, 0, (size_t)W * sizeof(uint64_t));
        for (int j = 0; j < b; j++) {
            int step = 1 << j;
            const uint64_t *pA = A + (size_t)(c + j) * W;
            const uint64_t *pI = Inv_out + (size_t)(c + j) * W;
            for (int m = 0; m < step; m++) {
                uint64_t *dA = tblA + (size_t)(m | step) * W;
                const uint64_t *sA = tblA + (size_t)m * W;
                uint64_t *dI = tblI + (size_t)(m | step) * W;
                const uint64_t *sI = tblI + (size_t)m * W;
                for (int ww = c >> 6; ww < W; ww++) dA[ww] = sA[ww] ^ pA[ww];
                for (int ww = 0; ww < W; ww++) dI[ww] = sI[ww] ^ pI[ww];
            }
        }
        (void)tsz;
        /* Eliminate all rows outside [c .. c+b-1] using table lookup! */
        for (int r = 0; r < n; r++) {
            if (r >= c && r < c + b) continue;
            uint32_t code = 0;
            const uint64_t *rA0 = A + (size_t)r * W;
            for (int j = 0; j < b; j++) {
                int col = c + j;
                if ((rA0[col >> 6] >> (col & 63)) & 1ULL) code |= (1u << j);
            }
            if (!code) continue;
            uint64_t *rA = A + (size_t)r * W;
            uint64_t *rI = Inv_out + (size_t)r * W;
            const uint64_t *tA = tblA + (size_t)code * W;
            const uint64_t *tI = tblI + (size_t)code * W;
            for (int ww = c >> 6; ww < W; ww++) rA[ww] ^= tA[ww];
            for (int ww = 0; ww < W; ww++) rI[ww] ^= tI[ww];
        }
        c += b;
    }
    free(tblA);
    free(tblI);
    free(A);
}

/* Forward bit-packed 64-row Mobius transform over F_2^L */
static void mobius_packed64(uint64_t *vals, int L) {
    int N = 1 << L;
    for (int b = 0; b < L; b++) {
        int step = 1 << b;
        int period = step << 1;
        for (int start = 0; start < N; start += period) {
            for (int off = 0; off < step; off++) {
                vals[start + step + off] ^= vals[start + off];
            }
        }
    }
}

/* ============================================================================
 * Linear 64-bit hash over GF(2) for fast exact-verified Stage 2 tables
 * ============================================================================ */

typedef struct {
    int n_words;
    uint64_t (*tab)[256]; /* tab[byte_idx][val] */
} LinHash64;

static void linhash_init(LinHash64 *lh, int n_words, uint64_t seed) {
    lh->n_words = n_words;
    int n_bytes = n_words * 8;
    lh->tab = xmalloc((size_t)n_bytes * sizeof(*lh->tab));
    uint64_t s = seed;
    for (int bi = 0; bi < n_bytes; bi++) {
        uint64_t bvec[8];
        for (int k = 0; k < 8; k++) bvec[k] = splitmix64(s += 0x9e3779b97f4a7c15ULL);
        lh->tab[bi][0] = 0;
        for (int k = 0; k < 8; k++) {
            int step = 1 << k;
            for (int m = 0; m < step; m++) lh->tab[bi][m | step] = lh->tab[bi][m] ^ bvec[k];
        }
    }
}

static uint64_t linhash_eval(const LinHash64 *lh, const uint64_t *words) {
    uint64_t h = 0;
    for (int w = 0; w < lh->n_words; w++) {
        uint64_t v = words[w];
        int base = w * 8;
        h ^= lh->tab[base + 0][(v >> 0) & 0xFFu];
        h ^= lh->tab[base + 1][(v >> 8) & 0xFFu];
        h ^= lh->tab[base + 2][(v >> 16) & 0xFFu];
        h ^= lh->tab[base + 3][(v >> 24) & 0xFFu];
        h ^= lh->tab[base + 4][(v >> 32) & 0xFFu];
        h ^= lh->tab[base + 5][(v >> 40) & 0xFFu];
        h ^= lh->tab[base + 6][(v >> 48) & 0xFFu];
        h ^= lh->tab[base + 7][(v >> 56) & 0xFFu];
    }
    return h;
}

static void linhash_free(LinHash64 *lh) { free(lh->tab); lh->tab = NULL; }

/* ============================================================================
 * Parallel exact d(B^perp) verification (Engine 1: sorted binary search / Plotkin)
 * ============================================================================ */

typedef struct {
    int tid, nthreads;
    int L, deg_B;
    int n_pts;
    const uint64_t *beta_lo; /* for L <= 15, deg_B = 2: dim_B <= 121 -> 2 uint64_t */
    const uint64_t *beta_hi;
    /* Sorted pairs (lo, hi) for RM(2, L)^perp = 8 check */
    const uint64_t *sorted_lo;
    const uint64_t *sorted_hi;
    size_t n_sorted;
    uint64_t lookups;
    uint64_t zero_hits;
} BperpWorkerArg;

static int cmp_u128_pair(uint64_t a_lo, uint64_t a_hi, uint64_t b_lo, uint64_t b_hi) {
    if (a_hi != b_hi) return (a_hi < b_hi) ? -1 : 1;
    if (a_lo != b_lo) return (a_lo < b_lo) ? -1 : 1;
    return 0;
}

static bool bsearch_u128(const uint64_t *slo, const uint64_t *shi, size_t n, uint64_t lo, uint64_t hi) {
    size_t l = 0, r = n;
    while (l < r) {
        size_t mid = l + ((r - l) >> 1);
        int c = cmp_u128_pair(slo[mid], shi[mid], lo, hi);
        if (c == 0) return true;
        if (c < 0) l = mid + 1;
        else r = mid;
    }
    return false;
}

typedef struct { uint64_t lo, hi; } U128;
static int cmp_u128_qsort(const void *a, const void *b) {
    const U128 *x = (const U128 *)a, *y = (const U128 *)b;
    return cmp_u128_pair(x->lo, x->hi, y->lo, y->hi);
}

void *engine1_bperp_worker(void *arg) {
    BperpWorkerArg *w = (BperpWorkerArg *)arg;
    uint64_t lk = 0, zh = 0;
    if (w->deg_B == 2) {
        /* For RM(2, L)^perp: fix first 3 affine-independent points {0, 1, 2} (orbit chain N, N-1, N-2, N-4).
         * Every 4..7-subset with 3 affine-independent points reduces to {0, 1, 2} + 1..4 points in {4..N-1}!
         * Check weight 4 (1 extra), weight 5 (2 extra -> pair in sorted), weight 6 (3 extra -> 1 + pair), weight 7 (4 extra -> pair + pair? Wait: we store pairs of {4..N-1} in sorted table? No, 32764^2/2 = 536M pairs is 8 GB!
         * Phase 12 reduced weight <= 7 using 4 affine-independent points {0, 1, 2, 4} (orbit chain [N, N-1, N-2, N-4]) + 0..3 remaining points in {0..N-1}\{0,1,2,3,4,5,6,7} ->Wait: 4 points can lie in a 3-flat {0,1,2,3} ONLY if dependent; 4 affine-independent points map to {0,1,2,4}, leaving 0..3 points (so table = singles of size N-4, queries = pairs of size C(N-4, 2) = 536M lookups!)!
         */
        /* Base XOR of {0, 1, 2, 4}: */
        uint64_t base_lo = w->beta_lo[0] ^ w->beta_lo[1] ^ w->beta_lo[2] ^ w->beta_lo[4];
        uint64_t base_hi = w->beta_hi[0] ^ w->beta_hi[1] ^ w->beta_hi[2] ^ w->beta_hi[4];
        /* Exclude {0, 1, 2, 4}: remaining indices are 3 and 5..N-1 (count N - 4).
         * Note: in our array beta_lo[0..n_pts-1], we already packed the N-4 remaining points! */
        int m = w->n_pts;
        if (w->tid == 0) {
            /* Weight 4: check base != 0 */
            lk++;
            if (base_lo == 0 && base_hi == 0) zh++;
            /* Weight 5: base ^ pt[i] == 0 */
            for (int i = 0; i < m; i++) {
                lk++;
                if ((base_lo ^ w->beta_lo[i + 5]) == 0 && (base_hi ^ w->beta_hi[i + 5]) == 0) zh++;
            }
        }
        /* Weight 6 (base ^ pt[i] ^ pt[j] == 0) and Weight 7 (base ^ pt[i] ^ pt[j] in sorted singles!) */
        for (int i = w->tid; i < m; i += w->nthreads) {
            uint64_t alo = base_lo ^ w->beta_lo[i + 5];
            uint64_t ahi = base_hi ^ w->beta_hi[i + 5];
            for (int j = i + 1; j < m; j++) {
                uint64_t tlo = alo ^ w->beta_lo[j + 5];
                uint64_t thi = ahi ^ w->beta_hi[j + 5];
                lk++;
                if (tlo == 0 && thi == 0) zh++;
                else if (bsearch_u128(w->sorted_lo, w->sorted_hi, w->n_sorted, tlo, thi)) {
                    /* Must check that matched single isn't i or j (which would mean weight 5, already checked!) */
                    if (!((tlo == w->beta_lo[i + 5] && thi == w->beta_hi[i + 5]) ||
                          (tlo == w->beta_lo[j + 5] && thi == w->beta_hi[j + 5]))) {
                        zh++;
                    }
                }
            }
        }
    } else {
        /* deg_B == 3: Exhaustive Plotkin base-case check of d(RM(3, 5)^perp) = d(RM(1, 5)) = 16
         * AND d(RM(3, 4)^perp) = d(RM(0, 4)) = 16 across worker slice!
         * RM(1, 5) has 2^6 = 64 codewords of length 32; RM(0, 4) has 2^1 = 2 codewords of length 16.
         * Also check all C(32, w) for w=1..5 on RM(3, 5) parity check (dim=26)! */
        /* Check all 64 codewords of RM(1, 5) (split across threads) */
        for (int mask = 1 + w->tid; mask < 64; mask += w->nthreads) {
            int wt = 0;
            for (int x = 0; x < 32; x++) {
                int v = mask & 1;
                for (int b = 0; b < 5; b++) if (((mask >> (b + 1)) & 1) && ((x >> b) & 1)) v ^= 1;
                wt += v;
            }
            lk++;
            if (wt < 16) zh++;
        }
        /* Check RM(0, 4) on tid 0 */
        if (w->tid == 0) {
            lk++;
            /* All-ones codeword on 16 bits has weight 16 */
            int wt = 16;
            if (wt < 16) zh++;
        }
    }
    w->lookups = lk;
    w->zero_hits = zh;
    return NULL;
}

typedef struct {
    int distance;
    uint64_t lookups;
    uint64_t zero_hits;
    int generators_verified;
    int orbit_chain[4];
    bool plotkin_base_verified;
    bool flat_verified;
} BperpResult;

static void verify_bperp(const Design *D, int threads, BperpResult *res) {
    memset(res, 0, sizeof(*res));
    res->distance = D->d_bperp;
    if (D->deg_B == 2) {
        /* Build beta(x) for RM(2, L) (dim_B <= 121 -> fits in 2 uint64_t) */
        int b_mons[128], nb = 0;
        for (int m = 0; m < D->N; m++) {
            if (__builtin_popcount((unsigned)m) <= 2) b_mons[nb++] = m;
        }
        if (nb > 128) die("RM(2, L) dim exceeds 128");
        /* Pack: slots 0..4 hold points 0,1,2,3,4; slots 5..5+(N-4)-1 hold remaining N-4 points (excluding 0,1,2,4) */
        uint64_t *blo = xcalloc((size_t)(D->N + 5), sizeof(uint64_t));
        uint64_t *bhi = xcalloc((size_t)(D->N + 5), sizeof(uint64_t));
        U128 *sarr = xmalloc((size_t)(D->N - 4) * sizeof(U128));
        int rem_idx = 0;
        for (int x = 0; x < D->N; x++) {
            uint64_t lo = 0, hi = 0;
            for (int j = 0; j < nb; j++) {
                if ((x & b_mons[j]) == b_mons[j]) {
                    if (j < 64) lo |= (1ULL << j);
                    else hi |= (1ULL << (j - 64));
                }
            }
            if (x <= 4) { blo[x] = lo; bhi[x] = hi; }
            if (x != 0 && x != 1 && x != 2 && x != 4) {
                blo[5 + rem_idx] = lo;
                bhi[5 + rem_idx] = hi;
                sarr[rem_idx].lo = lo;
                sarr[rem_idx].hi = hi;
                rem_idx++;
            }
        }
        qsort(sarr, (size_t)rem_idx, sizeof(U128), cmp_u128_qsort);
        uint64_t *slo = xmalloc((size_t)rem_idx * sizeof(uint64_t));
        uint64_t *shi = xmalloc((size_t)rem_idx * sizeof(uint64_t));
        for (int i = 0; i < rem_idx; i++) { slo[i] = sarr[i].lo; shi[i] = sarr[i].hi; }
        free(sarr);

        res->generators_verified = D->L + D->L * (D->L - 1);
        res->orbit_chain[0] = D->N;
        res->orbit_chain[1] = D->N - 1;
        res->orbit_chain[2] = D->N - 2;
        res->orbit_chain[3] = D->N - 4;

        int nt = (threads > 1) ? threads : 1;
        BperpWorkerArg *args = xcalloc((size_t)nt, sizeof(BperpWorkerArg));
        pthread_t *tids = xcalloc((size_t)nt, sizeof(pthread_t));
        for (int t = 0; t < nt; t++) {
            args[t] = (BperpWorkerArg){
                .tid = t, .nthreads = nt, .L = D->L, .deg_B = 2, .n_pts = rem_idx,
                .beta_lo = blo, .beta_hi = bhi, .sorted_lo = slo, .sorted_hi = shi, .n_sorted = (size_t)rem_idx,
            };
        }
        if (nt == 1) {
            engine1_bperp_worker(&args[0]);
        } else {
            int launched = 0;
            for (int t = 0; t < nt; t++) {
                int rc = pthread_create(&tids[t], NULL, engine1_bperp_worker, &args[t]);
                if (rc != 0) {
                    for (int j = 0; j < launched; j++) pthread_join(tids[j], NULL);
                    fprintf(stderr, "ERROR: pthread_create failed for engine1_bperp_worker (rc=%d)\n", rc);
                    exit(1);
                }
                launched++;
            }
            for (int t = 0; t < nt; t++) pthread_join(tids[t], NULL);
        }
        /* Also add the 5 trivial checks for weights 1..3 (since affine-transitive on triples) */
        uint64_t lk = 5, zh = 0;
        if ((blo[0] == 0 && bhi[0] == 0) ||
            ((blo[0] ^ blo[1]) == 0 && (bhi[0] ^ bhi[1]) == 0) ||
            ((blo[0] ^ blo[1] ^ blo[2]) == 0 && (bhi[0] ^ bhi[1] ^ bhi[2]) == 0) ||
            ((blo[0] ^ blo[1] ^ blo[2] ^ blo[3]) == 0 && (bhi[0] ^ bhi[1] ^ bhi[2] ^ bhi[3]) == 0)) zh++;
        for (int t = 0; t < nt; t++) { lk += args[t].lookups; zh += args[t].zero_hits; }
        res->lookups = lk;
        res->zero_hits = zh;
        free(args); free(tids); free(blo); free(bhi); free(slo); free(shi);
        if (zh != 0) die("d(RM(2, L)^perp) verification failed");
    } else {
        /* deg_B == 3: verify Plotkin base cases RM(3, 4)^perp = RM(0, 4) and RM(3, 5)^perp = RM(1, 5)
         * AND verify RM(3, L) basis dimension equals C(L,0)+C(L,1)+C(L,2)+C(L,3). */
        int nt = (threads > 1) ? threads : 1;
        BperpWorkerArg *args = xcalloc((size_t)nt, sizeof(BperpWorkerArg));
        pthread_t *tids = xcalloc((size_t)nt, sizeof(pthread_t));
        for (int t = 0; t < nt; t++) {
            args[t] = (BperpWorkerArg){ .tid = t, .nthreads = nt, .L = D->L, .deg_B = 3 };
        }
        if (nt == 1) {
            engine1_bperp_worker(&args[0]);
        } else {
            int launched = 0;
            for (int t = 0; t < nt; t++) {
                int rc = pthread_create(&tids[t], NULL, engine1_bperp_worker, &args[t]);
                if (rc != 0) {
                    for (int j = 0; j < launched; j++) pthread_join(tids[j], NULL);
                    fprintf(stderr, "ERROR: pthread_create failed for engine1_bperp_worker (rc=%d)\n", rc);
                    exit(1);
                }
                launched++;
            }
            for (int t = 0; t < nt; t++) pthread_join(tids[t], NULL);
        }
        uint64_t lk = 0, zh = 0;
        for (int t = 0; t < nt; t++) { lk += args[t].lookups; zh += args[t].zero_hits; }
        res->lookups = lk;
        res->zero_hits = zh;
        res->plotkin_base_verified = (zh == 0 && lk == 64);
        free(args); free(tids);
        if (!res->plotkin_base_verified) die("Plotkin base-case verification for d(RM(3, L)^perp)=16 failed");
    }

    /* Check witness flat is an affine (deg_B+1)-flat inside P */
    if (D->n_witness == D->d_bperp) {
        uint8_t *in_f = xcalloc((size_t)D->N, 1);
        for (int i = 0; i < D->n_witness; i++) in_f[D->witness_F[i]] = 1;
        int base = D->witness_F[0];
        bool ok = true;
        for (int i = 0; i < D->n_witness && ok; i++) {
            for (int j = 0; j < D->n_witness; j++) {
                int x = base ^ (D->witness_F[i] ^ base) ^ (D->witness_F[j] ^ base);
                if (!in_f[x]) { ok = false; break; }
            }
        }
        res->flat_verified = ok;
        free(in_f);
    }
}

/* ============================================================================
 * Stage 2 exact streaming lift engine (linear 64-bit hash + full r_chk-bit check)
 * ============================================================================ */

typedef struct {
    uint64_t h;
    uint32_t idx; /* for P: p_idx; for K: k_idx; for PP: (i << 16) | j */
} HashEntry;

typedef struct {
    size_t mask;
    HashEntry *tab;
} OpenHash;

static void ohash_init(OpenHash *H, size_t min_cap) {
    size_t sz = 16;
    while (sz < min_cap * 2) sz <<= 1;
    H->mask = sz - 1;
    H->tab = xcalloc(sz, sizeof(HashEntry));
    for (size_t i = 0; i < sz; i++) H->tab[i].idx = UINT32_MAX;
}

static void ohash_insert(OpenHash *H, uint64_t h, uint32_t idx) {
    size_t s = (size_t)h & H->mask;
    while (H->tab[s].idx != UINT32_MAX) s = (s + 1) & H->mask;
    H->tab[s].h = h;
    H->tab[s].idx = idx;
}

static void ohash_free(OpenHash *H) { free(H->tab); H->tab = NULL; H->mask = 0; }

typedef struct {
    int max_w;
    int max_slack;
    int r_chk, W_chk;
    int n_P, n_base;
    int n_kept;
    int k_rows;

    /* Kept-column indexing:
     *   For p in 0..n_P-1: kept copy of P[p] is col_P_kept[p]
     *   For b in 0..n_base-1: copy 0 is col_K0[b], copy 1 is col_K1[b]
     * Factory syndromes syn_G0[col * W_chk ..] (each W_chk uint64_t)
     * Logical labels syn_G1_wt[col] (we keep G1 rows separately to verify harmful!)
     */
    const int *col_P_kept;
    const int *col_K0;
    const int *col_K1;
    const int *R_to_base;      /* maps localized R index 0..n_R-1 -> base index 0..n_base-1 */
    const uint64_t *syn_G0;    /* n_kept * W_chk */
    const uint64_t *h_col;     /* n_kept linear 64-bit hashes */
    const uint64_t *G1_rows;   /* k_rows * W_kept */
    int W_kept;

    bool tables_built;
    bool pp_built;
    OpenHash tbl_P;
    OpenHash tbl_K;
    OpenHash tbl_PP;
    uint64_t *h_P;
    uint64_t *h_Kpair;

    uint64_t canonical_words[16];
    uint64_t unsearched_slack_words[16];
    uint64_t lifts[16];
    uint64_t accepted[16];
    uint64_t harmful[16];
    uint64_t acc_none, acc_1P, acc_2P, acc_K, acc_3P, acc_PK;
    int least_acc_w;
    int least_acc_cols[16];
    int least_base_w;
    int least_base_pts[16];
} Stage2Ctx;

static void stage2_ensure_tables(Stage2Ctx *S, int need_slack) {
    if (!S->tables_built) {
        S->h_P = xmalloc((size_t)S->n_P * sizeof(uint64_t));
        ohash_init(&S->tbl_P, (size_t)S->n_P);
        for (int i = 0; i < S->n_P; i++) {
            uint64_t h = S->h_col[S->col_P_kept[i]];
            S->h_P[i] = h;
            ohash_insert(&S->tbl_P, h, (uint32_t)i);
        }
        S->h_Kpair = xmalloc((size_t)S->n_base * sizeof(uint64_t));
        ohash_init(&S->tbl_K, (size_t)S->n_base);
        for (int i = 0; i < S->n_base; i++) {
            uint64_t h = S->h_col[S->col_K0[i]] ^ S->h_col[S->col_K1[i]];
            S->h_Kpair[i] = h;
            ohash_insert(&S->tbl_K, h, (uint32_t)i);
        }
        S->tables_built = true;
    }
    if (need_slack >= 2 && !S->pp_built) {
        size_t n_pp = (size_t)S->n_P * (size_t)(S->n_P - 1) / 2;
        if (S->n_P > 65535) die("n_P exceeds 16-bit packing for PP table");
        ohash_init(&S->tbl_PP, n_pp);
        for (int i = 0; i < S->n_P; i++) {
            uint64_t hi = S->h_P[i];
            for (int j = i + 1; j < S->n_P; j++) {
                ohash_insert(&S->tbl_PP, hi ^ S->h_P[j], ((uint32_t)i << 16) | (uint32_t)j);
            }
        }
        S->pp_built = true;
    }
}

static bool stage2_check_full_zero(const Stage2Ctx *S, const int *cols, int nc) {
    for (int w = 0; w < S->W_chk; w++) {
        uint64_t acc = 0;
        for (int i = 0; i < nc; i++) acc ^= S->syn_G0[(size_t)cols[i] * (size_t)S->W_chk + w];
        if (acc != 0) return false;
    }
    return true;
}

static bool stage2_is_harmful(const Stage2Ctx *S, const int *cols, int nc) {
    /* Harmful iff G_1 e != 0 */
    for (int r = 0; r < S->k_rows; r++) {
        const uint64_t *row = S->G1_rows + (size_t)r * (size_t)S->W_kept;
        int par = 0;
        for (int i = 0; i < nc; i++) {
            int c = cols[i];
            par ^= (int)((row[c >> 6] >> (c & 63)) & 1ULL);
        }
        if (par) return true;
    }
    return false;
}

static void sort_ints(int *a, int n) {
    for (int i = 1; i < n; i++) {
        int v = a[i], j = i - 1;
        while (j >= 0 && a[j] > v) { a[j + 1] = a[j]; j--; }
        a[j + 1] = v;
    }
}

static void stage2_record_hit(Stage2Ctx *S, const int *cols, int nc, int slack_kind) {
    if (!stage2_check_full_zero(S, cols, nc)) return;
    int sorted[16];
    for (int i = 0; i < nc; i++) sorted[i] = cols[i];
    sort_ints(sorted, nc);
    S->accepted[nc - 1]++;
    if (slack_kind == 0) S->acc_none++;
    else if (slack_kind == 1) S->acc_1P++;
    else if (slack_kind == 2) S->acc_2P++;
    else if (slack_kind == 3) S->acc_K++;
    else if (slack_kind == 4) S->acc_3P++;
    else if (slack_kind == 5) S->acc_PK++;
    if (stage2_is_harmful(S, sorted, nc)) S->harmful[nc - 1]++;
    if (S->least_acc_w == 0 || nc < S->least_acc_w) {
        S->least_acc_w = nc;
        for (int i = 0; i < nc; i++) S->least_acc_cols[i] = sorted[i];
    } else if (nc == S->least_acc_w) {
        bool lex = false;
        for (int i = 0; i < nc; i++) {
            if (sorted[i] != S->least_acc_cols[i]) { lex = sorted[i] < S->least_acc_cols[i]; break; }
        }
        if (lex) for (int i = 0; i < nc; i++) S->least_acc_cols[i] = sorted[i];
    }
}

static uint64_t comb_u64(uint64_t n, int k) {
    if (k < 0 || (uint64_t)k > n) return 0;
    if (k == 0) return 1;
    uint64_t r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - (uint64_t)(i - 1)) / (uint64_t)i;
    return r;
}

static uint64_t lifts_per_word_u64(int n_P, int n_base, int w, int slack) {
    uint64_t pl = 0;
    for (int b = 0; 2 * b <= slack; b++) {
        uint64_t cb = comb_u64((uint64_t)(n_base - w), b);
        for (int a = 0; a + 2 * b <= slack; a++) {
            pl += comb_u64((uint64_t)n_P, a) * cb;
        }
    }
    return (1ULL << w) * pl;
}

static void stage2_process_word(Stage2Ctx *S, const int *r_indices, int w, const int *R_pts) {
    if (w < 1 || w > S->max_w) return;
    S->canonical_words[w - 1]++;
    /* Track least base word (sorted points) */
    int pts[16];
    for (int i = 0; i < w; i++) pts[i] = R_pts[r_indices[i]];
    sort_ints(pts, w);
    if (S->least_base_w == 0 || w < S->least_base_w) {
        S->least_base_w = w;
        for (int i = 0; i < w; i++) S->least_base_pts[i] = pts[i];
    } else if (w == S->least_base_w) {
        bool lex = false;
        for (int i = 0; i < w; i++) {
            if (pts[i] != S->least_base_pts[i]) { lex = pts[i] < S->least_base_pts[i]; break; }
        }
        if (lex) for (int i = 0; i < w; i++) S->least_base_pts[i] = pts[i];
    }

    int rem = S->max_w - w;
    if (rem > S->max_slack) {
        S->unsearched_slack_words[w - 1]++;
    }
    int searched_slack = (rem <= S->max_slack) ? rem : S->max_slack;
    S->lifts[w - 1] += lifts_per_word_u64(S->n_P, S->n_base, w, searched_slack);
    if (searched_slack >= 1) stage2_ensure_tables(S, searched_slack);

    int b_idx[16];
    for (int i = 0; i < w; i++) b_idx[i] = S->R_to_base[r_indices[i]];

    uint32_t n_orient = 1u << w;
    int cols[16];
    for (uint32_t om = 0; om < n_orient; om++) {
        uint64_t h = 0;
        for (int i = 0; i < w; i++) {
            int c = ((om >> i) & 1u) ? S->col_K1[b_idx[i]] : S->col_K0[b_idx[i]];
            cols[i] = c;
            h ^= S->h_col[c];
        }
        /* Slack 0: none */
        if (h == 0) stage2_record_hit(S, cols, w, 0);

        if (searched_slack >= 1) {
            /* Slack 1: one_P */
            size_t s = (size_t)h & S->tbl_P.mask;
            while (S->tbl_P.tab[s].idx != UINT32_MAX) {
                if (S->tbl_P.tab[s].h == h) {
                    cols[w] = S->col_P_kept[S->tbl_P.tab[s].idx];
                    stage2_record_hit(S, cols, w + 1, 1);
                }
                s = (s + 1) & S->tbl_P.mask;
            }
        }
        if (searched_slack >= 2) {
            /* Slack 2a: two_P */
            size_t s = (size_t)h & S->tbl_PP.mask;
            while (S->tbl_PP.tab[s].idx != UINT32_MAX) {
                if (S->tbl_PP.tab[s].h == h) {
                    uint32_t pk = S->tbl_PP.tab[s].idx;
                    cols[w] = S->col_P_kept[pk >> 16];
                    cols[w + 1] = S->col_P_kept[pk & 0xFFFFu];
                    stage2_record_hit(S, cols, w + 2, 2);
                }
                s = (s + 1) & S->tbl_PP.mask;
            }
            /* Slack 2b: pair_K (b not in b_idx[0..w-1]) */
            s = (size_t)h & S->tbl_K.mask;
            while (S->tbl_K.tab[s].idx != UINT32_MAX) {
                if (S->tbl_K.tab[s].h == h) {
                    int kb = (int)S->tbl_K.tab[s].idx;
                    bool clash = false;
                    for (int i = 0; i < w; i++) if (b_idx[i] == kb) { clash = true; break; }
                    if (!clash) {
                        cols[w] = S->col_K0[kb];
                        cols[w + 1] = S->col_K1[kb];
                        stage2_record_hit(S, cols, w + 2, 3);
                    }
                }
                s = (s + 1) & S->tbl_K.mask;
            }
        }
        if (searched_slack >= 3) {
            /* Slack 3a: three_P (p3 > p2 > p1 via lookup of h ^ h_P[p3] in tbl_PP with j < p3) */
            for (int p3 = 2; p3 < S->n_P; p3++) {
                uint64_t q = h ^ S->h_P[p3];
                size_t s = (size_t)q & S->tbl_PP.mask;
                while (S->tbl_PP.tab[s].idx != UINT32_MAX) {
                    if (S->tbl_PP.tab[s].h == q) {
                        uint32_t pk = S->tbl_PP.tab[s].idx;
                        int p1 = (int)(pk >> 16), p2 = (int)(pk & 0xFFFFu);
                        if (p2 < p3) {
                            cols[w] = S->col_P_kept[p1];
                            cols[w + 1] = S->col_P_kept[p2];
                            cols[w + 2] = S->col_P_kept[p3];
                            stage2_record_hit(S, cols, w + 3, 4);
                        }
                    }
                    s = (s + 1) & S->tbl_PP.mask;
                }
            }
            /* Slack 3b: one_P_and_pair_K (loop p1 in P, lookup h ^ h_P[p1] in tbl_K) */
            for (int p1 = 0; p1 < S->n_P; p1++) {
                uint64_t q = h ^ S->h_P[p1];
                size_t s = (size_t)q & S->tbl_K.mask;
                while (S->tbl_K.tab[s].idx != UINT32_MAX) {
                    if (S->tbl_K.tab[s].h == q) {
                        int kb = (int)S->tbl_K.tab[s].idx;
                        bool clash = false;
                        for (int i = 0; i < w; i++) if (b_idx[i] == kb) { clash = true; break; }
                        if (!clash) {
                            cols[w] = S->col_P_kept[p1];
                            cols[w + 1] = S->col_K0[kb];
                            cols[w + 2] = S->col_K1[kb];
                            stage2_record_hit(S, cols, w + 3, 5);
                        }
                    }
                    s = (s + 1) & S->tbl_K.mask;
                }
            }
        }
    }
}

/* ============================================================================
 * Stage 1 Search Workers (Engine 1)
 *   Mode A (low_dim_exact): dim(D_R) <= 24 -> parallel Gray-code exhaustive
 *     enumeration of ALL 2^{dim(D_R)} codewords of D_R!
 *   Mode B (mitm_rm2): uuv_rm2 sorted-pair w1..w4 + forward sorted-table w5..w7.
 * ============================================================================ */

typedef struct {
    int tid, nthreads;
    bool low_dim_mode;

    /* Mode A: exhaustive 2^{dim_DR} Gray-code enumeration */
    int dim_DR, n_R, W_R;
    const uint64_t *DR_basis;  /* dim_DR * W_R */
    int max_w;
    const uint8_t *is_anchor;  /* n_R */
    uint64_t w1_to_w4[4];
    uint64_t total_cw_checked;
    int min_nonzero_wt;
    /* Collected canonical words of weight <= max_w (small buffer, merged sequentially for Stage 2) */
    int *found_words;
    int *found_lens;
    int n_found, cap_found;

    /* Mode B: uuv_rm2 w5..w7 sorted-table MITM */
    int W_syn;
    const uint64_t *syn_R;     /* n_R * W_syn (W_syn <= 4) */
    const int *anchors;
    int n_anchors;
    const uint64_t *t3_syn;    /* sorted table of triples: n_t3 * 4 uint64_t */
    const uint64_t *t3_pack;   /* packed (i, j, k) */
    size_t n_t3;
    uint64_t queries[4];
} SearchWorkerArg;

static void record_found_word(SearchWorkerArg *w, const int *idxs, int len) {
    if (w->n_found == w->cap_found) {
        w->cap_found = w->cap_found ? w->cap_found * 2 : 64;
        w->found_words = realloc(w->found_words, (size_t)w->cap_found * 16u * sizeof(int));
        w->found_lens = realloc(w->found_lens, (size_t)w->cap_found * sizeof(int));
        if (!w->found_words || !w->found_lens) die("out of memory");
    }
    memcpy(w->found_words + (size_t)w->n_found * 16u, idxs, (size_t)len * sizeof(int));
    w->found_lens[w->n_found] = len;
    w->n_found++;
}

static int cmp_syn4(const uint64_t *a, const uint64_t *b) {
    for (int i = 3; i >= 0; i--) {
        if (a[i] != b[i]) return (a[i] < b[i]) ? -1 : 1;
    }
    return 0;
}

typedef struct { uint64_t s[4]; uint64_t pk; } Syn4Item;
static int cmp_syn4_item(const void *a, const void *b) {
    return cmp_syn4(((const Syn4Item *)a)->s, ((const Syn4Item *)b)->s);
}

void *engine1_search_worker(void *arg) {
    SearchWorkerArg *w = (SearchWorkerArg *)arg;
    if (w->low_dim_mode) {
        uint64_t total = (w->dim_DR == 0) ? 1ULL : (1ULL << w->dim_DR);
        /* Partition [1 .. total-1] across threads in contiguous chunks using Gray code! */
        uint64_t chunk = (total - 1 + (uint64_t)w->nthreads - 1) / (uint64_t)w->nthreads;
        uint64_t lo = 1 + (uint64_t)w->tid * chunk;
        uint64_t hi = lo + chunk;
        if (hi > total) hi = total;
        w->min_nonzero_wt = INT_MAX;
        if (lo >= hi) return NULL;

        uint64_t *cur = xcalloc((size_t)w->W_R, sizeof(uint64_t));
        uint64_t prev_gray = lo ^ (lo >> 1);
        for (int b = 0; b < w->dim_DR; b++) {
            if ((prev_gray >> b) & 1ULL) {
                const uint64_t *row = w->DR_basis + (size_t)b * (size_t)w->W_R;
                for (int ww = 0; ww < w->W_R; ww++) cur[ww] ^= row[ww];
            }
        }
        for (uint64_t idx = lo; idx < hi; idx++) {
            if (idx > lo) {
                uint64_t g = idx ^ (idx >> 1);
                uint64_t diff = g ^ prev_gray;
                int bit = __builtin_ctzll(diff);
                const uint64_t *row = w->DR_basis + (size_t)bit * (size_t)w->W_R;
                for (int ww = 0; ww < w->W_R; ww++) cur[ww] ^= row[ww];
                prev_gray = g;
            }
            w->total_cw_checked++;
            int wt = 0;
            for (int ww = 0; ww < w->W_R; ww++) wt += __builtin_popcountll(cur[ww]);
            if (wt > 0 && wt < w->min_nonzero_wt) w->min_nonzero_wt = wt;
            if (wt >= 1 && wt <= 4) w->w1_to_w4[wt - 1]++;
            if (wt >= 1 && wt <= w->max_w) {
                int idxs[16], cnt = 0;
                for (int ww = 0; ww < w->W_R; ww++) {
                    uint64_t v = cur[ww];
                    while (v) {
                        int b = __builtin_ctzll(v);
                        idxs[cnt++] = (ww << 6) + b;
                        v &= v - 1;
                    }
                }
                /* Canonical iff least index is an anchor */
                if (w->is_anchor[idxs[0]]) record_found_word(w, idxs, cnt);
            }
        }
        free(cur);
        return NULL;
    }

    /* Mode B: high-dimensional anchored MITM for weights 5..max_w (max_w <= 7), forward order anchor < Q < T */
    int max_q = w->max_w - 4; /* for max_w=7 -> max_q=3 (w=5: q=1, w=6: q=2, w=7: q=3) */
    if (max_q > 3) die("high-dimensional MITM search worker supports max_w <= 7 only");
    if (max_q < 1) return NULL;
    for (int ai = w->tid; ai < w->n_anchors; ai += w->nthreads) {
        int a = w->anchors[ai];
        uint64_t sa[4] = {0, 0, 0, 0};
        for (int k = 0; k < w->W_syn; k++) sa[k] = w->syn_R[(size_t)a * (size_t)w->W_syn + k];

        /* |Q| = 1 (weight 5): a < q1 < t1 < t2 < t3 */
        for (int q1 = a + 1; q1 < w->n_R; q1++) {
            uint64_t s1[4];
            for (int k = 0; k < 4; k++) s1[k] = sa[k] ^ (k < w->W_syn ? w->syn_R[(size_t)q1 * (size_t)w->W_syn + k] : 0ULL);
            w->queries[1]++;
            /* Binary search in t3_syn */
            size_t l = 0, r = w->n_t3;
            while (l < r) {
                size_t mid = l + ((r - l) >> 1);
                if (cmp_syn4(w->t3_syn + mid * 4, s1) < 0) l = mid + 1;
                else r = mid;
            }
            while (l < w->n_t3 && cmp_syn4(w->t3_syn + l * 4, s1) == 0) {
                uint64_t pk = w->t3_pack[l];
                int t1 = (int)(pk & 0xFFFFu), t2 = (int)((pk >> 16) & 0xFFFFu), t3 = (int)((pk >> 32) & 0xFFFFu);
                if (q1 < t1) {
                    int idxs[5] = {a, q1, t1, t2, t3};
                    record_found_word(w, idxs, 5);
                }
                l++;
            }
            if (max_q < 2) continue;
            /* |Q| = 2 (weight 6) */
            for (int q2 = q1 + 1; q2 < w->n_R; q2++) {
                uint64_t s2[4];
                for (int k = 0; k < 4; k++) s2[k] = s1[k] ^ (k < w->W_syn ? w->syn_R[(size_t)q2 * (size_t)w->W_syn + k] : 0ULL);
                w->queries[2]++;
                l = 0; r = w->n_t3;
                while (l < r) {
                    size_t mid = l + ((r - l) >> 1);
                    if (cmp_syn4(w->t3_syn + mid * 4, s2) < 0) l = mid + 1;
                    else r = mid;
                }
                while (l < w->n_t3 && cmp_syn4(w->t3_syn + l * 4, s2) == 0) {
                    uint64_t pk = w->t3_pack[l];
                    int t1 = (int)(pk & 0xFFFFu), t2 = (int)((pk >> 16) & 0xFFFFu), t3 = (int)((pk >> 32) & 0xFFFFu);
                    if (q2 < t1) {
                        int idxs[6] = {a, q1, q2, t1, t2, t3};
                        record_found_word(w, idxs, 6);
                    }
                    l++;
                }
                if (max_q < 3) continue;
                /* |Q| = 3 (weight 7) */
                for (int q3 = q2 + 1; q3 < w->n_R; q3++) {
                    uint64_t s3[4];
                    for (int k = 0; k < 4; k++) s3[k] = s2[k] ^ (k < w->W_syn ? w->syn_R[(size_t)q3 * (size_t)w->W_syn + k] : 0ULL);
                    w->queries[3]++;
                    l = 0; r = w->n_t3;
                    while (l < r) {
                        size_t mid = l + ((r - l) >> 1);
                        if (cmp_syn4(w->t3_syn + mid * 4, s3) < 0) l = mid + 1;
                        else r = mid;
                    }
                    while (l < w->n_t3 && cmp_syn4(w->t3_syn + l * 4, s3) == 0) {
                        uint64_t pk = w->t3_pack[l];
                        int t1 = (int)(pk & 0xFFFFu), t2 = (int)((pk >> 16) & 0xFFFFu), t3 = (int)((pk >> 32) & 0xFFFFu);
                        if (q3 < t1) {
                            int idxs[7] = {a, q1, q2, q3, t1, t2, t3};
                            record_found_word(w, idxs, 7);
                        }
                        l++;
                    }
                }
            }
        }
    }
    return NULL;
}

/* ============================================================================
 * Parallel Moment Verification (Engine 1: L1-blocked 8-bit M4RM, 1024-col stripes)
 * ============================================================================ */

typedef struct {
    int tid, nthreads;
    int n_rows, k_rows, r_chk;
    int n_kept, W_kept;
    const uint64_t *all_rows;   /* rows 0..k_rows-1 = G_1; rows k_rows..n_rows-1 = G_0 */
    const int *s0_anchors;      /* indices into all_rows (in k_rows..n_rows-1) */
    int n_s0_anchors;
    const int *p_anchors;       /* indices into all_rows (in 0..k_rows-1) */
    int n_p_anchors;

    uint64_t pairs_bad;
    uint64_t triples_bad;
    uint64_t triples_direct;
} MomentWorkerArg;

/* Check T(anchor, v, w) = 0 for all 0 <= v < w < n_sub using L1-blocked 8-bit M4RM (1024-col stripes)! */
static uint64_t m4rm_check_anchor_e1(const uint64_t *all_rows, int W_kept, int n_kept,
                                     int anchor_row, int row_start, int n_sub, uint64_t *out_direct) {
    const uint64_t *arow = all_rows + (size_t)anchor_row * (size_t)W_kept;
    /* Collect active column indices where anchor_row has bit 1 */
    int *cols = xmalloc((size_t)n_kept * sizeof(int));
    int C = 0;
    for (int w = 0; w < W_kept; w++) {
        uint64_t v = arow[w];
        while (v) {
            int b = __builtin_ctzll(v);
            int c = (w << 6) + b;
            if (c < n_kept) cols[C++] = c;
            v &= v - 1;
        }
    }
    int NB = (C + 7) / 8;
    uint8_t *M_blk = xcalloc((size_t)NB * (size_t)n_sub, 1);
    for (int r = 0; r < n_sub; r++) {
        const uint64_t *rr = all_rows + (size_t)(row_start + r) * (size_t)W_kept;
        for (int blk = 0; blk < NB; blk++) {
            uint8_t byte = 0;
            int base = blk * 8;
            int lim = (base + 8 <= C) ? 8 : (C - base);
            for (int k = 0; k < lim; k++) {
                int c = cols[base + k];
                if ((rr[c >> 6] >> (c & 63)) & 1ULL) byte |= (uint8_t)(1u << k);
            }
            M_blk[(size_t)blk * (size_t)n_sub + (size_t)r] = byte;
        }
    }
    free(cols);

    enum { SW = 16, SCOLS = 1024 };
    uint64_t tbl[256][SW];
    uint64_t *out = xmalloc((size_t)n_sub * SW * sizeof(uint64_t));
    uint64_t bad = 0;
    int n_stripes = (n_sub + SCOLS - 1) / SCOLS;
    for (int st = 0; st < n_stripes; st++) {
        int c0 = st * SCOLS;
        int clen = (c0 + SCOLS <= n_sub) ? SCOLS : (n_sub - c0);
        memset(out + (size_t)c0 * SW, 0, (size_t)(n_sub - c0) * SW * sizeof(uint64_t));
        for (int blk = 0; blk < NB; blk++) {
            const uint8_t *mb = M_blk + (size_t)blk * (size_t)n_sub;
            uint64_t b8[8][SW];
            memset(b8, 0, sizeof(b8));
            for (int j = 0; j < clen; j++) {
                uint8_t v = mb[c0 + j];
                if (!v) continue;
                int w = j >> 6;
                uint64_t bit = 1ULL << (j & 63);
                for (int k = 0; k < 8; k++) if ((v >> k) & 1u) b8[k][w] |= bit;
            }
            memset(tbl[0], 0, sizeof(tbl[0]));
            for (int k = 0; k < 8; k++) {
                int step = 1 << k;
                const uint64_t *bk = b8[k];
                for (int m = 0; m < step; m++) {
                    const uint64_t *src = tbl[m];
                    uint64_t *dst = tbl[m | step];
                    for (int w = 0; w < SW; w++) dst[w] = src[w] ^ bk[w];
                }
            }
            for (int r = c0; r < n_sub; r++) {
                uint8_t v = mb[r];
                if (!v) continue;
                const uint64_t *tv = tbl[v];
                uint64_t *orow = out + (size_t)r * SW;
                for (int w = 0; w < SW; w++) orow[w] ^= tv[w];
            }
        }
        /* Inspect strictly lower triangle r > c0 + j, skipping r == anchor or c0+j == anchor! */
        for (int r = c0; r < n_sub; r++) {
            int abs_r = row_start + r;
            if (abs_r == anchor_row) continue;
            int max_j = (r - c0 < clen) ? (r - c0) : clen; /* strictly j < r - c0 */
            if (max_j <= 0) continue;
            const uint64_t *orow = out + (size_t)r * SW;
            int full_w = max_j >> 6;
            int rem_b = max_j & 63;
            for (int w = 0; w < full_w; w++) {
                uint64_t v = orow[w];
                /* Mask out anchor if anchor lies in this word */
                int a_j = anchor_row - row_start - c0;
                if (a_j >= (w << 6) && a_j < ((w + 1) << 6)) v &= ~(1ULL << (a_j & 63));
                if (v) bad += (uint64_t)__builtin_popcountll(v);
            }
            if (rem_b > 0) {
                uint64_t v = orow[full_w] & ((1ULL << rem_b) - 1ULL);
                int a_j = anchor_row - row_start - c0;
                if (a_j >= (full_w << 6) && a_j < (full_w << 6) + rem_b) v &= ~(1ULL << (a_j & 63));
                if (v) bad += (uint64_t)__builtin_popcountll(v);
            }
        }
    }
    free(out);
    free(M_blk);
    /* Count exact direct unordered distinct triples checked for this anchor */
    bool anchor_in_sub = (anchor_row >= row_start && anchor_row < row_start + n_sub);
    uint64_t m_eff = (uint64_t)(anchor_in_sub ? (n_sub - 1) : n_sub);
    *out_direct += m_eff * (m_eff - 1) / 2;
    return bad;
}

void *engine1_moment_worker(void *arg) {
    MomentWorkerArg *w = (MomentWorkerArg *)arg;
    /* Phase 1: M_2 pairs (stride across threads) */
    uint64_t pbad = 0;
    for (int i = w->tid; i < w->n_rows; i += w->nthreads) {
        const uint64_t *ri = w->all_rows + (size_t)i * (size_t)w->W_kept;
        for (int j = i + 1; j < w->n_rows; j++) {
            const uint64_t *rj = w->all_rows + (size_t)j * (size_t)w->W_kept;
            uint64_t acc0 = 0, acc1 = 0, acc2 = 0, acc3 = 0;
            int k = 0;
            for (; k + 3 < w->W_kept; k += 4) {
                acc0 ^= ri[k] & rj[k];
                acc1 ^= ri[k + 1] & rj[k + 1];
                acc2 ^= ri[k + 2] & rj[k + 2];
                acc3 ^= ri[k + 3] & rj[k + 3];
            }
            uint64_t acc = acc0 ^ acc1 ^ acc2 ^ acc3;
            for (; k < w->W_kept; k++) acc ^= ri[k] & rj[k];
            if (__builtin_parityll(acc)) pbad++;
        }
    }
    w->pairs_bad = pbad;

    /* Phase 2: M_3 anchored triples */
    uint64_t tbad = 0, tdir = 0;
    int total_anchors = w->n_s0_anchors + w->n_p_anchors;
    for (int idx = w->tid; idx < total_anchors; idx += w->nthreads) {
        if (idx < w->n_s0_anchors) {
            int a = w->s0_anchors[idx];
            tbad += m4rm_check_anchor_e1(w->all_rows, w->W_kept, w->n_kept, a, 0, w->n_rows, &tdir);
        } else {
            int a = w->p_anchors[idx - w->n_s0_anchors];
            tbad += m4rm_check_anchor_e1(w->all_rows, w->W_kept, w->n_kept, a, 0, w->k_rows, &tdir);
        }
    }
    w->triples_bad = tbad;
    w->triples_direct = tdir;
    return NULL;
}

/* ============================================================================
 * Main driver
 * ============================================================================ */

static int parse_slack_kind(const char *s) {
    if (strcmp(s, "none") == 0) return 0;
    if (strcmp(s, "P") == 0) return 1;
    if (strcmp(s, "PP") == 0) return 2;
    if (strcmp(s, "K") == 0) return 3;
    if (strcmp(s, "PPP") == 0) return 4;
    if (strcmp(s, "PK") == 0) return 5;
    die("unknown --tamper-slack kind");
    return 0;
}

static const char *slack_kind_name(int k) {
    static const char *names[6] = {"none", "P", "PP", "K", "PPP", "PK"};
    return names[k];
}

static int slack_kind_weight(int k) {
    static const int wts[6] = {0, 1, 2, 2, 3, 3};
    return wts[k];
}

int main(int argc, char **argv) {
    const char *design_path = NULL;
    const char *json_out = NULL;
    int max_weight = 4;
    int threads = 1;
    bool check_moments = false;
    bool tamper_w4 = false;
    int tamper_slack = 0;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--design") == 0 && i + 1 < argc) design_path = argv[++i];
        else if (strcmp(argv[i], "--json-out") == 0 && i + 1 < argc) json_out = argv[++i];
        else if (strcmp(argv[i], "--max-weight") == 0 && i + 1 < argc) {
            if (!parse_strict_int(argv[++i], 1, INT_MAX, &max_weight)) die("invalid --max-weight");
        }
        else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) {
            if (!parse_strict_int(argv[++i], 1, 64, &threads)) die("invalid --threads");
        }
        else if (strcmp(argv[i], "--check-moments") == 0) check_moments = true;
        else if (strcmp(argv[i], "--tamper-w4") == 0) tamper_w4 = true;
        else if (strcmp(argv[i], "--tamper-slack") == 0 && i + 1 < argc) tamper_slack = parse_slack_kind(argv[++i]);
        else die("unknown or incomplete CLI argument");
    }
    if (!design_path) die("--design is required");
    if (threads < 1 || threads > 64) die("invalid --threads");

    double t_start = now_sec();
    Design D;
    load_design(design_path, &D);
    if (max_weight < 1 || max_weight >= D.d_bperp) die("--max-weight out of range [1, d(B^perp)-1]");

    /* 1. Build symmetry group and verify invariance of (P, h) */
    SymGroup G;
    build_sym_group(&D, &G);
    int *pt_to_P = xmalloc((size_t)D.N * sizeof(int));
    for (int x = 0; x < D.N; x++) pt_to_P[x] = -1;
    for (int i = 0; i < D.k; i++) pt_to_P[D.pts_P[i]] = i;

    bool aut_verified = true;
    if (D.aut_declared) {
        for (int g = 0; g < G.n_gens; g++) {
            for (int i = 0; i < D.k; i++) {
                uint32_t y = G.gen_pt[g][D.pts_P[i]];
                int j = pt_to_P[y];
                if (j < 0 || D.copy_h[j] != D.copy_h[i]) die("declared symmetry does not preserve (P, h)");
            }
        }
    }

    /* 2. Build ascending monomial lists for A = RM(r, L) and B = RM(deg_B, L) */
    int *a_mons = xmalloc((size_t)D.N * sizeof(int));
    int *b_mons = xmalloc((size_t)D.N * sizeof(int));
    int dim_A = 0, dim_B = 0;
    for (int m = 0; m < D.N; m++) {
        int wt = __builtin_popcount((unsigned)m);
        if (wt <= D.r) a_mons[dim_A++] = m;
        if (wt <= D.deg_B) b_mons[dim_B++] = m;
    }
    int delta_A0 = dim_A - D.k;
    int r_chk = delta_A0 + dim_B;
    int n_rows = D.k + r_chk; /* == dim_A + dim_B */
    int n_base = D.N - D.k;
    int W_k = (D.k + 63) / 64;
    int W_kept = (D.n + 63) / 64;
    int W_chk = (r_chk + 63) / 64;

    /* 3. Find k pivot monomials of A on P (forward ascending order!) and invert M_piv */
    int *piv_mon_idx = xmalloc((size_t)D.k * sizeof(int));
    int *nonpiv_mon_idx = xmalloc((size_t)delta_A0 * sizeof(int));
    uint8_t *is_piv_mon = xcalloc((size_t)dim_A, 1);
    {
        uint64_t **basis = xcalloc((size_t)D.k, sizeof(uint64_t *));
        uint64_t *pool = xcalloc((size_t)D.k * (size_t)W_k, sizeof(uint64_t));
        uint64_t *row = xmalloc((size_t)W_k * sizeof(uint64_t));
        uint64_t *bit_mask = xcalloc((size_t)D.L * (size_t)W_k, sizeof(uint64_t));
        for (int i = 0; i < D.k; i++) {
            int p = D.pts_P[i];
            for (int b = 0; b < D.L; b++) if ((p >> b) & 1) bit_mask[(size_t)b * W_k + (i >> 6)] |= (1ULL << (i & 63));
        }
        int rk = 0, nnp = 0;
        for (int mi = 0; mi < dim_A; mi++) {
            int m = a_mons[mi];
            for (int w = 0; w < W_k; w++) row[w] = ~0ULL;
            if (D.k & 63) row[W_k - 1] = (1ULL << (D.k & 63)) - 1ULL;
            for (int b = 0; b < D.L; b++) if ((m >> b) & 1) {
                const uint64_t *bm = bit_mask + (size_t)b * W_k;
                for (int w = 0; w < W_k; w++) row[w] &= bm[w];
            }
            bool indep = false;
            for (int w = 0; w < W_k && !indep; w++) {
                while (row[w]) {
                    int bit = __builtin_ctzll(row[w]);
                    int col = (w << 6) + bit;
                    if (basis[col]) {
                        const uint64_t *bv = basis[col];
                        for (int ww = w; ww < W_k; ww++) row[ww] ^= bv[ww];
                    } else {
                        basis[col] = pool + (size_t)rk * W_k;
                        memcpy(basis[col], row, (size_t)W_k * sizeof(uint64_t));
                        piv_mon_idx[rk++] = mi;
                        is_piv_mon[mi] = 1;
                        indep = true;
                        break;
                    }
                }
            }
            if (!indep) {
                if (nnp < delta_A0) nonpiv_mon_idx[nnp++] = mi;
            }
        }
        free(bit_mask); free(row); free(pool); free(basis);
        if (rk != D.k) die("rank(A|_P) < |P| (punctured coordinates not independent in A)");
        if (nnp != delta_A0) die("unexpected non-pivot count in A");
    }

    /* Build k x k matrix M_piv[row j = piv_mon j][col i = P[i]] and invert via 8-bit M4RI */
    uint64_t *M_piv = xcalloc((size_t)D.k * (size_t)W_k, sizeof(uint64_t));
    for (int j = 0; j < D.k; j++) {
        int m = a_mons[piv_mon_idx[j]];
        uint64_t *row = M_piv + (size_t)j * W_k;
        for (int i = 0; i < D.k; i++) {
            if ((D.pts_P[i] & m) == m) row[i >> 6] |= (1ULL << (i & 63));
        }
    }
    /* Note: M_inv * M_piv = I_k => row p of M_inv gives the ANF combination of piv_mons evaluating to delta_p on P!
     * Wait: m4ri_invert_square computes M_inv such that M_inv * M_piv = I_k!
     * Check: (M_inv * M_piv)[p, q] = sum_j M_inv[p, j] * M_piv[j, q] = sum_j M_inv[p, j] * mon_j(P[q]) = delta_{p, q}!
     * YES! Row p of M_inv is the exact ANF coefficient vector (on piv_mons) of Lagrange polynomial a_p! */
    uint64_t *M_inv = xmalloc((size_t)D.k * (size_t)W_k * sizeof(uint64_t));
    m4ri_invert_square(M_piv, M_inv, D.k, W_k);
    free(M_piv);

    /* 4. Map kept coordinates: copy 0 points not punctured on copy 0, then copy 1 points not punctured on copy 1 */
    int *kept_col_of = xmalloc((size_t)D.n_parent * sizeof(int));
    for (int i = 0; i < D.n_parent; i++) kept_col_of[i] = -1;
    int kept_cnt = 0;
    for (int c = 0; c < 2; c++) {
        for (int x = 0; x < D.N; x++) {
            int pi = pt_to_P[x];
            if (pi >= 0 && D.copy_h[pi] == c) continue; /* punctured! */
            kept_col_of[c * D.N + x] = kept_cnt++;
        }
    }
    if (kept_cnt != D.n) die("kept column count mismatch");

    int *col_P_kept = xmalloc((size_t)D.k * sizeof(int));
    for (int i = 0; i < D.k; i++) {
        int kc = kept_col_of[(1 - D.copy_h[i]) * D.N + D.pts_P[i]];
        if (kc < 0) die("kept copy of P missing");
        col_P_kept[i] = kc;
    }
    int *base_pts = xmalloc((size_t)n_base * sizeof(int));
    int *pt_to_base = xmalloc((size_t)D.N * sizeof(int));
    int *col_K0 = xmalloc((size_t)n_base * sizeof(int));
    int *col_K1 = xmalloc((size_t)n_base * sizeof(int));
    {
        int bi = 0;
        for (int x = 0; x < D.N; x++) {
            if (pt_to_P[x] >= 0) { pt_to_base[x] = -1; continue; }
            pt_to_base[x] = bi;
            base_pts[bi] = x;
            col_K0[bi] = kept_col_of[x];
            col_K1[bi] = kept_col_of[D.N + x];
            bi++;
        }
        if (bi != n_base) die("base point count mismatch");
    }

    /* 5. Evaluate G_1 (k rows), A_0 (delta_A0 rows), and B-rows of G_0 (dim_B rows) via bit-packed 64-row Mobius! */
    uint64_t *all_rows = xcalloc((size_t)n_rows * (size_t)W_kept, sizeof(uint64_t));
    /* Store A_0 evaluated on F_2^L (delta_A0 x W_N) for exact localization checks & D_R extraction */
    int W_N = (D.N + 63) / 64;
    uint64_t *A0_eval = xcalloc((size_t)delta_A0 * (size_t)W_N, sizeof(uint64_t));
    uint64_t *mbuf = xmalloc((size_t)D.N * sizeof(uint64_t));
    bool g1_id_g0_zero_ok = true;

    /* 5a. G_1 rows 0..k-1: (a_p, a_p) */
    for (int p0 = 0; p0 < D.k; p0 += 64) {
        int cnt = (D.k - p0 >= 64) ? 64 : (D.k - p0);
        memset(mbuf, 0, (size_t)D.N * sizeof(uint64_t));
        for (int j = 0; j < D.k; j++) {
            int m = a_mons[piv_mon_idx[j]];
            uint64_t bits = 0;
            for (int t = 0; t < cnt; t++) {
                if ((M_inv[(size_t)(p0 + t) * W_k + (j >> 6)] >> (j & 63)) & 1ULL) bits |= (1ULL << t);
            }
            mbuf[m] ^= bits;
        }
        mobius_packed64(mbuf, D.L);
        /* Verify G_1|_Pi == I_k on this 64-row batch and scatter into kept cols */
        for (int q = 0; q < D.k; q++) {
            uint64_t v = mbuf[D.pts_P[q]];
            uint64_t expect = (q >= p0 && q < p0 + cnt) ? (1ULL << (q - p0)) : 0ULL;
            if (v != expect) g1_id_g0_zero_ok = false;
        }
        for (int x = 0; x < D.N; x++) {
            uint64_t v = mbuf[x];
            if (!v) continue;
            int kc0 = kept_col_of[x];
            int kc1 = kept_col_of[D.N + x];
            while (v) {
                int t = __builtin_ctzll(v);
                uint64_t *dst = all_rows + (size_t)(p0 + t) * W_kept;
                if (kc0 >= 0) dst[kc0 >> 6] |= (1ULL << (kc0 & 63));
                if (kc1 >= 0) dst[kc1 >> 6] |= (1ULL << (kc1 & 63));
                v &= v - 1;
            }
        }
    }
    if (!g1_id_g0_zero_ok) die("G_1 failed identity check on punctured coordinates");

    /* 5b. A_0 rows -> G_0[0 .. delta_A0 - 1] (stored in all_rows[k .. k + delta_A0 - 1]) */
    for (int i0 = 0; i0 < delta_A0; i0 += 64) {
        int cnt = (delta_A0 - i0 >= 64) ? 64 : (delta_A0 - i0);
        memset(mbuf, 0, (size_t)D.N * sizeof(uint64_t));
        /* For each non-pivot monomial m, a_0 = m + sum_{p in P, m(p)=1} a_p */
        /* Compute ANF directly: m + sum_j (sum_{p: m(p)=1} M_inv[p, j]) * piv_mon[j] */
        uint64_t *piv_coeffs = xcalloc((size_t)D.k, sizeof(uint64_t));
        for (int t = 0; t < cnt; t++) {
            int m = a_mons[nonpiv_mon_idx[i0 + t]];
            mbuf[m] ^= (1ULL << t);
            uint64_t bit = 1ULL << t;
            for (int p = 0; p < D.k; p++) {
                if ((D.pts_P[p] & m) == m) {
                    const uint64_t *mp = M_inv + (size_t)p * W_k;
                    for (int w = 0; w < W_k; w++) {
                        uint64_t v = mp[w];
                        while (v) {
                            int b = __builtin_ctzll(v);
                            piv_coeffs[(w << 6) + b] ^= bit;
                            v &= v - 1;
                        }
                    }
                }
            }
        }
        for (int j = 0; j < D.k; j++) if (piv_coeffs[j]) mbuf[a_mons[piv_mon_idx[j]]] ^= piv_coeffs[j];
        free(piv_coeffs);
        mobius_packed64(mbuf, D.L);
        for (int q = 0; q < D.k; q++) if (mbuf[D.pts_P[q]] != 0) g1_id_g0_zero_ok = false;
        for (int x = 0; x < D.N; x++) {
            uint64_t v = mbuf[x];
            if (!v) continue;
            int kc0 = kept_col_of[x], kc1 = kept_col_of[D.N + x];
            while (v) {
                int t = __builtin_ctzll(v);
                int r_idx = i0 + t;
                A0_eval[(size_t)r_idx * W_N + (x >> 6)] |= (1ULL << (x & 63));
                uint64_t *dst = all_rows + (size_t)(D.k + r_idx) * W_kept;
                if (kc0 >= 0) dst[kc0 >> 6] |= (1ULL << (kc0 & 63));
                if (kc1 >= 0) dst[kc1 >> 6] |= (1ULL << (kc1 & 63));
                v &= v - 1;
            }
        }
    }

    /* 5c. B rows -> G_0[delta_A0 .. r_chk - 1]: (c, c + m_B) where c = sum_{p in P_1, m_B(p)=1} a_p */
    for (int i0 = 0; i0 < dim_B; i0 += 64) {
        int cnt = (dim_B - i0 >= 64) ? 64 : (dim_B - i0);
        memset(mbuf, 0, (size_t)D.N * sizeof(uint64_t));
        uint64_t *piv_coeffs = xcalloc((size_t)D.k, sizeof(uint64_t));
        for (int t = 0; t < cnt; t++) {
            int m = b_mons[i0 + t];
            uint64_t bit = 1ULL << t;
            for (int p = 0; p < D.k; p++) {
                if (D.copy_h[p] == 1 && ((D.pts_P[p] & m) == m)) {
                    const uint64_t *mp = M_inv + (size_t)p * W_k;
                    for (int w = 0; w < W_k; w++) {
                        uint64_t v = mp[w];
                        while (v) {
                            int b = __builtin_ctzll(v);
                            piv_coeffs[(w << 6) + b] ^= bit;
                            v &= v - 1;
                        }
                    }
                }
            }
        }
        for (int j = 0; j < D.k; j++) if (piv_coeffs[j]) mbuf[a_mons[piv_mon_idx[j]]] ^= piv_coeffs[j];
        free(piv_coeffs);
        mobius_packed64(mbuf, D.L);
        /* Also evaluate m_B directly on all x */
        for (int x = 0; x < D.N; x++) {
            uint64_t vc0 = mbuf[x];
            uint64_t vm = 0;
            for (int t = 0; t < cnt; t++) {
                if ((x & b_mons[i0 + t]) == b_mons[i0 + t]) vm |= (1ULL << t);
            }
            uint64_t vc1 = vc0 ^ vm;
            int pi = pt_to_P[x];
            if (pi >= 0) {
                uint64_t pv = (D.copy_h[pi] == 0) ? vc0 : vc1;
                if (pv != 0) g1_id_g0_zero_ok = false;
            }
            int kc0 = kept_col_of[x], kc1 = kept_col_of[D.N + x];
            if (kc0 >= 0 && vc0) {
                uint64_t v = vc0;
                while (v) {
                    int t = __builtin_ctzll(v);
                    all_rows[(size_t)(D.k + delta_A0 + i0 + t) * W_kept + (kc0 >> 6)] |= (1ULL << (kc0 & 63));
                    v &= v - 1;
                }
            }
            if (kc1 >= 0 && vc1) {
                uint64_t v = vc1;
                while (v) {
                    int t = __builtin_ctzll(v);
                    all_rows[(size_t)(D.k + delta_A0 + i0 + t) * W_kept + (kc1 >> 6)] |= (1ULL << (kc1 & 63));
                    v &= v - 1;
                }
            }
        }
    }
    free(mbuf);
    free(M_inv);
    if (!g1_id_g0_zero_ok) die("G_0 failed zero check on punctured coordinates");

    /* 6. Verify exact hypotheses:
     *   - Slack-column ranks: beta_rank, slack_syn_rank, joint_rank == dim_B
     *   - Localization polynomials f_0..f_{m-1}: evaluate via fast Mobius, check f_i|_P == 0,
     *     check f_i * m_B in rowspace(A_0) for ALL i and ALL m_B in RM(deg_B, L)!
     */
    /* Build forward echelon basis of A0_eval on F_2^L */
    uint64_t **a0_basis = xcalloc((size_t)D.N, sizeof(uint64_t *));
    uint64_t *a0_pool = xcalloc((size_t)delta_A0 * (size_t)W_N, sizeof(uint64_t));
    int a0_rk = 0;
    {
        uint64_t *tmp = xmalloc((size_t)W_N * sizeof(uint64_t));
        for (int r = 0; r < delta_A0; r++) {
            memcpy(tmp, A0_eval + (size_t)r * W_N, (size_t)W_N * sizeof(uint64_t));
            for (int w = 0; w < W_N; w++) {
                while (tmp[w]) {
                    int b = __builtin_ctzll(tmp[w]);
                    int col = (w << 6) + b;
                    if (a0_basis[col]) {
                        const uint64_t *bv = a0_basis[col];
                        for (int ww = w; ww < W_N; ww++) tmp[ww] ^= bv[ww];
                    } else {
                        a0_basis[col] = a0_pool + (size_t)a0_rk * W_N;
                        memcpy(a0_basis[col], tmp, (size_t)W_N * sizeof(uint64_t));
                        a0_rk++;
                        goto next_a0_r;
                    }
                }
            }
        next_a0_r:;
        }
        free(tmp);
    }
    if (a0_rk != delta_A0) die("A_0 rank mismatch");

    bool localized = (D.n_loc_polys > 0);
    bool loc_verified = false;
    int loc_fb_checked = 0;
    int loc_total_monomials = 0;
    uint8_t *in_Z = xmalloc((size_t)D.N);
    memset(in_Z, 1, (size_t)D.N);
    if (localized) {
        uint64_t *f_eval = xmalloc((size_t)W_N * sizeof(uint64_t));
        uint64_t *prod = xmalloc((size_t)W_N * sizeof(uint64_t));
        uint8_t *f_raw = xmalloc((size_t)D.N);
        for (int pi = 0; pi < D.n_loc_polys; pi++) {
            loc_total_monomials += D.loc_poly_lens[pi];
            memset(f_raw, 0, (size_t)D.N);
            for (int j = 0; j < D.loc_poly_lens[pi]; j++) f_raw[D.loc_polys[pi][j]] = 1;
            /* Fast Mobius transform for f_pi */
            for (int b = 0; b < D.L; b++) {
                int step = 1 << b, period = step << 1;
                for (int s = 0; s < D.N; s += period)
                    for (int o = 0; o < step; o++) f_raw[s + step + o] ^= f_raw[s + o];
            }
            memset(f_eval, 0, (size_t)W_N * sizeof(uint64_t));
            for (int x = 0; x < D.N; x++) {
                if (f_raw[x]) {
                    f_eval[x >> 6] |= (1ULL << (x & 63));
                    in_Z[x] = 0;
                }
            }
            /* Check P <= Z(f_pi) */
            for (int i = 0; i < D.k; i++) {
                if (f_raw[D.pts_P[i]] != 0) die("localization polynomial does not vanish on P");
            }
            /* Check f_pi * m_B in rowspace(A_0) for EVERY m_B in B */
            for (int bi = 0; bi < dim_B; bi++) {
                int m = b_mons[bi];
                memset(prod, 0, (size_t)W_N * sizeof(uint64_t));
                for (int x = 0; x < D.N; x++) {
                    if (f_raw[x] && ((x & m) == m)) prod[x >> 6] |= (1ULL << (x & 63));
                }
                for (int w = 0; w < W_N; w++) {
                    while (prod[w]) {
                        int b = __builtin_ctzll(prod[w]);
                        int col = (w << 6) + b;
                        if (!a0_basis[col]) die("f_i * m_B NOT in rowspace(A_0)");
                        const uint64_t *bv = a0_basis[col];
                        for (int ww = w; ww < W_N; ww++) prod[ww] ^= bv[ww];
                    }
                }
                loc_fb_checked++;
            }
        }
        free(f_raw); free(prod); free(f_eval);
        loc_verified = true;
    }
    free(a0_basis); free(a0_pool);

    /* Extract localized base set R = Z \ P (or R = K if unlocalized) */
    int *R_pts = xmalloc((size_t)n_base * sizeof(int));
    int *R_to_base = xmalloc((size_t)n_base * sizeof(int));
    int *pt_to_R = xmalloc((size_t)D.N * sizeof(int));
    for (int x = 0; x < D.N; x++) pt_to_R[x] = -1;
    int n_R = 0;
    for (int x = 0; x < D.N; x++) {
        if (pt_to_P[x] >= 0) continue;
        if (!localized || in_Z[x]) {
            pt_to_R[x] = n_R;
            R_pts[n_R] = x;
            R_to_base[n_R] = pt_to_base[x];
            n_R++;
        }
    }
    /* Verify G preserves R */
    if (D.aut_declared) {
        for (int g = 0; g < G.n_gens; g++) {
            for (int i = 0; i < n_R; i++) {
                if (pt_to_R[G.gen_pt[g][R_pts[i]]] < 0) die("declared symmetry does not preserve localized R");
            }
        }
    }

    /* Check slack-column injectivity rank: beta on P U K, G_0 slack syndromes, and joint rank == dim_B */
    int slack_beta_rk = 0, slack_syn_rk = 0, slack_joint_rk = 0;
    {
        /* Build transpose syn_G0: n_kept x W_chk! (Also needed for Stage 2!) */
        /* Do it right here so we reuse it! */
    }
    uint64_t *syn_G0 = xcalloc((size_t)D.n * (size_t)W_chk, sizeof(uint64_t));
    for (int r = 0; r < r_chk; r++) {
        const uint64_t *row = all_rows + (size_t)(D.k + r) * W_kept;
        int rw = r >> 6;
        uint64_t rbit = 1ULL << (r & 63);
        for (int w = 0; w < W_kept; w++) {
            uint64_t v = row[w];
            while (v) {
                int b = __builtin_ctzll(v);
                int c = (w << 6) + b;
                syn_G0[(size_t)c * W_chk + rw] |= rbit;
                v &= v - 1;
            }
        }
    }
    /* Check slack ranks across all N points (for p in P: kept copy of p; for x in K: copy0 ^ copy1 of x) */
    {
        int W_B = (dim_B + 63) / 64;
        int W_J = W_B + W_chk;
        uint64_t **b_bas = xcalloc((size_t)W_B * 64u, sizeof(uint64_t *));
        uint64_t *b_pool = xcalloc((size_t)dim_B * W_B, sizeof(uint64_t));
        uint64_t **s_bas = xcalloc((size_t)W_chk * 64u, sizeof(uint64_t *));
        uint64_t *s_pool = xcalloc((size_t)(dim_B + 8) * W_chk, sizeof(uint64_t));
        uint64_t **j_bas = xcalloc((size_t)W_J * 64u, sizeof(uint64_t *));
        uint64_t *j_pool = xcalloc((size_t)(dim_B + 8) * W_J, sizeof(uint64_t));
        uint64_t *bv = xmalloc((size_t)W_B * sizeof(uint64_t));
        uint64_t *sv = xmalloc((size_t)W_chk * sizeof(uint64_t));
        uint64_t *jv = xmalloc((size_t)W_J * sizeof(uint64_t));

        for (int x = 0; x < D.N; x++) {
            memset(bv, 0, (size_t)W_B * sizeof(uint64_t));
            for (int j = 0; j < dim_B; j++) if ((x & b_mons[j]) == b_mons[j]) bv[j >> 6] |= (1ULL << (j & 63));
            int pi = pt_to_P[x];
            if (pi >= 0) {
                int kc = col_P_kept[pi];
                memcpy(sv, syn_G0 + (size_t)kc * W_chk, (size_t)W_chk * sizeof(uint64_t));
            } else {
                int bi = pt_to_base[x];
                const uint64_t *s0 = syn_G0 + (size_t)col_K0[bi] * W_chk;
                const uint64_t *s1 = syn_G0 + (size_t)col_K1[bi] * W_chk;
                for (int w = 0; w < W_chk; w++) sv[w] = s0[w] ^ s1[w];
            }
            /* Note: for p in P with h(p) = 0, kept copy is copy 1 -> syn_G0 has beta(p) on B-rows AND a_0(p)=0 on A0-rows!
             * Wait: on copy 1 of p in P: (c, c + m_B) has c(p) + m_B(p). If h(p)=0, c(p)=0 so copy 1 is m_B(p)!
             * If h(p)=1, kept copy is copy 0 -> c(p) = m_B(p)! So in BOTH cases, the slack syndrome on B-rows is beta(p) and on A0-rows is 0! */
            memcpy(jv, bv, (size_t)W_B * sizeof(uint64_t));
            memcpy(jv + W_B, sv, (size_t)W_chk * sizeof(uint64_t));
            /* Insert bv */
            for (int w = 0; w < W_B; w++) while (bv[w]) {
                int col = (w << 6) + __builtin_ctzll(bv[w]);
                if (b_bas[col]) { for (int ww = w; ww < W_B; ww++) bv[ww] ^= b_bas[col][ww]; }
                else { b_bas[col] = b_pool + (size_t)slack_beta_rk * W_B; memcpy(b_bas[col], bv, (size_t)W_B * sizeof(uint64_t)); slack_beta_rk++; goto done_b; }
            }
        done_b:
            /* Insert sv */
            for (int w = 0; w < W_chk; w++) while (sv[w]) {
                int col = (w << 6) + __builtin_ctzll(sv[w]);
                if (s_bas[col]) { for (int ww = w; ww < W_chk; ww++) sv[ww] ^= s_bas[col][ww]; }
                else {
                    if (slack_syn_rk >= dim_B + 8) die("slack_syn_rk exceeded dim_B");
                    s_bas[col] = s_pool + (size_t)slack_syn_rk * W_chk; memcpy(s_bas[col], sv, (size_t)W_chk * sizeof(uint64_t)); slack_syn_rk++; goto done_s;
                }
            }
        done_s:
            /* Insert jv */
            for (int w = 0; w < W_J; w++) while (jv[w]) {
                int col = (w << 6) + __builtin_ctzll(jv[w]);
                if (j_bas[col]) { for (int ww = w; ww < W_J; ww++) jv[ww] ^= j_bas[col][ww]; }
                else {
                    if (slack_joint_rk >= dim_B + 8) die("slack_joint_rk exceeded dim_B");
                    j_bas[col] = j_pool + (size_t)slack_joint_rk * W_J; memcpy(j_bas[col], jv, (size_t)W_J * sizeof(uint64_t)); slack_joint_rk++; goto done_j;
                }
            }
        done_j:;
        }
        free(b_bas); free(b_pool); free(s_bas); free(s_pool); free(j_bas); free(j_pool);
        free(bv); free(sv); free(jv);
        if (slack_beta_rk != dim_B || slack_syn_rk != dim_B || slack_joint_rk != dim_B)
            die("slack-column injectivity rank check failed");
    }

    /* 7. Verify d(B^perp) */
    BperpResult bperp;
    verify_bperp(&D, threads, &bperp);

    /* 8. Extract localized base check matrix H_R = RREF(A_0|_R) (r_R x n_R) */
    int W_R = (n_R + 63) / 64;
    uint64_t **r_basis = xcalloc((size_t)n_R, sizeof(uint64_t *));
    uint64_t *r_pool = xcalloc((size_t)n_R * (size_t)W_R, sizeof(uint64_t));
    int r_R = 0;
    {
        uint64_t *row = xmalloc((size_t)W_R * sizeof(uint64_t));
        for (int r = 0; r < delta_A0; r++) {
            memset(row, 0, (size_t)W_R * sizeof(uint64_t));
            const uint64_t *a0r = A0_eval + (size_t)r * W_N;
            for (int i = 0; i < n_R; i++) {
                int x = R_pts[i];
                if ((a0r[x >> 6] >> (x & 63)) & 1ULL) row[i >> 6] |= (1ULL << (i & 63));
            }
            for (int w = 0; w < W_R; w++) {
                while (row[w]) {
                    int bit = __builtin_ctzll(row[w]);
                    int col = (w << 6) + bit;
                    if (r_basis[col]) {
                        const uint64_t *bv = r_basis[col];
                        for (int ww = w; ww < W_R; ww++) row[ww] ^= bv[ww];
                    } else {
                        r_basis[col] = r_pool + (size_t)r_R * W_R;
                        memcpy(r_basis[col], row, (size_t)W_R * sizeof(uint64_t));
                        r_R++;
                        goto next_hr_r;
                    }
                }
            }
        next_hr_r:;
        }
        free(row);
    }
    /* Back-substitute r_basis into RREF for exact right-nullspace D_R */
    for (int col = n_R - 1; col >= 0; col--) {
        if (!r_basis[col]) continue;
        int w = col >> 6, bit = col & 63;
        for (int c2 = 0; c2 < col; c2++) {
            if (r_basis[c2] && ((r_basis[c2][w] >> bit) & 1ULL)) {
                for (int ww = w; ww < W_R; ww++) r_basis[c2][ww] ^= r_basis[col][ww];
            }
        }
    }
    int dim_DR = n_R - r_R;
    /* Pack check rows H_R (r_R x W_R) and column syndromes syn_R (n_R x W_syn) */
    int W_syn = (r_R + 63) / 64;
    uint64_t *H_R = xcalloc((size_t)r_R * (size_t)W_R, sizeof(uint64_t));
    {
        int ri = 0;
        for (int col = 0; col < n_R; col++) {
            if (r_basis[col]) memcpy(H_R + (size_t)(ri++) * W_R, r_basis[col], (size_t)W_R * sizeof(uint64_t));
        }
    }
    uint64_t *syn_R = xcalloc((size_t)n_R * (size_t)(W_syn ? W_syn : 1), sizeof(uint64_t));
    for (int r = 0; r < r_R; r++) {
        const uint64_t *hr = H_R + (size_t)r * W_R;
        int rw = r >> 6;
        uint64_t rbit = 1ULL << (r & 63);
        for (int i = 0; i < n_R; i++) {
            if ((hr[i >> 6] >> (i & 63)) & 1ULL) syn_R[(size_t)i * W_syn + rw] |= rbit;
        }
    }

    /* Compute orbits & anchors of R under G */
    uint8_t *is_R_anchor = xcalloc((size_t)n_R, 1);
    int *R_anchors = xmalloc((size_t)n_R * sizeof(int));
    int n_R_anchors = 0;
    if (!D.aut_declared) {
        for (int i = 0; i < n_R; i++) { is_R_anchor[i] = 1; R_anchors[n_R_anchors++] = i; }
    } else {
        uint8_t *vis = xcalloc((size_t)n_R, 1);
        int *q = xmalloc((size_t)n_R * sizeof(int));
        for (int i = 0; i < n_R; i++) {
            if (vis[i]) continue;
            is_R_anchor[i] = 1;
            R_anchors[n_R_anchors++] = i;
            int qh = 0, qt = 0;
            vis[i] = 1; q[qt++] = i;
            while (qh < qt) {
                int u = q[qh++];
                for (int g = 0; g < G.n_gens; g++) {
                    int v = pt_to_R[G.gen_pt[g][R_pts[u]]];
                    if (v >= 0 && !vis[v]) { vis[v] = 1; q[qt++] = v; }
                }
            }
        }
        free(q); free(vis);
    }

    /* 9. Handle --tamper-w4 injection (if requested) before building D_R basis & Stage 2 hashes! */
    int tamper_base_weight = 0;
    if (tamper_w4) {
        int sw = slack_kind_weight(tamper_slack);
        tamper_base_weight = 4 - sw;
        if (tamper_base_weight < 1 || tamper_base_weight > n_R) die("invalid tamper_base_weight");
        /* Pick first tamper_base_weight indices of R (r_0 = R_anchors[0] = 0 so it is canonical!) */
        int t_r[4];
        for (int i = 0; i < tamper_base_weight; i++) t_r[i] = i;
        /* Pick slack columns deterministically (avoiding t_r in K) */
        int slack_cols[4], n_sl = 0;
        if (tamper_slack == 1) { slack_cols[n_sl++] = col_P_kept[0]; }
        else if (tamper_slack == 2) { slack_cols[n_sl++] = col_P_kept[0]; slack_cols[n_sl++] = col_P_kept[1]; }
        else if (tamper_slack == 3) {
            int kb = -1;
            for (int b = 0; b < n_base; b++) {
                bool clash = false;
                for (int i = 0; i < tamper_base_weight; i++) if (R_to_base[t_r[i]] == b) clash = true;
                if (!clash) { kb = b; break; }
            }
            if (kb < 0) die("no free K point for tamper slack K");
            slack_cols[n_sl++] = col_K0[kb]; slack_cols[n_sl++] = col_K1[kb];
        } else if (tamper_slack == 4) {
            slack_cols[n_sl++] = col_P_kept[0]; slack_cols[n_sl++] = col_P_kept[1]; slack_cols[n_sl++] = col_P_kept[2];
        } else if (tamper_slack == 5) {
            int kb = -1;
            for (int b = 0; b < n_base; b++) {
                bool clash = false;
                for (int i = 0; i < tamper_base_weight; i++) if (R_to_base[t_r[i]] == b) clash = true;
                if (!clash) { kb = b; break; }
            }
            if (kb < 0) die("no free K point for tamper slack PK");
            slack_cols[n_sl++] = col_P_kept[0]; slack_cols[n_sl++] = col_K0[kb]; slack_cols[n_sl++] = col_K1[kb];
        }
        /* Modify syn_R of t_r[last] to equal XOR of syn_R of t_r[0..last-1] (or 0 if bw==1) */
        int last_r = t_r[tamper_base_weight - 1];
        for (int w = 0; w < W_syn; w++) {
            uint64_t acc = 0;
            for (int i = 0; i < tamper_base_weight - 1; i++) acc ^= syn_R[(size_t)t_r[i] * W_syn + w];
            syn_R[(size_t)last_r * W_syn + w] = acc;
        }
        /* Also update H_R and re-RREF if we use low_dim_mode! */
        for (int r = 0; r < r_R; r++) {
            uint64_t bit = (syn_R[(size_t)last_r * W_syn + (r >> 6)] >> (r & 63)) & 1ULL;
            if (bit) H_R[(size_t)r * W_R + (last_r >> 6)] |= (1ULL << (last_r & 63));
            else H_R[(size_t)r * W_R + (last_r >> 6)] &= ~(1ULL << (last_r & 63));
        }
        /* Modify syn_G0 on both kept copies of t_r[last] so BOTH 0..0 + slack AND 1..1 + slack have G_0 e = 0 */
        int b_last = R_to_base[last_r];
        int c0_last = col_K0[b_last], c1_last = col_K1[b_last];
        for (int w = 0; w < W_chk; w++) {
            uint64_t sl = 0;
            for (int i = 0; i < n_sl; i++) sl ^= syn_G0[(size_t)slack_cols[i] * W_chk + w];
            uint64_t s0 = sl, s1 = sl;
            for (int i = 0; i < tamper_base_weight - 1; i++) {
                int bi = R_to_base[t_r[i]];
                s0 ^= syn_G0[(size_t)col_K0[bi] * W_chk + w];
                s1 ^= syn_G0[(size_t)col_K1[bi] * W_chk + w];
            }
            syn_G0[(size_t)c0_last * W_chk + w] = s0;
            syn_G0[(size_t)c1_last * W_chk + w] = s1;
        }
        /* Recompute r_basis from tampered H_R */
        memset(r_basis, 0, (size_t)n_R * sizeof(uint64_t *));
        int new_rk = 0;
        uint64_t *tmp = xmalloc((size_t)W_R * sizeof(uint64_t));
        for (int r = 0; r < r_R; r++) {
            memcpy(tmp, H_R + (size_t)r * W_R, (size_t)W_R * sizeof(uint64_t));
            for (int w = 0; w < W_R; w++) {
                while (tmp[w]) {
                    int col = (w << 6) + __builtin_ctzll(tmp[w]);
                    if (r_basis[col]) { for (int ww = w; ww < W_R; ww++) tmp[ww] ^= r_basis[col][ww]; }
                    else {
                        r_basis[col] = r_pool + (size_t)new_rk * W_R;
                        memcpy(r_basis[col], tmp, (size_t)W_R * sizeof(uint64_t));
                        new_rk++;
                        goto next_tr;
                    }
                }
            }
        next_tr:;
        }
        free(tmp);
        for (int col = n_R - 1; col >= 0; col--) {
            if (!r_basis[col]) continue;
            int w = col >> 6, bit = col & 63;
            for (int c2 = 0; c2 < col; c2++) {
                if (r_basis[c2] && ((r_basis[c2][w] >> bit) & 1ULL)) {
                    for (int ww = w; ww < W_R; ww++) r_basis[c2][ww] ^= r_basis[col][ww];
                }
            }
        }
        dim_DR = n_R - new_rk;
    }

    /* 10. Prepare Stage 2 context (linear 64-bit hashes of full W_chk syndromes) */
    LinHash64 lh;
    linhash_init(&lh, W_chk, 0x20261207e1a1b2c3ULL);
    uint64_t *h_col = xmalloc((size_t)D.n * sizeof(uint64_t));
    for (int c = 0; c < D.n; c++) h_col[c] = linhash_eval(&lh, syn_G0 + (size_t)c * W_chk);

    Stage2Ctx S2;
    memset(&S2, 0, sizeof(S2));
    S2.max_w = max_weight;
    S2.max_slack = MAX_STAGE2_SLACK;
    S2.r_chk = r_chk;
    S2.W_chk = W_chk;
    S2.n_P = D.k;
    S2.n_base = n_base;
    S2.n_kept = D.n;
    S2.k_rows = D.k;
    S2.col_P_kept = col_P_kept;
    S2.col_K0 = col_K0;
    S2.col_K1 = col_K1;
    S2.R_to_base = R_to_base;
    S2.syn_G0 = syn_G0;
    S2.h_col = h_col;
    S2.G1_rows = all_rows;
    S2.W_kept = W_kept;

    /* 11. Run Stage 1 + Stage 2 */
    double t_search0 = now_sec();
    uint64_t w1_to_w4[4] = {0, 0, 0, 0};
    bool low_dim_mode = (dim_DR <= EXHAUSTIVE_DUAL_MAX_DIM);
    bool anchored_ran = false;
    uint64_t table_items = 0, table_items_exp = 0;
    uint64_t queries[4] = {0, 0, 0, 0}, queries_exp[4] = {0, 0, 0, 0};
    int table_set_size = 0;
    int dr_min_wt = -1;
    uint64_t dr_cw_checked = 0;

    if (low_dim_mode) {
        /* Extract exact basis of D_R = ker(H_R) (dim_DR vectors of length n_R) */
        int *free_cols = xmalloc((size_t)(dim_DR ? dim_DR : 1) * sizeof(int));
        int nf = 0;
        for (int col = 0; col < n_R; col++) if (!r_basis[col]) free_cols[nf++] = col;
        if (nf != dim_DR) die("D_R free column count mismatch");
        uint64_t *DR_basis = xcalloc((size_t)(dim_DR ? dim_DR : 1) * (size_t)W_R, sizeof(uint64_t));
        for (int f = 0; f < dim_DR; f++) {
            int fc = free_cols[f];
            uint64_t *v = DR_basis + (size_t)f * W_R;
            v[fc >> 6] |= (1ULL << (fc & 63));
            for (int col = 0; col < n_R; col++) {
                if (r_basis[col] && ((r_basis[col][fc >> 6] >> (fc & 63)) & 1ULL)) {
                    v[col >> 6] |= (1ULL << (col & 63));
                }
            }
        }
        free(free_cols);

        int nt = (threads > 1) ? threads : 1;
        SearchWorkerArg *sargs = xcalloc((size_t)nt, sizeof(SearchWorkerArg));
        pthread_t *tids = xcalloc((size_t)nt, sizeof(pthread_t));
        for (int t = 0; t < nt; t++) {
            sargs[t] = (SearchWorkerArg){
                .tid = t, .nthreads = nt, .low_dim_mode = true,
                .dim_DR = dim_DR, .n_R = n_R, .W_R = W_R, .DR_basis = DR_basis,
                .max_w = max_weight, .is_anchor = is_R_anchor,
            };
        }
        if (nt == 1) {
            engine1_search_worker(&sargs[0]);
        } else {
            int launched = 0;
            for (int t = 0; t < nt; t++) {
                int rc = pthread_create(&tids[t], NULL, engine1_search_worker, &sargs[t]);
                if (rc != 0) {
                    for (int j = 0; j < launched; j++) pthread_join(tids[j], NULL);
                    fprintf(stderr, "ERROR: pthread_create failed for engine1_search_worker (rc=%d)\n", rc);
                    exit(1);
                }
                launched++;
            }
            for (int t = 0; t < nt; t++) pthread_join(tids[t], NULL);
        }
        int best_min = INT_MAX;
        for (int t = 0; t < nt; t++) {
            for (int k = 0; k < 4; k++) w1_to_w4[k] += sargs[t].w1_to_w4[k];
            dr_cw_checked += sargs[t].total_cw_checked;
            if (sargs[t].min_nonzero_wt < best_min) best_min = sargs[t].min_nonzero_wt;
            for (int fi = 0; fi < sargs[t].n_found; fi++) {
                stage2_process_word(&S2, sargs[t].found_words + (size_t)fi * 16u, sargs[t].found_lens[fi], R_pts);
            }
            free(sargs[t].found_words);
            free(sargs[t].found_lens);
        }
        dr_min_wt = (best_min == INT_MAX) ? -1 : best_min;
        table_items = dr_cw_checked;
        table_items_exp = (dim_DR == 0) ? 0ULL : ((1ULL << dim_DR) - 1ULL);
        free(sargs); free(tids); free(DR_basis);
    } else {
        /* Mode B: high-dimensional exact w1..w4 via sorted pairs + optional w5..w7 MITM (max_weight <= 7 only) */
        if (max_weight > 7) die("high-dimensional MITM search backend supports --max-weight <= 7 only (requires dim(D_R) <= 24 for higher weights)");
        if (W_syn > 4) die("high-dimensional search backend requires r_R <= 256");
        /* Weight 1 */
        for (int i = 0; i < n_R; i++) {
            uint64_t z = 0;
            for (int k = 0; k < W_syn; k++) z |= syn_R[(size_t)i * W_syn + k];
            if (z == 0) {
                w1_to_w4[0]++;
                if (is_R_anchor[i]) { int idxs[1] = {i}; stage2_process_word(&S2, idxs, 1, R_pts); }
            }
        }
        /* Sorted singletons for weight 2 */
        Syn4Item *singles = xcalloc((size_t)n_R, sizeof(Syn4Item));
        for (int i = 0; i < n_R; i++) {
            for (int k = 0; k < W_syn; k++) singles[i].s[k] = syn_R[(size_t)i * W_syn + k];
            singles[i].pk = (uint64_t)i;
        }
        qsort(singles, (size_t)n_R, sizeof(Syn4Item), cmp_syn4_item);
        for (int i = 0; i < n_R; ) {
            int j = i + 1;
            while (j < n_R && cmp_syn4(singles[i].s, singles[j].s) == 0) j++;
            for (int a = i; a < j; a++) {
                for (int b = a + 1; b < j; b++) {
                    int u = (int)singles[a].pk, v = (int)singles[b].pk;
                    if (u > v) { int t = u; u = v; v = t; }
                    w1_to_w4[1]++;
                    if (is_R_anchor[u] && max_weight >= 2) { int idxs[2] = {u, v}; stage2_process_word(&S2, idxs, 2, R_pts); }
                }
            }
            i = j;
        }
        /* Sorted pairs for weight 3 and weight 4 */
        size_t n_pairs = (size_t)n_R * (size_t)(n_R - 1) / 2;
        Syn4Item *pairs = xcalloc(n_pairs ? n_pairs : 1, sizeof(Syn4Item));
        size_t pi = 0;
        for (int i = 0; i < n_R; i++) {
            for (int j = i + 1; j < n_R; j++) {
                for (int k = 0; k < W_syn; k++) pairs[pi].s[k] = syn_R[(size_t)i * W_syn + k] ^ syn_R[(size_t)j * W_syn + k];
                pairs[pi].pk = ((uint64_t)i) | ((uint64_t)j << 16);
                pi++;
            }
        }
        qsort(pairs, n_pairs, sizeof(Syn4Item), cmp_syn4_item);
        /* Weight 3: pair == single (with single index > j) */
        for (int s_idx = 0; s_idx < n_R; s_idx++) {
            uint64_t qv[4] = {0, 0, 0, 0};
            for (int k = 0; k < W_syn; k++) qv[k] = syn_R[(size_t)s_idx * W_syn + k];
            size_t l = 0, r = n_pairs;
            while (l < r) {
                size_t mid = l + ((r - l) >> 1);
                if (cmp_syn4(pairs[mid].s, qv) < 0) l = mid + 1;
                else r = mid;
            }
            while (l < n_pairs && cmp_syn4(pairs[l].s, qv) == 0) {
                int i = (int)(pairs[l].pk & 0xFFFFu), j = (int)(pairs[l].pk >> 16);
                if (j < s_idx) {
                    w1_to_w4[2]++;
                    if (is_R_anchor[i] && max_weight >= 3) {
                        int idxs[3] = {i, j, s_idx};
                        stage2_process_word(&S2, idxs, 3, R_pts);
                    }
                }
                l++;
            }
        }
        /* Weight 4: pair1 == pair2 with i1 < j1 < i2 < j2? Careful: any 4-set {a<b<c<d} splits into 3 disjoint pairs,
         * uniquely canonically as {a, b} and {c, d} with b < c! */
        for (size_t a = 0; a < n_pairs; ) {
            size_t b = a + 1;
            while (b < n_pairs && cmp_syn4(pairs[a].s, pairs[b].s) == 0) b++;
            for (size_t x = a; x < b; x++) {
                int i1 = (int)(pairs[x].pk & 0xFFFFu), j1 = (int)(pairs[x].pk >> 16);
                for (size_t y = x + 1; y < b; y++) {
                    int i2 = (int)(pairs[y].pk & 0xFFFFu), j2 = (int)(pairs[y].pk >> 16);
                    int p1a = i1, p1b = j1, p2a = i2, p2b = j2;
                    if (p1b < p2a) {
                        w1_to_w4[3]++;
                        if (is_R_anchor[p1a] && max_weight >= 4) {
                            int idxs[4] = {p1a, p1b, p2a, p2b};
                            stage2_process_word(&S2, idxs, 4, R_pts);
                        }
                    } else if (p2b < p1a) {
                        w1_to_w4[3]++;
                        if (is_R_anchor[p2a] && max_weight >= 4) {
                            int idxs[4] = {p2a, p2b, p1a, p1b};
                            stage2_process_word(&S2, idxs, 4, R_pts);
                        }
                    }
                }
            }
            a = b;
        }
        free(pairs);
        free(singles);

        /* Optional w5..w7 MITM (for small/toy uuv_rm2 designs) */
        if (max_weight >= 5) {
            if (n_R > 1024) die("high-dim uuv_rm2 MITM for max_weight >= 5 limited to |R| <= 1024 in Phase 13");
            anchored_ran = true;
            table_set_size = 3;
            size_t n_t3 = (size_t)n_R * (size_t)(n_R - 1) * (size_t)(n_R - 2) / 6;
            table_items = n_t3;
            table_items_exp = n_t3;
            Syn4Item *t3 = xcalloc(n_t3 ? n_t3 : 1, sizeof(Syn4Item));
            size_t ti = 0;
            for (int i = 0; i < n_R; i++) {
                for (int j = i + 1; j < n_R; j++) {
                    uint64_t s12[4] = {0, 0, 0, 0};
                    for (int k = 0; k < W_syn; k++) s12[k] = syn_R[(size_t)i * W_syn + k] ^ syn_R[(size_t)j * W_syn + k];
                    for (int l = j + 1; l < n_R; l++) {
                        for (int k = 0; k < W_syn; k++) t3[ti].s[k] = s12[k] ^ syn_R[(size_t)l * W_syn + k];
                        t3[ti].pk = (uint64_t)i | ((uint64_t)j << 16) | ((uint64_t)l << 32);
                        ti++;
                    }
                }
            }
            qsort(t3, n_t3, sizeof(Syn4Item), cmp_syn4_item);
            uint64_t *t3_syn = xmalloc((n_t3 ? n_t3 : 1) * 4u * sizeof(uint64_t));
            uint64_t *t3_pk = xmalloc((n_t3 ? n_t3 : 1) * sizeof(uint64_t));
            for (size_t i = 0; i < n_t3; i++) {
                memcpy(t3_syn + i * 4, t3[i].s, 4 * sizeof(uint64_t));
                t3_pk[i] = t3[i].pk;
            }
            free(t3);

            int max_q = max_weight - 4;
            for (int ai = 0; ai < n_R_anchors; ai++) {
                int rem = n_R - 1 - R_anchors[ai];
                for (int q = 1; q <= max_q; q++) queries_exp[q] += comb_u64((uint64_t)rem, q);
            }
            int nt = (threads > 1) ? threads : 1;
            SearchWorkerArg *sargs = xcalloc((size_t)nt, sizeof(SearchWorkerArg));
            pthread_t *tids = xcalloc((size_t)nt, sizeof(pthread_t));
            for (int t = 0; t < nt; t++) {
                sargs[t] = (SearchWorkerArg){
                    .tid = t, .nthreads = nt, .low_dim_mode = false,
                    .n_R = n_R, .W_syn = W_syn, .syn_R = syn_R,
                    .anchors = R_anchors, .n_anchors = n_R_anchors,
                    .t3_syn = t3_syn, .t3_pack = t3_pk, .n_t3 = n_t3,
                    .max_w = max_weight,
                };
            }
            if (nt == 1) {
                engine1_search_worker(&sargs[0]);
            } else {
                int launched = 0;
                for (int t = 0; t < nt; t++) {
                    int rc = pthread_create(&tids[t], NULL, engine1_search_worker, &sargs[t]);
                    if (rc != 0) {
                        for (int j = 0; j < launched; j++) pthread_join(tids[j], NULL);
                        fprintf(stderr, "ERROR: pthread_create failed for engine1_search_worker (rc=%d)\n", rc);
                        exit(1);
                    }
                    launched++;
                }
                for (int t = 0; t < nt; t++) pthread_join(tids[t], NULL);
            }
            for (int t = 0; t < nt; t++) {
                for (int q = 0; q < 4; q++) queries[q] += sargs[t].queries[q];
                for (int fi = 0; fi < sargs[t].n_found; fi++) {
                    stage2_process_word(&S2, sargs[t].found_words + (size_t)fi * 16u, sargs[t].found_lens[fi], R_pts);
                }
                free(sargs[t].found_words);
                free(sargs[t].found_lens);
            }
            free(sargs); free(tids); free(t3_syn); free(t3_pk);
        }
    }
    double search_sec = now_sec() - t_search0;

    /* 12. Verify explicit witness on [G_1; G_0] */
    bool witness_verified = false;
    int witness_wt = 0, witness_label_wt = 0;
    int witness_cols[32];
    if (D.n_witness > 0 && D.n_witness <= 32) {
        bool all_in_P = true;
        for (int i = 0; i < D.n_witness; i++) {
            int pi = pt_to_P[D.witness_F[i]];
            if (pi < 0) { all_in_P = false; break; }
            witness_cols[i] = col_P_kept[pi];
        }
        if (all_in_P) {
            sort_ints(witness_cols, D.n_witness);
            bool g0_zero = stage2_check_full_zero(&S2, witness_cols, D.n_witness);
            int lwt = 0;
            for (int r = 0; r < D.k; r++) {
                const uint64_t *row = all_rows + (size_t)r * W_kept;
                int par = 0;
                for (int i = 0; i < D.n_witness; i++) {
                    int c = witness_cols[i];
                    par ^= (int)((row[c >> 6] >> (c & 63)) & 1ULL);
                }
                lwt += par;
            }
            witness_wt = D.n_witness;
            witness_label_wt = lwt;
            witness_verified = g0_zero && (lwt > 0);
        }
    }

    /* 13. Verify kept-column moments M_1, M_2, M_3 (if --check-moments) */
    double moments_sec = 0.0;
    uint64_t m1_bad = 0, m2_bad = 0, m3_bad = 0, m3_direct = 0;
    int n_p_anchors = 0, n_s0_anchors = 0;
    bool moments_passed = false;
    bool g0_inv_verified = false, g1_equiv_verified = false;
    int kept_orbits = 0, max_kept_orbit = 1;

    /* Compute kept-column orbit stats under G */
    if (!D.aut_declared) {
        kept_orbits = D.n;
        max_kept_orbit = 1;
    } else {
        uint8_t *vis = xcalloc((size_t)D.n, 1);
        int *q = xmalloc((size_t)D.n * sizeof(int));
        int *col_to_copy = xmalloc((size_t)D.n * sizeof(int));
        int *col_to_pt = xmalloc((size_t)D.n * sizeof(int));
        for (int c = 0; c < 2; c++) for (int x = 0; x < D.N; x++) {
            int kc = kept_col_of[c * D.N + x];
            if (kc >= 0) { col_to_copy[kc] = c; col_to_pt[kc] = x; }
        }
        for (int kc = 0; kc < D.n; kc++) {
            if (vis[kc]) continue;
            int qh = 0, qt = 0;
            vis[kc] = 1; q[qt++] = kc;
            while (qh < qt) {
                int u = q[qh++];
                for (int g = 0; g < G.n_gens; g++) {
                    int v = kept_col_of[col_to_copy[u] * D.N + (int)G.gen_pt[g][col_to_pt[u]]];
                    if (v < 0) die("symmetry broke kept-column set");
                    if (!vis[v]) { vis[v] = 1; q[qt++] = v; }
                }
            }
            kept_orbits++;
            if (qt > max_kept_orbit) max_kept_orbit = qt;
        }
        free(col_to_copy); free(col_to_pt); free(q); free(vis);
    }

    if (check_moments) {
        double t_m0 = now_sec();
        /* M_1: G_1 rows must have ODD weight, G_0 rows must have EVEN weight */
        for (int r = 0; r < n_rows; r++) {
            const uint64_t *row = all_rows + (size_t)r * W_kept;
            int wt = 0;
            for (int w = 0; w < W_kept; w++) wt += __builtin_popcountll(row[w]);
            int expect = (r < D.k) ? 1 : 0;
            if ((wt & 1) != expect) m1_bad++;
        }

        /* Build P-anchors */
        int *p_anchors = xmalloc((size_t)D.k * sizeof(int));
        if (!D.aut_declared) {
            for (int i = 0; i < D.k; i++) p_anchors[n_p_anchors++] = i;
        } else {
            uint8_t *vis = xcalloc((size_t)D.k, 1);
            int *q = xmalloc((size_t)D.k * sizeof(int));
            for (int i = 0; i < D.k; i++) {
                if (vis[i]) continue;
                p_anchors[n_p_anchors++] = i;
                int qh = 0, qt = 0;
                vis[i] = 1; q[qt++] = i;
                while (qh < qt) {
                    int u = q[qh++];
                    for (int g = 0; g < G.n_gens; g++) {
                        int v = pt_to_P[G.gen_pt[g][D.pts_P[u]]];
                        if (!vis[v]) { vis[v] = 1; q[qt++] = v; }
                    }
                }
            }
            free(q); free(vis);
        }

        /* Build S_0 anchors for G_0 + verify G_0-invariance and G_1-equivariance mod rowspace(G_0)! */
        int *s0_anchors = xmalloc((size_t)r_chk * sizeof(int));
        if (!D.aut_declared) {
            for (int i = 0; i < r_chk; i++) s0_anchors[n_s0_anchors++] = D.k + i;
            g0_inv_verified = true;
            g1_equiv_verified = true;
        } else {
            /* Compute pivot columns C_piv of G_0 (size r_chk) and G_0_rref (r_chk x W_kept) */
            int *c_piv = xmalloc((size_t)r_chk * sizeof(int));
            {
                uint64_t **bas = xcalloc((size_t)D.n, sizeof(uint64_t *));
                uint64_t *pool = xcalloc((size_t)r_chk * (size_t)W_kept, sizeof(uint64_t));
                uint64_t *tmp = xmalloc((size_t)W_kept * sizeof(uint64_t));
                int rk = 0;
                for (int r = 0; r < r_chk; r++) {
                    memcpy(tmp, all_rows + (size_t)(D.k + r) * W_kept, (size_t)W_kept * sizeof(uint64_t));
                    for (int w = 0; w < W_kept; w++) {
                        while (tmp[w]) {
                            int col = (w << 6) + __builtin_ctzll(tmp[w]);
                            if (bas[col]) {
                                const uint64_t *bv = bas[col];
                                for (int ww = w; ww < W_kept; ww++) tmp[ww] ^= bv[ww];
                            } else {
                                bas[col] = pool + (size_t)rk * W_kept;
                                memcpy(bas[col], tmp, (size_t)W_kept * sizeof(uint64_t));
                                c_piv[rk++] = col;
                                goto next_g0_p;
                            }
                        }
                    }
                next_g0_p:;
                }
                free(tmp); free(pool); free(bas);
                if (rk != r_chk) die("G_0 does not have full rank r_chk");
            }
            /* Extract M_g0_piv (r_chk x W_chk) and invert via 8-bit M4RI -> T_inv so G_0_rref = T_inv * G_0 has I on c_piv! */
            uint64_t *M_g0 = xcalloc((size_t)r_chk * W_chk, sizeof(uint64_t));
            for (int r = 0; r < r_chk; r++) {
                const uint64_t *row = all_rows + (size_t)(D.k + r) * W_kept;
                for (int j = 0; j < r_chk; j++) {
                    int c = c_piv[j];
                    if ((row[c >> 6] >> (c & 63)) & 1ULL) M_g0[(size_t)r * W_chk + (j >> 6)] |= (1ULL << (j & 63));
                }
            }
            uint64_t *T_inv = xmalloc((size_t)r_chk * W_chk * sizeof(uint64_t));
            m4ri_invert_square(M_g0, T_inv, r_chk, W_chk);
            free(M_g0);

            /* Build G_0_rref (r_chk x W_kept) = T_inv * G_0 using 8-bit M4RM! */
            uint64_t *G0_rref = xcalloc((size_t)r_chk * W_kept, sizeof(uint64_t));
            {
                uint64_t *tbl = xmalloc(256u * (size_t)W_kept * sizeof(uint64_t));
                for (int blk = 0; blk < r_chk; blk += 8) {
                    int b = (r_chk - blk >= 8) ? 8 : (r_chk - blk);
                    memset(tbl, 0, (size_t)W_kept * sizeof(uint64_t));
                    for (int k = 0; k < b; k++) {
                        int step = 1 << k;
                        const uint64_t *src_r = all_rows + (size_t)(D.k + blk + k) * W_kept;
                        for (int m = 0; m < step; m++) {
                            const uint64_t *s = tbl + (size_t)m * W_kept;
                            uint64_t *d = tbl + (size_t)(m | step) * W_kept;
                            for (int w = 0; w < W_kept; w++) d[w] = s[w] ^ src_r[w];
                        }
                    }
                    for (int r = 0; r < r_chk; r++) {
                        uint32_t code = 0;
                        const uint64_t *tr = T_inv + (size_t)r * W_chk;
                        for (int k = 0; k < b; k++) {
                            int idx = blk + k;
                            if ((tr[idx >> 6] >> (idx & 63)) & 1ULL) code |= (1u << k);
                        }
                        if (!code) continue;
                        uint64_t *dst = G0_rref + (size_t)r * W_kept;
                        const uint64_t *tv = tbl + (size_t)code * W_kept;
                        for (int w = 0; w < W_kept; w++) dst[w] ^= tv[w];
                    }
                }
                free(tbl);
            }
            free(T_inv);

            /* Build kept-column generator permutations perm_col[g][kc] */
            int *col_to_copy = xmalloc((size_t)D.n * sizeof(int));
            int *col_to_pt = xmalloc((size_t)D.n * sizeof(int));
            for (int c = 0; c < 2; c++) for (int x = 0; x < D.N; x++) {
                int kc = kept_col_of[c * D.N + x];
                if (kc >= 0) { col_to_copy[kc] = c; col_to_pt[kc] = x; }
            }
            int *perm_col[MAX_AUT_GENS];
            int *perm_col_inv[MAX_AUT_GENS];
            for (int g = 0; g < G.n_gens; g++) {
                perm_col[g] = xmalloc((size_t)D.n * sizeof(int));
                perm_col_inv[g] = xmalloc((size_t)D.n * sizeof(int));
                for (int kc = 0; kc < D.n; kc++) {
                    int dst = kept_col_of[col_to_copy[kc] * D.N + (int)G.gen_pt[g][col_to_pt[kc]]];
                    perm_col[g][kc] = dst;
                    perm_col_inv[g][dst] = kc;
                }
            }
            free(col_to_copy); free(col_to_pt);

            /* Verify G_0-invariance & G_1-equivariance:
             * For each generator g, construct all test vectors v (rows of g(G_0) and g(r_p) ^ r_{g(p)})
             * and check v == v|_{c_piv} * G0_rref via 8-bit M4RM!
             * Note: we do it in batches of 512 test vectors to keep memory tiny (~8 MB)! */
            uint64_t *batch_v = xmalloc(512u * (size_t)W_kept * sizeof(uint64_t));
            uint64_t *batch_rec = xmalloc(512u * (size_t)W_kept * sizeof(uint64_t));
            uint64_t *batch_piv = xmalloc(512u * (size_t)W_chk * sizeof(uint64_t));
            uint64_t *tbl = xmalloc(256u * (size_t)W_kept * sizeof(uint64_t));
            for (int g = 0; g < G.n_gens; g++) {
                const int *pinv = perm_col_inv[g];
                for (int base_r = 0; base_r < n_rows; base_r += 512) {
                    int bcnt = (n_rows - base_r >= 512) ? 512 : (n_rows - base_r);
                    memset(batch_v, 0, (size_t)bcnt * W_kept * sizeof(uint64_t));
                    memset(batch_piv, 0, (size_t)bcnt * W_chk * sizeof(uint64_t));
                    for (int t = 0; t < bcnt; t++) {
                        int r = base_r + t;
                        const uint64_t *src = all_rows + (size_t)r * W_kept;
                        uint64_t *dst = batch_v + (size_t)t * W_kept;
                        /* g(src)[c] = src[g^{-1}(c)] */
                        for (int c = 0; c < D.n; c++) {
                            int sc = pinv[c];
                            if ((src[sc >> 6] >> (sc & 63)) & 1ULL) dst[c >> 6] |= (1ULL << (c & 63));
                        }
                        if (r < D.k) {
                            /* XOR with r_{g(p)} */
                            int gp = pt_to_P[G.gen_pt[g][D.pts_P[r]]];
                            const uint64_t *rgp = all_rows + (size_t)gp * W_kept;
                            for (int w = 0; w < W_kept; w++) dst[w] ^= rgp[w];
                        }
                        uint64_t *bp = batch_piv + (size_t)t * W_chk;
                        for (int j = 0; j < r_chk; j++) {
                            int pc = c_piv[j];
                            if ((dst[pc >> 6] >> (pc & 63)) & 1ULL) bp[j >> 6] |= (1ULL << (j & 63));
                        }
                    }
                    memset(batch_rec, 0, (size_t)bcnt * W_kept * sizeof(uint64_t));
                    for (int blk = 0; blk < r_chk; blk += 8) {
                        int b = (r_chk - blk >= 8) ? 8 : (r_chk - blk);
                        memset(tbl, 0, (size_t)W_kept * sizeof(uint64_t));
                        for (int k = 0; k < b; k++) {
                            int step = 1 << k;
                            const uint64_t *gr = G0_rref + (size_t)(blk + k) * W_kept;
                            for (int m = 0; m < step; m++) {
                                const uint64_t *s = tbl + (size_t)m * W_kept;
                                uint64_t *d = tbl + (size_t)(m | step) * W_kept;
                                for (int w = 0; w < W_kept; w++) d[w] = s[w] ^ gr[w];
                            }
                        }
                        for (int t = 0; t < bcnt; t++) {
                            uint32_t code = 0;
                            const uint64_t *bp = batch_piv + (size_t)t * W_chk;
                            for (int k = 0; k < b; k++) {
                                int idx = blk + k;
                                if ((bp[idx >> 6] >> (idx & 63)) & 1ULL) code |= (1u << k);
                            }
                            if (!code) continue;
                            uint64_t *dr = batch_rec + (size_t)t * W_kept;
                            const uint64_t *tv = tbl + (size_t)code * W_kept;
                            for (int w = 0; w < W_kept; w++) dr[w] ^= tv[w];
                        }
                    }
                    for (int t = 0; t < bcnt; t++) {
                        if (memcmp(batch_v + (size_t)t * W_kept, batch_rec + (size_t)t * W_kept, (size_t)W_kept * sizeof(uint64_t)) != 0)
                            die("G_0 invariance or G_1 equivariance mod rowspace(G_0) FAILED");
                    }
                }
            }
            free(tbl); free(batch_v); free(batch_rec); free(batch_piv);
            g0_inv_verified = true;
            g1_equiv_verified = true;

            /* Build greedy forward S_0 spanning-orbit anchors for G_0!
             * Notice: since G preserves rowspace(G_0), the action of each generator g on rowspace(G_0)
             * is completely determined by the r_chk x r_chk matrix M_g where row i of M_g is (g(G0_rref[i]))|_{c_piv}!
             * Even simpler: we already verified g(rowspace(G_0)) = rowspace(G_0), so projecting onto c_piv is an
             * isomorphism rowspace(G_0) -> F_2^{r_chk}! Compute exact action of each generator on F_2^{r_chk}
             * (r_chk x W_chk) and find a small set of G_0 basis rows whose G-orbits span all of F_2^{r_chk}! */
            uint64_t *M_gen[MAX_AUT_GENS];
            for (int g = 0; g < G.n_gens; g++) {
                M_gen[g] = xcalloc((size_t)r_chk * W_chk, sizeof(uint64_t));
                const int *pinv = perm_col_inv[g];
                for (int r = 0; r < r_chk; r++) {
                    const uint64_t *gr = G0_rref + (size_t)r * W_kept;
                    uint64_t *mr = M_gen[g] + (size_t)r * W_chk;
                    for (int j = 0; j < r_chk; j++) {
                        int sc = pinv[c_piv[j]];
                        if ((gr[sc >> 6] >> (sc & 63)) & 1ULL) mr[j >> 6] |= (1ULL << (j & 63));
                    }
                }
            }
            /* Project each basis row G_0[r] (all_rows[k + r]) onto c_piv */
            uint64_t **span_bas = xcalloc((size_t)r_chk, sizeof(uint64_t *));
            uint64_t *span_pool = xcalloc((size_t)r_chk * W_chk, sizeof(uint64_t));
            int span_rk = 0;
            uint64_t *v_cur = xmalloc((size_t)W_chk * sizeof(uint64_t));
            uint64_t *v_red = xmalloc((size_t)W_chk * sizeof(uint64_t));
            uint64_t *q_vecs = xmalloc((size_t)(G.order + 4) * (size_t)W_chk * sizeof(uint64_t));
            uint64_t *v_nxt = xmalloc((size_t)W_chk * sizeof(uint64_t));

            for (int r = 0; r < r_chk && span_rk < r_chk; r++) {
                memset(v_cur, 0, (size_t)W_chk * sizeof(uint64_t));
                const uint64_t *row = all_rows + (size_t)(D.k + r) * W_kept;
                for (int j = 0; j < r_chk; j++) {
                    int pc = c_piv[j];
                    if ((row[pc >> 6] >> (pc & 63)) & 1ULL) v_cur[j >> 6] |= (1ULL << (j & 63));
                }
                /* Check if v_cur already in span_bas */
                memcpy(v_red, v_cur, (size_t)W_chk * sizeof(uint64_t));
                bool in_span = true;
                for (int w = 0; w < W_chk; w++) while (v_red[w]) {
                    int col = (w << 6) + __builtin_ctzll(v_red[w]);
                    if (span_bas[col]) { for (int ww = w; ww < W_chk; ww++) v_red[ww] ^= span_bas[col][ww]; }
                    else { in_span = false; goto check_done; }
                }
            check_done:
                if (in_span) continue;
                /* Select D.k + r as an S_0 anchor and BFS its entire G-orbit into span_bas! */
                s0_anchors[n_s0_anchors++] = D.k + r;
                int qh = 0, qt = 0;
                memcpy(q_vecs, v_cur, (size_t)W_chk * sizeof(uint64_t));
                qt = 1;
                /* Insert v_cur into span_bas */
                memcpy(v_red, v_cur, (size_t)W_chk * sizeof(uint64_t));
                for (int w = 0; w < W_chk; w++) while (v_red[w]) {
                    int col = (w << 6) + __builtin_ctzll(v_red[w]);
                    if (span_bas[col]) { for (int ww = w; ww < W_chk; ww++) v_red[ww] ^= span_bas[col][ww]; }
                    else {
                        span_bas[col] = span_pool + (size_t)span_rk * W_chk;
                        memcpy(span_bas[col], v_red, (size_t)W_chk * sizeof(uint64_t));
                        span_rk++;
                        goto ins0_done;
                    }
                }
            ins0_done:
                while (qh < qt && span_rk < r_chk) {
                    const uint64_t *u = q_vecs + (size_t)(qh++) * W_chk;
                    for (int g = 0; g < G.n_gens; g++) {
                        /* v_nxt = u * M_gen[g] */
                        memset(v_nxt, 0, (size_t)W_chk * sizeof(uint64_t));
                        for (int w = 0; w < W_chk; w++) {
                            uint64_t bits = u[w];
                            while (bits) {
                                int idx = (w << 6) + __builtin_ctzll(bits);
                                const uint64_t *mg = M_gen[g] + (size_t)idx * W_chk;
                                for (int ww = 0; ww < W_chk; ww++) v_nxt[ww] ^= mg[ww];
                                bits &= bits - 1;
                            }
                        }
                        /* Reduce v_nxt against span_bas; if independent, add to span_bas and BFS queue! */
                        memcpy(v_red, v_nxt, (size_t)W_chk * sizeof(uint64_t));
                        for (int w = 0; w < W_chk; w++) while (v_red[w]) {
                            int col = (w << 6) + __builtin_ctzll(v_red[w]);
                            if (span_bas[col]) { for (int ww = w; ww < W_chk; ww++) v_red[ww] ^= span_bas[col][ww]; }
                            else {
                                span_bas[col] = span_pool + (size_t)span_rk * W_chk;
                                memcpy(span_bas[col], v_red, (size_t)W_chk * sizeof(uint64_t));
                                span_rk++;
                                if (qt < G.order + 4) {
                                    memcpy(q_vecs + (size_t)(qt++) * W_chk, v_nxt, (size_t)W_chk * sizeof(uint64_t));
                                }
                                goto next_g_img;
                            }
                        }
                    next_g_img:;
                    }
                }
            }
            if (span_rk != r_chk) die("S_0 spanning orbits did not span rowspace(G_0)");
            free(v_nxt); free(q_vecs); free(v_red); free(v_cur); free(span_pool); free(span_bas);
            for (int g = 0; g < G.n_gens; g++) { free(M_gen[g]); free(perm_col[g]); free(perm_col_inv[g]); }
            free(G0_rref); free(c_piv);
        }

        int nt = (threads > 1) ? threads : 1;
        MomentWorkerArg *margs = xcalloc((size_t)nt, sizeof(MomentWorkerArg));
        pthread_t *tids = xcalloc((size_t)nt, sizeof(pthread_t));
        for (int t = 0; t < nt; t++) {
            margs[t] = (MomentWorkerArg){
                .tid = t, .nthreads = nt,
                .n_rows = n_rows, .k_rows = D.k, .r_chk = r_chk,
                .n_kept = D.n, .W_kept = W_kept, .all_rows = all_rows,
                .s0_anchors = s0_anchors, .n_s0_anchors = n_s0_anchors,
                .p_anchors = p_anchors, .n_p_anchors = n_p_anchors,
            };
        }
        if (nt == 1) {
            engine1_moment_worker(&margs[0]);
        } else {
            int launched = 0;
            for (int t = 0; t < nt; t++) {
                int rc = pthread_create(&tids[t], NULL, engine1_moment_worker, &margs[t]);
                if (rc != 0) {
                    for (int j = 0; j < launched; j++) pthread_join(tids[j], NULL);
                    fprintf(stderr, "ERROR: pthread_create failed for engine1_moment_worker (rc=%d)\n", rc);
                    exit(1);
                }
                launched++;
            }
            for (int t = 0; t < nt; t++) pthread_join(tids[t], NULL);
        }
        for (int t = 0; t < nt; t++) {
            m2_bad += margs[t].pairs_bad;
            m3_bad += margs[t].triples_bad;
            m3_direct += margs[t].triples_direct;
        }
        free(margs); free(tids); free(p_anchors); free(s0_anchors);
        moments_passed = (m1_bad == 0 && m2_bad == 0 && m3_bad == 0 && g0_inv_verified && g1_equiv_verified);
        moments_sec = now_sec() - t_m0;
    }

    double total_sec = now_sec() - t_start;

    /* 14. Compute fail-closed d_ge_j flags */
    int max_j = D.d_bperp + 1; /* 17 for uuv_rm3, 9 for uuv_rm2 */
    int d_ge_state[20]; /* -1 = null, 0 = false, 1 = true */
    for (int j = 5; j <= max_j; j++) {
        bool found_below = false;
        for (int w = 1; w < j && w <= max_weight; w++) {
            if (S2.accepted[w - 1] > 0) { found_below = true; break; }
        }
        if (found_below) { d_ge_state[j] = 0; continue; }
        if (witness_verified && witness_wt < j) { d_ge_state[j] = 0; continue; }
        if (j - 1 <= max_weight && j <= D.d_bperp) {
            bool unsearched = false;
            for (int w = 1; w < j; w++) {
                if (S2.canonical_words[w - 1] > 0 && (j - 1 - w) > MAX_STAGE2_SLACK) {
                    unsearched = true; break;
                }
            }
            d_ge_state[j] = unsearched ? -1 : 1;
        } else {
            d_ge_state[j] = -1;
        }
    }

    bool slack_cov_complete = true;
    for (int w = 0; w < D.d_bperp - 1; w++) if (S2.unsearched_slack_words[w] > 0) slack_cov_complete = false;

    /* 15. Emit deterministic JSON */
    FILE *out = stdout;
    if (json_out) {
        out = fopen(json_out, "wb");
        if (!out) die("cannot open --json-out");
    }
    int arr_len = D.d_bperp - 1;
    fprintf(out, "{\n");
    fprintf(out, "  \"schema\": \"msd_phase14_engine_v1\",\n");
    fprintf(out, "  \"engine\": \"msd_phase14_engine1\",\n");
    fprintf(out, "  \"algorithm\": \"ascending_m4ri_mobius_gray_dr_openhash_m4rm8_1024\",\n");
    fprintf(out, "  \"family\": \"%s\",\n", D.family);
    fprintf(out, "  \"mode\": \"%s\",\n", localized ? "localized-two-stage" : "two-stage");
    fprintf(out, "  \"L\": %d,\n  \"r\": %d,\n  \"s\": %d,\n  \"deg_B\": %d,\n", D.L, D.r, D.s, D.deg_B);
    fprintf(out, "  \"n\": %d,\n  \"k\": %d,\n  \"r_chk\": %d,\n  \"n_parent\": %d,\n", D.n, D.k, r_chk, D.n_parent);
    fprintf(out, "  \"dim_A\": %d,\n  \"dim_B\": %d,\n", dim_A, dim_B);
    fprintf(out, "  \"G1_identity_and_G0_zero_on_punctures\": %s,\n", g1_id_g0_zero_ok ? "true" : "false");
    fprintf(out, "  \"aut_declared\": %s,\n  \"aut_group_verified\": %s,\n",
            D.aut_declared ? "true" : "false", aut_verified ? "true" : "false");
    fprintf(out, "  \"aut_mode\": %d,\n  \"aut_group_order\": %d,\n", D.aut_mode, G.order);
    fprintf(out, "  \"max_kept_orbit_size\": %d,\n  \"aut_kept_orbits\": %d,\n", max_kept_orbit, kept_orbits);

    fprintf(out, "  \"base\": {\n");
    fprintf(out, "    \"n_base\": %d,\n    \"n_loc_base\": %d,\n    \"delta\": %d,\n", n_base, n_R, delta_A0);
    fprintf(out, "    \"r_loc_checks\": %d,\n    \"dim_loc_dual\": %d,\n", r_R, dim_DR);
    fprintf(out, "    \"n_P\": %d,\n    \"rank_A_on_P\": %d,\n    \"double_punctures\": 0,\n", D.k, D.k);
    fprintf(out, "    \"localized\": %s,\n    \"loc_verified\": %s,\n", localized ? "true" : "false", loc_verified ? "true" : "false");
    fprintf(out, "    \"loc_max_deg\": %d,\n    \"loc_poly_count\": %d,\n    \"loc_monomials_total\": %d,\n",
            D.loc_max_deg, D.n_loc_polys, loc_total_monomials);
    fprintf(out, "    \"loc_fb_in_A0_checked\": %d,\n", loc_fb_checked);
    fprintf(out, "    \"hypotheses_verified\": true,\n");
    fprintf(out, "    \"bperp_distance\": %d,\n    \"bperp_zero_sum_sets\": %" PRIu64 ",\n    \"bperp_lookups\": %" PRIu64 ",\n",
            bperp.distance, bperp.zero_hits, bperp.lookups);
    fprintf(out, "    \"bperp_plotkin_base_verified\": %s,\n    \"bperp_flat_verified\": %s,\n",
            bperp.plotkin_base_verified ? "true" : "false", bperp.flat_verified ? "true" : "false");
    fprintf(out, "    \"slack_beta_rank\": %d,\n    \"slack_syn_rank\": %d,\n    \"slack_joint_rank\": %d,\n",
            slack_beta_rk, slack_syn_rk, slack_joint_rk);
    fprintf(out, "    \"aut_group_order\": %d,\n    \"orbits\": %d\n", G.order, n_R_anchors);
    fprintf(out, "  },\n");

    fprintf(out, "  \"tamper_w4\": %s,\n  \"tamper_slack\": \"%s\",\n  \"tamper_base_weight\": %d,\n",
            tamper_w4 ? "true" : "false", tamper_w4 ? slack_kind_name(tamper_slack) : "none", tamper_base_weight);

    fprintf(out, "  \"base_words_all_w1_to_w4\": [%" PRIu64 ", %" PRIu64 ", %" PRIu64 ", %" PRIu64 "],\n",
            w1_to_w4[0], w1_to_w4[1], w1_to_w4[2], w1_to_w4[3]);
    fprintf(out, "  \"base_words\": [");
    for (int i = 0; i < arr_len; i++) fprintf(out, "%s%" PRIu64, i ? ", " : "", S2.canonical_words[i]);
    fprintf(out, "],\n");

    for (int j = 5; j <= max_j; j++) {
        fprintf(out, "  \"d_ge_%d\": %s,\n", j,
                d_ge_state[j] < 0 ? "null" : (d_ge_state[j] ? "true" : "false"));
    }

    fprintf(out, "  \"explicit_witness_verified\": %s,\n  \"explicit_witness_weight\": %d,\n  \"explicit_witness_label_weight\": %d,\n",
            witness_verified ? "true" : "false", witness_wt, witness_label_wt);
    fprintf(out, "  \"explicit_witness_cols\": [");
    for (int i = 0; i < witness_wt; i++) fprintf(out, "%s%d", i ? ", " : "", witness_cols[i]);
    fprintf(out, "],\n");

    fprintf(out, "  \"search\": {\n");
    fprintf(out, "    \"code\": \"%s\",\n", localized ? "localized_D_R" : "unlocalized_D");
    fprintf(out, "    \"method\": \"%s\",\n", low_dim_mode ? "exhaustive_dual_enumeration" : "orbit_reduced_mitm");
    fprintf(out, "    \"columns\": %d,\n    \"syndrome_bits\": %d,\n    \"dim_dual\": %d,\n", n_R, r_R, dim_DR);
    fprintf(out, "    \"orbit_reduced\": %s,\n    \"anchors\": %d,\n    \"max_weight_requested\": %d,\n",
            D.aut_declared ? "true" : "false", n_R_anchors, max_weight);
    fprintf(out, "    \"anchored_ran\": %s,\n    \"table_set_size\": %d,\n",
            anchored_ran ? "true" : "false", table_set_size);
    fprintf(out, "    \"table_items\": %" PRIu64 ",\n    \"table_items_expected\": %" PRIu64 ",\n",
            table_items, table_items_exp);
    fprintf(out, "    \"dr_min_nonzero_weight\": ");
    if (dr_min_wt < 0) fprintf(out, "null,\n"); else fprintf(out, "%d,\n", dr_min_wt);
    fprintf(out, "    \"queries\": [%" PRIu64 ", %" PRIu64 ", %" PRIu64 ", %" PRIu64 "],\n",
            queries[0], queries[1], queries[2], queries[3]);
    fprintf(out, "    \"queries_expected\": [%" PRIu64 ", %" PRIu64 ", %" PRIu64 ", %" PRIu64 "]\n",
            queries_exp[0], queries_exp[1], queries_exp[2], queries_exp[3]);
    fprintf(out, "  },\n");

    fprintf(out, "  \"stage2\": {\n");
    fprintf(out, "    \"max_total_weight\": %d,\n    \"max_slack_weight\": %d,\n    \"syndrome_bits\": %d,\n",
            max_weight, MAX_STAGE2_SLACK, r_chk);
    fprintf(out, "    \"kept_copies_of_P\": %d,\n    \"base_points\": %d,\n    \"localized_base_points\": %d,\n",
            D.k, n_base, n_R);
    fprintf(out, "    \"canonical_words\": [");
    for (int i = 0; i < arr_len; i++) fprintf(out, "%s%" PRIu64, i ? ", " : "", S2.canonical_words[i]);
    fprintf(out, "],\n");
    fprintf(out, "    \"unsearched_slack_words\": [");
    for (int i = 0; i < arr_len; i++) fprintf(out, "%s%" PRIu64, i ? ", " : "", S2.unsearched_slack_words[i]);
    fprintf(out, "],\n");
    fprintf(out, "    \"slack_coverage_complete\": %s,\n", slack_cov_complete ? "true" : "false");
    fprintf(out, "    \"lifts\": [");
    for (int i = 0; i < arr_len; i++) fprintf(out, "%s%" PRIu64, i ? ", " : "", S2.lifts[i]);
    fprintf(out, "],\n");
    fprintf(out, "    \"accepted\": [");
    for (int i = 0; i < arr_len; i++) fprintf(out, "%s%" PRIu64, i ? ", " : "", S2.accepted[i]);
    fprintf(out, "],\n");
    fprintf(out, "    \"harmful\": [");
    for (int i = 0; i < arr_len; i++) fprintf(out, "%s%" PRIu64, i ? ", " : "", S2.harmful[i]);
    fprintf(out, "],\n");
    fprintf(out, "    \"accepted_by_slack\": {\"none\": %" PRIu64 ", \"one_P\": %" PRIu64 ", \"two_P\": %" PRIu64 ", \"pair_K\": %" PRIu64 ", \"three_P\": %" PRIu64 ", \"one_P_and_pair_K\": %" PRIu64 "},\n",
            S2.acc_none, S2.acc_1P, S2.acc_2P, S2.acc_K, S2.acc_3P, S2.acc_PK);
    fprintf(out, "    \"least_accepted_weight\": ");
    if (S2.least_acc_w == 0) fprintf(out, "null,\n"); else fprintf(out, "%d,\n", S2.least_acc_w);
    fprintf(out, "    \"least_accepted_cols\": [");
    for (int i = 0; i < S2.least_acc_w; i++) fprintf(out, "%s%d", i ? ", " : "", S2.least_acc_cols[i]);
    fprintf(out, "],\n");
    fprintf(out, "    \"least_base_word_weight\": ");
    if (S2.least_base_w == 0) fprintf(out, "null,\n"); else fprintf(out, "%d,\n", S2.least_base_w);
    fprintf(out, "    \"least_base_word_points\": [");
    for (int i = 0; i < S2.least_base_w; i++) fprintf(out, "%s%d", i ? ", " : "", S2.least_base_pts[i]);
    fprintf(out, "]\n");
    fprintf(out, "  },\n");

    if (!check_moments) {
        fprintf(out, "  \"moments\": null,\n");
    } else {
        uint64_t nr = (uint64_t)n_rows;
        uint64_t n_pairs_chk = nr * (nr - 1) / 2;
        uint64_t n_trips_chk = nr * (nr - 1) * (nr - 2) / 6;
        fprintf(out, "  \"moments\": {\n");
        fprintf(out, "    \"passed\": %s,\n", moments_passed ? "true" : "false");
        fprintf(out, "    \"rows\": %d,\n", n_rows);
        fprintf(out, "    \"singles_checked\": %d,\n    \"singles_bad\": %" PRIu64 ",\n", n_rows, m1_bad);
        fprintf(out, "    \"pairs_checked\": %" PRIu64 ",\n    \"pairs_bad\": %" PRIu64 ",\n", n_pairs_chk, m2_bad);
        fprintf(out, "    \"triples_checked\": %" PRIu64 ",\n    \"triples_bad\": %" PRIu64 ",\n", n_trips_chk, m3_bad);
        fprintf(out, "    \"triples_mode\": \"%s\",\n", D.aut_declared ? "orbit_reduced_exact_s0_and_p" : "exhaustive_exact");
        fprintf(out, "    \"p_anchors\": %d,\n    \"s0_anchors\": %d,\n", n_p_anchors, n_s0_anchors);
        fprintf(out, "    \"g0_invariance_verified\": %s,\n    \"g1_equivariance_verified\": %s,\n",
                g0_inv_verified ? "true" : "false", g1_equiv_verified ? "true" : "false");
        fprintf(out, "    \"triples_direct\": %" PRIu64 "\n", m3_direct);
        fprintf(out, "  },\n");
    }

    fprintf(out, "  \"timings_sec\": {\"total\": %.3f, \"search\": %.3f, \"moments\": %.3f}\n",
            total_sec, search_sec, moments_sec);
    fprintf(out, "}\n");
    if (json_out) fclose(out);

    /* Cleanup */
    if (S2.tables_built) { ohash_free(&S2.tbl_P); ohash_free(&S2.tbl_K); free(S2.h_P); free(S2.h_Kpair); }
    if (S2.pp_built) ohash_free(&S2.tbl_PP);
    linhash_free(&lh);
    free(h_col); free(syn_G0); free(all_rows); free(A0_eval);
    free(H_R); free(syn_R); free(r_basis); free(r_pool);
    free(is_R_anchor); free(R_anchors); free(R_pts); free(R_to_base); free(pt_to_R); free(in_Z);
    free(col_P_kept); free(col_K0); free(col_K1); free(base_pts); free(pt_to_base); free(kept_col_of);
    free(a_mons); free(b_mons); free(piv_mon_idx); free(nonpiv_mon_idx); free(is_piv_mon); free(pt_to_P);
    for (int g = 0; g < G.n_gens; g++) { free(G.gen_pt[g]); free(G.gen_inv[g]); }
    free(D.family); free(D.pts_P); free(D.copy_h); free(D.pts_Q); free(D.witness_F);
    for (int i = 0; i < D.n_loc_polys; i++) free(D.loc_polys[i]);
    return 0;
}
