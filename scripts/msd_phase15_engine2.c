/*
 * msd_phase15_engine2.c -- Independent exact C11 Engine 2 for Phase 15 pure-T MSD certification.
 *
 * Algorithmic profile (independent of Engine 1 at every stage):
 *   - Descending monomial order for A = RM(r, L) and B = RM(deg_B, L) (deg_B in {2, 3}, L <= 18).
 *   - Parallel reverse-order (right-to-left) panel-48 6-bit Gray-code block Gauss-Jordan RREF
 *     for pivot selection and square inversion, plus chunked direct monomial evaluation via
 *     parallel 6-bit Gray-code M4RM for [G_1; G_0] and A_0 (zero Mobius transform).
 *   - Direct monomial-sum evaluation of localization polynomials f_0..f_{m-1} (zero Mobius
 *     transform); parallel reverse row-panel RREF verification of f_i * B <= rowspace(A_0)
 *     and highest-bit reverse-column echelon extraction of D_R (with verified-invertible GF(2)
 *     check scramble on high-dim uuv_rm2 syndromes).
 *   - Union-Find (disjoint-set union) for all orbit decompositions, exact G_0-invariance &
 *     G_1-equivariance via parallel 6-bit Gray-code M4RM, and reverse-order greedy S_0
 *     spanning-orbit basis for G_0 (independent S_0 anchor set).
 *   - Parallel exact d(B^perp) verification: open-addressing hash set for d(RM(2, L)^perp) = 8;
 *     independent reverse-order Plotkin base-case check for d(RM(3, 4)^perp) = d(RM(3, 5)^perp) = 16.
 *   - Stage 1:
 *       * Low-dimensional D_R (dim(D_R) <= 24, including Phase 15 flagship [[472457, 51831, 16]]):
 *         parallel strided binary-counter exhaustive enumeration of all 2^{dim(D_R)} codewords
 *         over reversed column ordering (no Gray code).
 *       * High-dimensional uuv_rm2: open-addressing hash table for w1..w4 + mirrored canonical
 *         order (T < Q < anchor) with hash-table T(3) for w5..w7.
 *   - Stage 2: independent-seed linear 64-bit hash + binary-search sorted tables for slack
 *     classes up to MAX_STAGE2_SLACK = 3 with exact full r_chk-bit G_0 verification on every
 *     match, strict fail-closed tracking of unsearched_slack_words & slack_coverage_complete.
 *   - Moments: exhaustive M_1 and stripe-parallel chunked reversed-row, reversed-column 9-bit
 *     Gray-code row-packed M4RM (512-col stripes, 63 cols/pack) for exhaustive M_2 and exact
 *     G-orbit-reduced M_3 (S_0-anchors + P-anchors).
 *
 *   - Input trust boundary: strict full-document recursive-descent top-level JSON parser enforcing
 *     LF-only NUL-free input, a single top-level object with zero trailing bytes, strict RFC 8259
 *     string/escape validation, duplicate-key rejection, trailing-comma rejection, exact integer
 *     tokens (no floats/booleans/overflows), and a closed top-level schema allowlist.
 *
 * Build:
 *   gcc -std=c11 -pedantic-errors -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined \
 *       -fno-sanitize-recover=all -pthread scripts/msd_phase15_engine2.c -o msd_phase15_engine2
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
#define MAX_L 18
#define EXHAUSTIVE_DUAL_MAX_DIM 24

static void die(const char *msg) {
    fprintf(stderr, "ERROR: %s\n", msg);
    exit(1);
}

static uint64_t now_ms(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) die("clock_gettime failed");
    return (uint64_t)ts.tv_sec * 1000ULL + (uint64_t)(ts.tv_nsec / 1000000L);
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

static uint64_t splitmix64_e2(uint64_t x) {
    x += 0x517cc1b727220a95ULL;
    x = (x ^ (x >> 31)) * 0xd6e8feb86659fd93ULL;
    x = (x ^ (x >> 29)) * 0xa5a3564e27f8862dULL;
    return x ^ (x >> 32);
}

/* ============================================================================
 * Strict full-document recursive-descent top-level JSON parser for design files
 * ============================================================================ */

static char *read_entire_file(const char *path) {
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
        if (buf[i] == '\0') die("NUL byte in design JSON");
    }
    return buf;
}

static bool is_json_ws(unsigned char c) {
    return c == ' ' || c == '\t' || c == '\n';
}

static bool is_json_int_delim(unsigned char c) {
    return c == ',' || c == '}' || c == ']' || is_json_ws(c);
}

static void j_skip_ws(const char **pp) {
    const char *p = *pp;
    while (is_json_ws((unsigned char)*p)) p++;
    *pp = p;
}

static int j_hex_val(unsigned char c) {
    if (c >= '0' && c <= '9') return (int)(c - '0');
    if (c >= 'a' && c <= 'f') return 10 + (int)(c - 'a');
    if (c >= 'A' && c <= 'F') return 10 + (int)(c - 'A');
    return -1;
}

static char *j_parse_string(const char **pp) {
    j_skip_ws(pp);
    const char *p = *pp;
    if (*p != '"') die("expected JSON string");
    p++;
    size_t cap = 64, len = 0;
    char *out = xmalloc(cap);
    while (*p != '\0' && *p != '"') {
        unsigned char uc = (unsigned char)*p;
        if (uc < 0x20u) die("unescaped control character in JSON string");
        if (len + 8 >= cap) {
            cap *= 2;
            out = realloc(out, cap);
            if (!out) die("out of memory");
        }
        if (*p == '\\') {
            p++;
            if (*p == '"') { out[len++] = '"'; p++; }
            else if (*p == '\\') { out[len++] = '\\'; p++; }
            else if (*p == '/') { out[len++] = '/'; p++; }
            else if (*p == 'b') { out[len++] = '\b'; p++; }
            else if (*p == 'f') { out[len++] = '\f'; p++; }
            else if (*p == 'n') { out[len++] = '\n'; p++; }
            else if (*p == 'r') { out[len++] = '\r'; p++; }
            else if (*p == 't') { out[len++] = '\t'; p++; }
            else if (*p == 'u') {
                p++;
                uint32_t cp = 0;
                for (int i = 0; i < 4; i++) {
                    int h = j_hex_val((unsigned char)p[i]);
                    if (h < 0) die("invalid \\uXXXX escape in JSON string");
                    cp = (cp << 4) | (uint32_t)h;
                }
                p += 4;
                if (cp == 0u) die("NUL escape \\u0000 forbidden in JSON string");
                if (cp >= 0xD800u && cp <= 0xDFFFu) die("UTF-16 surrogate escape not supported in design JSON");
                if (cp < 0x80u) {
                    out[len++] = (char)cp;
                } else if (cp < 0x800u) {
                    out[len++] = (char)(0xC0u | (cp >> 6));
                    out[len++] = (char)(0x80u | (cp & 0x3Fu));
                } else {
                    out[len++] = (char)(0xE0u | (cp >> 12));
                    out[len++] = (char)(0x80u | ((cp >> 6) & 0x3Fu));
                    out[len++] = (char)(0x80u | (cp & 0x3Fu));
                }
            } else {
                die("invalid escape sequence in JSON string");
            }
        } else {
            out[len++] = *p++;
        }
    }
    if (*p != '"') die("unterminated JSON string");
    p++;
    out[len] = '\0';
    *pp = p;
    return out;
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

static int j_parse_int(const char **pp) {
    j_skip_ws(pp);
    const char *end = NULL;
    int val = parse_json_int_token(*pp, &end);
    *pp = end;
    return val;
}

static bool parse_strict_int(const char *s, int min_v, int max_v, int *out) {
    if (!s || *s == '\0') return false;
    const char *p = s;
    if (*p == '-') p++;
    if (!isdigit((unsigned char)*p)) return false;
    if (*p == '0' && isdigit((unsigned char)p[1])) return false;
    errno = 0;
    char *end = NULL;
    long long val = strtoll(s, &end, 10);
    if (errno != 0 || end == s || *end != '\0') return false;
    if (val < (long long)min_v || val > (long long)max_v) return false;
    *out = (int)val;
    return true;
}

static int *j_parse_int_array(const char **pp, int *out_n) {
    j_skip_ws(pp);
    const char *p = *pp;
    if (*p != '[') die("expected '['");
    p++;
    j_skip_ws(&p);
    int cap = 64, n = 0;
    int *arr = xmalloc((size_t)cap * sizeof(int));
    if (*p == ']') {
        p++;
        *pp = p;
        *out_n = 0;
        return arr;
    }
    for (;;) {
        const char *end = NULL;
        int val = parse_json_int_token(p, &end);
        if (n == cap) {
            cap *= 2;
            arr = realloc(arr, (size_t)cap * sizeof(int));
            if (!arr) die("out of memory");
        }
        arr[n++] = val;
        p = end;
        j_skip_ws(&p);
        if (*p == ',') {
            p++;
            j_skip_ws(&p);
            if (*p == ']') die("trailing comma in JSON int array");
            continue;
        }
        if (*p == ']') { p++; break; }
        die("malformed JSON array");
    }
    *pp = p;
    *out_n = n;
    return arr;
}

static void j_parse_str_array_discard(const char **pp) {
    j_skip_ws(pp);
    const char *p = *pp;
    if (*p != '[') die("expected '[' for JSON string array");
    p++;
    j_skip_ws(&p);
    if (*p == ']') {
        p++;
        *pp = p;
        return;
    }
    for (;;) {
        char *s = j_parse_string(&p);
        free(s);
        j_skip_ws(&p);
        if (*p == ',') {
            p++;
            j_skip_ws(&p);
            if (*p == ']') die("trailing comma in JSON string array");
            continue;
        }
        if (*p == ']') { p++; break; }
        die("malformed JSON string array");
    }
    *pp = p;
}

static int j_parse_nested_int_arrays(const char **pp, int max_outer, int **out_arrs, int *out_lens) {
    j_skip_ws(pp);
    const char *p = *pp;
    if (*p != '[') die("expected '[' for nested array");
    p++;
    j_skip_ws(&p);
    if (*p == ']') {
        p++;
        *pp = p;
        return 0;
    }
    int cnt = 0;
    for (;;) {
        if (cnt >= max_outer) die("nested array exceeds limit");
        out_arrs[cnt] = j_parse_int_array(&p, &out_lens[cnt]);
        cnt++;
        j_skip_ws(&p);
        if (*p == ',') {
            p++;
            j_skip_ws(&p);
            if (*p == ']') die("trailing comma in nested array");
            continue;
        }
        if (*p == ']') { p++; break; }
        die("malformed nested array");
    }
    *pp = p;
    return cnt;
}

static bool is_meta_str_key(const char *k) {
    return strcmp(k, "schema") == 0 ||
           strcmp(k, "symmetry") == 0 ||
           strcmp(k, "copy_rule") == 0 ||
           strcmp(k, "copy_bits_by_orbit_in_listed_order") == 0;
}

static bool is_meta_int_key(const char *k) {
    return strcmp(k, "target_d") == 0 ||
           strcmp(k, "n") == 0 ||
           strcmp(k, "k") == 0 ||
           strcmp(k, "n_parent") == 0 ||
           strcmp(k, "dim_A") == 0 ||
           strcmp(k, "dim_B") == 0 ||
           strcmp(k, "delta_A0") == 0 ||
           strcmp(k, "r_chk") == 0 ||
           strcmp(k, "n_base") == 0 ||
           strcmp(k, "n_loc_base") == 0 ||
           strcmp(k, "r_loc_checks") == 0 ||
           strcmp(k, "dim_loc_dual") == 0 ||
           strcmp(k, "loc_zero_set_size") == 0 ||
           strcmp(k, "loc_poly_count") == 0;
}

static bool is_meta_int_array_key(const char *k) {
    return strcmp(k, "orbit_sizes_in_listed_order") == 0 ||
           strcmp(k, "P_orbit_min_elements") == 0 ||
           strcmp(k, "R_orbit_min_elements") == 0 ||
           strcmp(k, "R_orbit_sizes_in_listed_order") == 0 ||
           strcmp(k, "P_half0_orbit_min_elements") == 0 ||
           strcmp(k, "P_half1_orbit_min_elements") == 0 ||
           strcmp(k, "R_half0_orbit_min_elements") == 0 ||
           strcmp(k, "R_half1_orbit_min_elements") == 0 ||
           strcmp(k, "half0_orbit_min_elements") == 0 ||
           strcmp(k, "half1_orbit_min_elements") == 0;
}

/* ============================================================================
 * Design & Union-Find Symmetry Group
 * ============================================================================ */

typedef struct {
    char *family;
    int L, r, s, deg_B, d_bperp;
    int N, n_parent, k, n;
    int *pts_P;
    uint8_t *copy_h;
    int n_Q;
    int *pts_Q;
    int n_witness;
    int *witness_F;
    bool aut_declared;
    int aut_mode;
    int aut_field_bits, gf_poly, aut_mul_g, aut_frobenius;
    int n_bit_gens;
    int bit_gens[MAX_AUT_GENS][MAX_L];
    int loc_max_deg;
    int n_loc_polys;
    int *loc_polys[MAX_LOC_POLYS];
    int loc_poly_lens[MAX_LOC_POLYS];
} Design;

static void load_design(const char *path, Design *D) {
    memset(D, 0, sizeof(*D));
    D->loc_max_deg = -1;
    D->aut_frobenius = 1;
    char *js = read_entire_file(path);
    const char *p = js;

    bool has_family = false, has_L = false, has_r = false, has_P = false, has_h = false;
    bool has_aut_field = false, has_gf_poly = false, has_aut_mul_g = false, has_aut_frob = false, has_aut_bg = false;
    bool has_loc_max_deg = false, has_loc_mon = false, has_loc_polys = false;
    char *hstr = NULL;
    int *bg_arrs[MAX_AUT_GENS], bg_lens[MAX_AUT_GENS];
    int n_bg = 0;

    enum { MAX_TOP_KEYS = 64 };
    char *seen_keys[MAX_TOP_KEYS];
    int n_seen_keys = 0;

    j_skip_ws(&p);
    if (*p != '{') die("design JSON must be a top-level object");
    p++;
    j_skip_ws(&p);
    if (*p != '}') {
        for (;;) {
            char *key = j_parse_string(&p);
            for (int i = 0; i < n_seen_keys; i++) {
                if (strcmp(seen_keys[i], key) == 0) die("duplicate top-level JSON key");
            }
            if (n_seen_keys >= MAX_TOP_KEYS) die("too many top-level JSON keys");
            seen_keys[n_seen_keys++] = key;
            j_skip_ws(&p);
            if (*p != ':') die("expected ':' after JSON object key");
            p++;
            j_skip_ws(&p);

            if (strcmp(key, "family") == 0) {
                D->family = j_parse_string(&p);
                has_family = true;
            } else if (strcmp(key, "L") == 0) {
                D->L = j_parse_int(&p);
                has_L = true;
            } else if (strcmp(key, "r") == 0) {
                D->r = j_parse_int(&p);
                has_r = true;
            } else if (strcmp(key, "s") == 0) {
                D->s = j_parse_int(&p);
            } else if (strcmp(key, "points_P") == 0) {
                D->pts_P = j_parse_int_array(&p, &D->k);
                has_P = true;
            } else if (strcmp(key, "copies_h_bits") == 0) {
                hstr = j_parse_string(&p);
                has_h = true;
            } else if (strcmp(key, "double_puncture_Q") == 0) {
                D->pts_Q = j_parse_int_array(&p, &D->n_Q);
            } else if (strcmp(key, "witness_flat_F") == 0) {
                D->witness_F = j_parse_int_array(&p, &D->n_witness);
            } else if (strcmp(key, "aut_bit_gens") == 0) {
                n_bg = j_parse_nested_int_arrays(&p, MAX_AUT_GENS, bg_arrs, bg_lens);
                has_aut_bg = true;
            } else if (strcmp(key, "aut_field_bits") == 0) {
                D->aut_field_bits = j_parse_int(&p);
                has_aut_field = true;
            } else if (strcmp(key, "gf_poly") == 0) {
                D->gf_poly = j_parse_int(&p);
                has_gf_poly = true;
            } else if (strcmp(key, "aut_mul_g") == 0) {
                D->aut_mul_g = j_parse_int(&p);
                has_aut_mul_g = true;
            } else if (strcmp(key, "aut_frobenius") == 0) {
                D->aut_frobenius = j_parse_int(&p);
                has_aut_frob = true;
            } else if (strcmp(key, "loc_max_deg") == 0) {
                D->loc_max_deg = j_parse_int(&p);
                has_loc_max_deg = true;
            } else if (strcmp(key, "loc_polynomials") == 0) {
                D->n_loc_polys = j_parse_nested_int_arrays(&p, MAX_LOC_POLYS, D->loc_polys, D->loc_poly_lens);
                has_loc_polys = true;
            } else if (strcmp(key, "loc_monomials") == 0) {
                D->loc_polys[0] = j_parse_int_array(&p, &D->loc_poly_lens[0]);
                D->n_loc_polys = 1;
                has_loc_mon = true;
            } else if (is_meta_str_key(key)) {
                char *tmp_s = j_parse_string(&p);
                free(tmp_s);
            } else if (is_meta_int_key(key)) {
                (void)j_parse_int(&p);
            } else if (is_meta_int_array_key(key)) {
                int tmp_n = 0;
                int *tmp_a = j_parse_int_array(&p, &tmp_n);
                free(tmp_a);
            } else if (strcmp(key, "loc_trace_terms") == 0) {
                j_parse_str_array_discard(&p);
            } else {
                fprintf(stderr, "ERROR: unknown top-level design JSON key '%s'\n", key);
                exit(1);
            }

            j_skip_ws(&p);
            if (*p == ',') {
                p++;
                j_skip_ws(&p);
                if (*p == '}') die("trailing comma in top-level JSON object");
                continue;
            }
            if (*p == '}') { p++; break; }
            die("expected ',' or '}' in top-level JSON object");
        }
    } else {
        p++;
    }
    j_skip_ws(&p);
    if (*p != '\0') die("trailing bytes after top-level JSON object");
    for (int i = 0; i < n_seen_keys; i++) free(seen_keys[i]);
    free(js);

    if (!has_family || !has_L || !has_r || !has_P || !has_h) {
        die("design JSON missing required top-level field");
    }
    if (strcmp(D->family, "uuv_rm3") == 0) { D->deg_B = 3; D->d_bperp = 16; }
    else if (strcmp(D->family, "uuv_rm2") == 0) { D->deg_B = 2; D->d_bperp = 8; }
    else die("unsupported family");

    if (D->L < 4 || D->L > MAX_L || D->r < D->deg_B || D->r >= D->L) die("L or r out of range");
    int max_td = 2 * D->r + D->deg_B;
    if (D->r + 2 * D->deg_B > max_td) max_td = D->r + 2 * D->deg_B;
    if (3 * D->deg_B > max_td) max_td = 3 * D->deg_B;
    if (max_td >= D->L) die("triorthogonality degree bound violated");
    if (D->s != 0) die("s != 0 not supported");

    D->N = 1 << D->L;
    D->n_parent = 2 * D->N;
    if (D->k <= 0 || D->k >= D->N) die("invalid |P|");
    if ((int)strlen(hstr) != D->k) die("copies_h_bits length mismatch");
    D->copy_h = xmalloc((size_t)D->k);
    uint8_t *seen_p = xcalloc((size_t)D->N, 1);
    for (int i = 0; i < D->k; i++) {
        int pt = D->pts_P[i];
        if (pt < 0 || pt >= D->N || seen_p[pt]) die("invalid or duplicate point in points_P");
        seen_p[pt] = 1;
        if (hstr[i] != '0' && hstr[i] != '1') die("invalid char in copies_h_bits");
        D->copy_h[i] = (uint8_t)(hstr[i] - '0');
    }
    free(hstr);
    free(seen_p);

    if (D->n_Q != 0) die("non-empty double_puncture_Q");

    if (D->n_witness > 0) {
        uint8_t *sw = xcalloc((size_t)D->N, 1);
        for (int i = 0; i < D->n_witness; i++) {
            int pt = D->witness_F[i];
            if (pt < 0 || pt >= D->N || sw[pt]) die("invalid or duplicate witness point");
            sw[pt] = 1;
        }
        free(sw);
    }
    D->n = D->n_parent - D->k;

    if (has_aut_bg && (has_aut_field || has_gf_poly || has_aut_mul_g || has_aut_frob)) {
        die("conflicting automorphism specifications");
    }
    if (!has_aut_field && (has_gf_poly || has_aut_mul_g || has_aut_frob)) {
        die("field automorphism parameters present without aut_field_bits");
    }
    if (has_aut_bg) {
        if (n_bg <= 0) die("empty aut_bit_gens array");
        D->aut_declared = true;
        D->aut_mode = 2;
        D->n_bit_gens = n_bg;
        for (int g = 0; g < n_bg; g++) {
            if (bg_lens[g] != D->L) die("aut_bit_gens length != L");
            uint8_t used[MAX_L];
            memset(used, 0, sizeof(used));
            for (int b = 0; b < D->L; b++) {
                int t = bg_arrs[g][b];
                if (t < 0 || t >= D->L || used[t]) die("aut_bit_gens not a bijection");
                used[t] = 1;
                D->bit_gens[g][b] = t;
            }
            free(bg_arrs[g]);
        }
    } else if (has_aut_field) {
        if (!has_gf_poly || !has_aut_mul_g) die("aut_field_bits requires gf_poly and aut_mul_g");
        D->aut_declared = true;
        D->aut_mode = 1;
        if (D->aut_field_bits < 1 || D->aut_field_bits > D->L) die("invalid aut_field_bits");
        uint32_t flim = 1u << D->aut_field_bits;
        if (D->gf_poly <= (int)flim || (uint32_t)D->gf_poly >= (flim << 1)) die("invalid gf_poly");
        if (D->aut_mul_g <= 0 || (uint32_t)D->aut_mul_g >= flim) die("invalid aut_mul_g");
        if (D->aut_frobenius < 0 || D->aut_frobenius > D->aut_field_bits) die("invalid aut_frobenius");
    }

    if (has_loc_mon && has_loc_polys) die("conflicting loc_monomials and loc_polynomials");
    if (has_loc_polys && D->n_loc_polys <= 0) die("empty loc_polynomials array");
    if (has_loc_max_deg && !has_loc_mon && !has_loc_polys) die("loc_max_deg present without localization polynomials");
    if ((has_loc_mon || has_loc_polys) && !has_loc_max_deg) die("localization polynomials present without loc_max_deg");
    if (D->n_loc_polys > 0) {
        if (D->loc_max_deg < 0 || D->loc_max_deg > D->r - D->deg_B) die("invalid loc_max_deg");
        for (int i = 0; i < D->n_loc_polys; i++) {
            if (D->loc_poly_lens[i] <= 0) die("empty loc poly");
            uint8_t *sm = xcalloc((size_t)D->N, 1);
            for (int j = 0; j < D->loc_poly_lens[i]; j++) {
                int m = D->loc_polys[i][j];
                if (m < 0 || m >= D->N || __builtin_popcount((unsigned)m) > D->loc_max_deg || sm[m])
                    die("invalid or duplicate loc monomial");
                sm[m] = 1;
            }
            free(sm);
        }
    }
}

static int uf_find(int *par, int x) {
    while (par[x] != x) { par[x] = par[par[x]]; x = par[x]; }
    return x;
}
static void uf_union_min(int *par, int a, int b) {
    a = uf_find(par, a); b = uf_find(par, b);
    if (a == b) return;
    if (a < b) par[b] = a; else par[a] = b;
}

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
    for (int b = 0; b < L; b++) if ((x >> b) & 1u) out |= (1u << perm[b]);
    return out;
}

typedef struct {
    int n_gens, N, order;
    uint32_t *gen_pt[MAX_AUT_GENS];
    uint32_t *gen_inv[MAX_AUT_GENS];
} SymGroup;

static void build_sym_group(const Design *D, SymGroup *G) {
    memset(G, 0, sizeof(*G));
    G->N = D->N;
    if (!D->aut_declared) { G->order = 1; return; }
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
    } else {
        int fb = D->aut_field_bits;
        uint32_t mask = (1u << fb) - 1u;
        uint32_t poly = (uint32_t)D->gf_poly, mg = (uint32_t)D->aut_mul_g;
        int ng = (D->aut_frobenius > 0) ? 2 : 1;
        G->n_gens = ng;
        for (int g = 0; g < ng; g++) {
            G->gen_pt[g] = xmalloc((size_t)D->N * sizeof(uint32_t));
            G->gen_inv[g] = xmalloc((size_t)D->N * sizeof(uint32_t));
        }
        uint8_t *s0 = xcalloc((size_t)D->N, 1), *s1 = xcalloc((size_t)D->N, 1);
        for (int x = 0; x < D->N; x++) {
            uint32_t hi = (uint32_t)x & ~mask, lo = (uint32_t)x & mask;
            uint32_t y0 = hi | gf_mul(lo, mg, fb, poly);
            if (s0[y0]) die("aut_mul_g not bijection");
            s0[y0] = 1;
            G->gen_pt[0][x] = y0; G->gen_inv[0][y0] = (uint32_t)x;
            if (ng == 2) {
                uint32_t y1 = hi | gf_frob(lo, D->aut_frobenius, fb, poly);
                if (s1[y1]) die("aut_frobenius not bijection");
                s1[y1] = 1;
                G->gen_pt[1][x] = y1; G->gen_inv[1][y1] = (uint32_t)x;
            }
        }
        free(s0); free(s1);
    }

    typedef struct { uint32_t img[MAX_L]; } LinMap;
    int cap = 16384, hsz = 32768;
    LinMap *elems = xmalloc((size_t)cap * sizeof(LinMap));
    int *htbl = xmalloc((size_t)hsz * sizeof(int));
    int *stk = xmalloc((size_t)cap * sizeof(int));
    for (int i = 0; i < hsz; i++) htbl[i] = -1;
    LinMap id; memset(&id, 0, sizeof(id));
    for (int b = 0; b < D->L; b++) id.img[b] = 1u << b;
    uint64_t h0 = 0xfeedfacecafebabeULL;
    for (int b = 0; b < D->L; b++) h0 = splitmix64_e2(h0 ^ id.img[b]);
    elems[0] = id; htbl[h0 & (uint64_t)(hsz - 1)] = 0;
    int n_el = 1, sp = 0;
    stk[sp++] = 0;
    while (sp > 0) {
        LinMap cur = elems[stk[--sp]];
        for (int g = G->n_gens - 1; g >= 0; g--) {
            LinMap nxt; memset(&nxt, 0, sizeof(nxt));
            for (int b = 0; b < D->L; b++) nxt.img[b] = G->gen_pt[g][cur.img[b]];
            uint64_t hv = 0xfeedfacecafebabeULL;
            for (int b = 0; b < D->L; b++) hv = splitmix64_e2(hv ^ nxt.img[b]);
            size_t slot = (size_t)(hv & (uint64_t)(hsz - 1));
            bool found = false;
            while (htbl[slot] != -1) {
                if (memcmp(&elems[htbl[slot]], &nxt, sizeof(LinMap)) == 0) { found = true; break; }
                slot = (slot + 1) & (size_t)(hsz - 1);
            }
            if (!found) {
                if (n_el >= cap) die("group order exceeds 16384");
                elems[n_el] = nxt; htbl[slot] = n_el; stk[sp++] = n_el++;
            }
        }
    }
    G->order = n_el;
    free(stk); free(htbl); free(elems);
}

/* ============================================================================
 * Parallel Panel-48 6-bit Gray-code RREF & M4RM engine (Engine 2)
 * ============================================================================ */

typedef struct {
    int r_lo, r_hi;
    int skip_lo, skip_hi;
    int W_A, w_lim_A;
    int W_I, w_start_I;
    int b;                /* <= 48 */
    uint64_t *A;
    uint64_t *I;
    const uint64_t *pivA;
    const uint64_t *pivI;
    const uint64_t *codes;
} Rref6PanelArg;

void *engine2_rref_worker(void *arg) {
    Rref6PanelArg *w = (Rref6PanelArg *)arg;
    if (w->r_lo >= w->r_hi) return NULL;
    int ngrp = (w->b + 5) / 6;
    bool full_b = (w->b == 48);
    enum { STRIP = 16 };
    uint64_t tbl[8][64][STRIP];

    if (w->A) {
        for (int w0 = 0; w0 < w->w_lim_A; w0 += STRIP) {
            int wl = (w0 + STRIP <= w->w_lim_A) ? STRIP : (w->w_lim_A - w0);
            for (int g = 0; g < ngrp; g++) {
                int gb = (w->b - g * 6 >= 6) ? 6 : (w->b - g * 6);
                int tsz = 1 << gb;
                memset(tbl[g][0], 0, (size_t)wl * sizeof(uint64_t));
                int prev_g = 0;
                for (int idx = 1; idx < tsz; idx++) {
                    int gr = idx ^ (idx >> 1);
                    int bit = __builtin_ctz((unsigned)(gr ^ prev_g));
                    const uint64_t *pr = w->pivA + (size_t)(g * 6 + bit) * (size_t)w->W_A + w0;
                    const uint64_t *s = tbl[g][prev_g];
                    uint64_t *d = tbl[g][gr];
                    for (int ww = 0; ww < wl; ww++) d[ww] = s[ww] ^ pr[ww];
                    prev_g = gr;
                }
            }
            if (full_b && wl == STRIP) {
                for (int r = w->r_hi - 1; r >= w->r_lo; r--) {
                    if (r >= w->skip_lo && r < w->skip_hi) continue;
                    uint64_t code = w->codes[r];
                    if (!code) continue;
                    const uint64_t *t0 = tbl[0][code & 0x3Fu];
                    const uint64_t *t1 = tbl[1][(code >> 6) & 0x3Fu];
                    const uint64_t *t2 = tbl[2][(code >> 12) & 0x3Fu];
                    const uint64_t *t3 = tbl[3][(code >> 18) & 0x3Fu];
                    const uint64_t *t4 = tbl[4][(code >> 24) & 0x3Fu];
                    const uint64_t *t5 = tbl[5][(code >> 30) & 0x3Fu];
                    const uint64_t *t6 = tbl[6][(code >> 36) & 0x3Fu];
                    const uint64_t *t7 = tbl[7][(code >> 42) & 0x3Fu];
                    uint64_t *dst = w->A + (size_t)r * (size_t)w->W_A + w0;
                    for (int ww = 0; ww < STRIP; ww++) {
                        dst[ww] ^= t0[ww] ^ t1[ww] ^ t2[ww] ^ t3[ww] ^ t4[ww] ^ t5[ww] ^ t6[ww] ^ t7[ww];
                    }
                }
            } else {
                for (int r = w->r_hi - 1; r >= w->r_lo; r--) {
                    if (r >= w->skip_lo && r < w->skip_hi) continue;
                    uint64_t code = w->codes[r];
                    if (!code) continue;
                    uint64_t *dst = w->A + (size_t)r * (size_t)w->W_A + w0;
                    for (int g = ngrp - 1; g >= 0; g--) {
                        uint32_t cv = (uint32_t)((code >> (g * 6)) & 0x3Fu);
                        if (!cv) continue;
                        const uint64_t *tv = tbl[g][cv];
                        for (int ww = 0; ww < wl; ww++) dst[ww] ^= tv[ww];
                    }
                }
            }
        }
    }

    if (w->I) {
        for (int w0 = w->w_start_I; w0 < w->W_I; w0 += STRIP) {
            int wl = (w0 + STRIP <= w->W_I) ? STRIP : (w->W_I - w0);
            for (int g = 0; g < ngrp; g++) {
                int gb = (w->b - g * 6 >= 6) ? 6 : (w->b - g * 6);
                int tsz = 1 << gb;
                memset(tbl[g][0], 0, (size_t)wl * sizeof(uint64_t));
                int prev_g = 0;
                for (int idx = 1; idx < tsz; idx++) {
                    int gr = idx ^ (idx >> 1);
                    int bit = __builtin_ctz((unsigned)(gr ^ prev_g));
                    const uint64_t *pr = w->pivI + (size_t)(g * 6 + bit) * (size_t)w->W_I + w0;
                    const uint64_t *s = tbl[g][prev_g];
                    uint64_t *d = tbl[g][gr];
                    for (int ww = 0; ww < wl; ww++) d[ww] = s[ww] ^ pr[ww];
                    prev_g = gr;
                }
            }
            if (full_b && wl == STRIP) {
                for (int r = w->r_hi - 1; r >= w->r_lo; r--) {
                    if (r >= w->skip_lo && r < w->skip_hi) continue;
                    uint64_t code = w->codes[r];
                    if (!code) continue;
                    const uint64_t *t0 = tbl[0][code & 0x3Fu];
                    const uint64_t *t1 = tbl[1][(code >> 6) & 0x3Fu];
                    const uint64_t *t2 = tbl[2][(code >> 12) & 0x3Fu];
                    const uint64_t *t3 = tbl[3][(code >> 18) & 0x3Fu];
                    const uint64_t *t4 = tbl[4][(code >> 24) & 0x3Fu];
                    const uint64_t *t5 = tbl[5][(code >> 30) & 0x3Fu];
                    const uint64_t *t6 = tbl[6][(code >> 36) & 0x3Fu];
                    const uint64_t *t7 = tbl[7][(code >> 42) & 0x3Fu];
                    uint64_t *dst = w->I + (size_t)r * (size_t)w->W_I + w0;
                    for (int ww = 0; ww < STRIP; ww++) {
                        dst[ww] ^= t0[ww] ^ t1[ww] ^ t2[ww] ^ t3[ww] ^ t4[ww] ^ t5[ww] ^ t6[ww] ^ t7[ww];
                    }
                }
            } else {
                for (int r = w->r_hi - 1; r >= w->r_lo; r--) {
                    if (r >= w->skip_lo && r < w->skip_hi) continue;
                    uint64_t code = w->codes[r];
                    if (!code) continue;
                    uint64_t *dst = w->I + (size_t)r * (size_t)w->W_I + w0;
                    for (int g = ngrp - 1; g >= 0; g--) {
                        uint32_t cv = (uint32_t)((code >> (g * 6)) & 0x3Fu);
                        if (!cv) continue;
                        const uint64_t *tv = tbl[g][cv];
                        for (int ww = 0; ww < wl; ww++) dst[ww] ^= tv[ww];
                    }
                }
            }
        }
    }
    return NULL;
}

static void dispatch_rref6_panel_range(int threads, int row_begin, int row_end, int skip_lo, int skip_hi,
                                       int W_A, int w_lim_A, int W_I, int w_start_I, int b,
                                       uint64_t *A, uint64_t *I,
                                       const uint64_t *pivA, const uint64_t *pivI,
                                       const uint64_t *codes) {
    int span = row_end - row_begin;
    if (span <= 0) return;
    int nt = (threads > 1 && span >= 256) ? threads : 1;
    if (nt == 1) {
        Rref6PanelArg a = { row_begin, row_end, skip_lo, skip_hi, W_A, w_lim_A, W_I, w_start_I, b, A, I, pivA, pivI, codes };
        engine2_rref_worker(&a);
        return;
    }
    Rref6PanelArg *args = xcalloc((size_t)nt, sizeof(Rref6PanelArg));
    pthread_t *tids = xcalloc((size_t)nt, sizeof(pthread_t));
    int chunk = (span + nt - 1) / nt;
    int launched = 0;
    for (int t = 0; t < nt; t++) {
        int lo = row_begin + t * chunk;
        int hi = lo + chunk;
        if (lo > row_end) lo = row_end;
        if (hi > row_end) hi = row_end;
        args[t] = (Rref6PanelArg){ lo, hi, skip_lo, skip_hi, W_A, w_lim_A, W_I, w_start_I, b, A, I, pivA, pivI, codes };
        int rc = pthread_create(&tids[t], NULL, engine2_rref_worker, &args[t]);
        if (rc != 0) {
            for (int j = 0; j < launched; j++) pthread_join(tids[j], NULL);
            fprintf(stderr, "ERROR: pthread_create failed for engine2_rref_worker (rc=%d)\n", rc);
            exit(1);
        }
        launched++;
    }
    for (int t = 0; t < nt; t++) pthread_join(tids[t], NULL);
    free(args);
    free(tids);
}

static void dispatch_rref6_panel(int threads, int n_rows_total, int skip_lo, int skip_hi,
                                 int W_A, int w_lim_A, int W_I, int b,
                                 uint64_t *A, uint64_t *I,
                                 const uint64_t *pivA, const uint64_t *pivI,
                                 const uint64_t *codes) {
    dispatch_rref6_panel_range(threads, 0, n_rows_total, skip_lo, skip_hi, W_A, w_lim_A, W_I, 0, b, A, I, pivA, pivI, codes);
}

static uint64_t extract_bits_u64(const uint64_t *row, int c_lo, int b) {
    int w = c_lo >> 6, sh = c_lo & 63;
    uint64_t v = row[w] >> sh;
    if (sh + b > 64) v |= row[w + 1] << (64 - sh);
    return (b == 64) ? v : (v & ((1ULL << b) - 1ULL));
}

/* Parallel 6-bit Gray-code M4RM: Out (m x W_out) ^= X (m x W_in) * Y (inner_k x W_out) */
static void m4rm6_xor_mul(const uint64_t *X, const uint64_t *Y, uint64_t *Out,
                          int m, int inner_k, int W_in, int W_out, int threads) {
    uint64_t *codes = xmalloc((size_t)(m ? m : 1) * sizeof(uint64_t));
    for (int c = 0; c < inner_k; c += 48) {
        int b = (inner_k - c >= 48) ? 48 : (inner_k - c);
        for (int r = 0; r < m; r++) codes[r] = extract_bits_u64(X + (size_t)r * (size_t)W_in, c, b);
        dispatch_rref6_panel(threads, m, -1, -1, W_out, W_out, 0, b,
                             Out, NULL, Y + (size_t)c * (size_t)W_out, NULL, codes);
    }
    free(codes);
}

/* Parallel reverse-order (right-to-left) panel-48 6-bit Gray-code square inversion */
static void reverse_rref6_invert_square(const uint64_t *A_in, uint64_t *Inv_out, int n, int W, int threads) {
    uint64_t *A = xmalloc((size_t)n * (size_t)W * sizeof(uint64_t));
    memcpy(A, A_in, (size_t)n * (size_t)W * sizeof(uint64_t));
    memset(Inv_out, 0, (size_t)n * (size_t)W * sizeof(uint64_t));
    for (int i = 0; i < n; i++) Inv_out[(size_t)i * (size_t)W + (i >> 6)] = 1ULL << (i & 63);
    uint64_t *codes = xmalloc((size_t)n * sizeof(uint64_t));

    int c_hi = n;
    while (c_hi > 0) {
        int b = (c_hi >= 48) ? 48 : c_hi;
        int c_lo = c_hi - b;
        int w_lim = ((c_hi - 1) >> 6) + 1;
        uint64_t piv_bits[48];
        memset(piv_bits, 0, sizeof(piv_bits));

        for (int j = b - 1; j >= 0; j--) {
            int col = c_lo + j;
            int w = col >> 6, bit = col & 63;
            int piv = -1;
            for (int r = col; r >= c_lo; r--) {
                if ((A[(size_t)r * (size_t)W + w] >> bit) & 1ULL) { piv = r; break; }
            }
            if (piv < 0) {
                for (int r = c_lo - 1; r >= 0; r--) {
                    uint64_t wd = extract_bits_u64(A + (size_t)r * (size_t)W, c_lo, b);
                    for (int prev = b - 1; prev > j; prev--) {
                        if ((wd >> prev) & 1ULL) wd ^= piv_bits[prev];
                    }
                    if ((wd >> j) & 1ULL) { piv = r; break; }
                }
                if (piv < 0) die("matrix not invertible in reverse_rref6_invert_square");
                uint64_t *rA = A + (size_t)piv * (size_t)W;
                uint64_t *rI = Inv_out + (size_t)piv * (size_t)W;
                for (int prev = b - 1; prev > j; prev--) {
                    int pc = c_lo + prev;
                    if ((rA[pc >> 6] >> (pc & 63)) & 1ULL) {
                        const uint64_t *pA0 = A + (size_t)pc * (size_t)W;
                        const uint64_t *pI0 = Inv_out + (size_t)pc * (size_t)W;
                        for (int ww = 0; ww < w_lim; ww++) rA[ww] ^= pA0[ww];
                        for (int ww = 0; ww < W; ww++) rI[ww] ^= pI0[ww];
                    }
                }
            }
            if (piv != col) {
                uint64_t *p1A = A + (size_t)piv * (size_t)W, *p2A = A + (size_t)col * (size_t)W;
                uint64_t *p1I = Inv_out + (size_t)piv * (size_t)W, *p2I = Inv_out + (size_t)col * (size_t)W;
                for (int ww = 0; ww < w_lim; ww++) { uint64_t t = p1A[ww]; p1A[ww] = p2A[ww]; p2A[ww] = t; }
                for (int ww = 0; ww < W; ww++) { uint64_t t = p1I[ww]; p1I[ww] = p2I[ww]; p2I[ww] = t; }
            }
            const uint64_t *pA = A + (size_t)col * (size_t)W;
            const uint64_t *pI = Inv_out + (size_t)col * (size_t)W;
            for (int r = c_lo; r < c_hi; r++) {
                if (r == col) continue;
                if ((A[(size_t)r * (size_t)W + w] >> bit) & 1ULL) {
                    uint64_t *rA = A + (size_t)r * (size_t)W;
                    uint64_t *rI = Inv_out + (size_t)r * (size_t)W;
                    for (int ww = 0; ww < w_lim; ww++) rA[ww] ^= pA[ww];
                    for (int ww = 0; ww < W; ww++) rI[ww] ^= pI[ww];
                }
            }
            for (int k = b - 1; k >= j; k--) piv_bits[k] = extract_bits_u64(A + (size_t)(c_lo + k) * (size_t)W, c_lo, b);
        }
        for (int r = 0; r < n; r++) codes[r] = extract_bits_u64(A + (size_t)r * (size_t)W, c_lo, b);
        dispatch_rref6_panel(threads, n, c_lo, c_hi, W, w_lim, W, b,
                             A, Inv_out,
                             A + (size_t)c_lo * (size_t)W,
                             Inv_out + (size_t)c_lo * (size_t)W,
                             codes);
        c_hi = c_lo;
    }
    free(codes);
    free(A);
}

/* Combined reverse-order panel-48 pivot selection + two-pass lower-triangular inversion + C_A0 extraction.
 * Reorders row_ids[0..m-1] so row_ids[0..m-k-1] are non-pivots and row_ids[m-k..m-1] are pivots.
 * Outputs M_inv_out (k x W_k) = M_piv^{-1} and C_A0_out ((m-k) x W_k, optional) = M_np * M_piv^{-1}. */
static void reverse_rref6_find_pivots_and_invert(uint64_t *A, int m, int k, int W_k, int *row_ids,
                                                 uint64_t *M_inv_out, uint64_t *C_A0_out, int threads) {
    uint64_t *L = xcalloc((size_t)m * (size_t)W_k, sizeof(uint64_t));
    uint64_t *codes = xmalloc((size_t)m * sizeof(uint64_t));
    int offset = m - k;

    /* Pass 1: right-to-left elimination A -> lower-triangular T (rows offset..m-1) and 0 (rows 0..offset-1) */
    int c_hi = k;
    while (c_hi > 0) {
        int b = (c_hi >= 48) ? 48 : c_hi;
        int c_lo = c_hi - b;
        int r_lo = offset + c_lo;
        int r_hi = offset + c_hi;
        int w_lim = ((c_hi - 1) >> 6) + 1;
        int w_start_L = c_lo >> 6;
        uint64_t piv_bits[48];
        memset(piv_bits, 0, sizeof(piv_bits));

        for (int j = b - 1; j >= 0; j--) {
            int col = c_lo + j;
            int target_r = r_lo + j;
            int w = col >> 6, bit = col & 63;
            int piv = -1;
            for (int r = target_r; r >= r_lo; r--) {
                if ((A[(size_t)r * (size_t)W_k + w] >> bit) & 1ULL) { piv = r; break; }
            }
            if (piv < 0) {
                for (int r = r_lo - 1; r >= 0; r--) {
                    uint64_t wd = extract_bits_u64(A + (size_t)r * (size_t)W_k, c_lo, b);
                    for (int prev = b - 1; prev > j; prev--) {
                        if ((wd >> prev) & 1ULL) wd ^= piv_bits[prev];
                    }
                    if ((wd >> j) & 1ULL) { piv = r; break; }
                }
                if (piv < 0) die("rank(A|_P) < |P|");
                uint64_t *rA = A + (size_t)piv * (size_t)W_k;
                uint64_t *rL = L + (size_t)piv * (size_t)W_k;
                for (int prev = b - 1; prev > j; prev--) {
                    int pc = c_lo + prev;
                    if ((rA[pc >> 6] >> (pc & 63)) & 1ULL) {
                        const uint64_t *pA0 = A + (size_t)(r_lo + prev) * (size_t)W_k;
                        const uint64_t *pL0 = L + (size_t)(r_lo + prev) * (size_t)W_k;
                        for (int ww = 0; ww < w_lim; ww++) rA[ww] ^= pA0[ww];
                        for (int ww = w_start_L; ww < W_k; ww++) rL[ww] ^= pL0[ww];
                    }
                }
            }
            if (piv != target_r) {
                uint64_t *p1A = A + (size_t)piv * (size_t)W_k, *p2A = A + (size_t)target_r * (size_t)W_k;
                uint64_t *p1L = L + (size_t)piv * (size_t)W_k, *p2L = L + (size_t)target_r * (size_t)W_k;
                for (int ww = 0; ww < w_lim; ww++) { uint64_t t = p1A[ww]; p1A[ww] = p2A[ww]; p2A[ww] = t; }
                for (int ww = w_start_L; ww < W_k; ww++) { uint64_t t = p1L[ww]; p1L[ww] = p2L[ww]; p2L[ww] = t; }
                int ti = row_ids[piv]; row_ids[piv] = row_ids[target_r]; row_ids[target_r] = ti;
            }
            L[(size_t)target_r * (size_t)W_k + w] ^= (1ULL << bit);
            const uint64_t *pA = A + (size_t)target_r * (size_t)W_k;
            const uint64_t *pL = L + (size_t)target_r * (size_t)W_k;
            for (int r = r_lo; r < r_hi; r++) {
                if (r == target_r) continue;
                if ((A[(size_t)r * (size_t)W_k + w] >> bit) & 1ULL) {
                    uint64_t *rA = A + (size_t)r * (size_t)W_k;
                    uint64_t *rL = L + (size_t)r * (size_t)W_k;
                    for (int ww = 0; ww < w_lim; ww++) rA[ww] ^= pA[ww];
                    for (int ww = w_start_L; ww < W_k; ww++) rL[ww] ^= pL[ww];
                }
            }
            for (int kk = b - 1; kk >= j; kk--) piv_bits[kk] = extract_bits_u64(A + (size_t)(r_lo + kk) * (size_t)W_k, c_lo, b);
        }
        /* Eliminate rows 0 .. r_lo - 1 (balanced across all threads) */
        for (int r = 0; r < r_lo; r++) codes[r] = extract_bits_u64(A + (size_t)r * (size_t)W_k, c_lo, b);
        dispatch_rref6_panel_range(threads, 0, r_lo, -1, -1, W_k, w_lim, W_k, w_start_L, b,
                                   A, L, A + (size_t)r_lo * (size_t)W_k, L + (size_t)r_lo * (size_t)W_k, codes);
        c_hi = c_lo;
    }

    /* Non-pivot rows 0..offset-1 now satisfy A[r] == 0, so L[r] == M_np[r] * M_piv^{-1} */
    if (C_A0_out && offset > 0) {
        memcpy(C_A0_out, L, (size_t)offset * (size_t)W_k * sizeof(uint64_t));
    }

    /* Pass 2: left-to-right forward substitution on L[offset..m-1] ONLY (T in A[offset..m-1] is read-only) */
    if (k > 0) {
        int rem = k % 48;
        int first_b = (rem > 0) ? rem : 48;
        int c_lo = 0;
        while (c_lo < k) {
            int b = (c_lo == 0) ? first_b : 48;
            int c_nxt = c_lo + b;
            if (c_nxt >= k) break;
            int r_lo = offset + c_lo;
            int r_nxt = offset + c_nxt;
            for (int r = r_nxt; r < m; r++) codes[r] = extract_bits_u64(A + (size_t)r * (size_t)W_k, c_lo, b);
            dispatch_rref6_panel_range(threads, r_nxt, m, -1, -1, W_k, 0, W_k, 0, b,
                                       NULL, L, NULL, L + (size_t)r_lo * (size_t)W_k, codes);
            c_lo = c_nxt;
        }
        memcpy(M_inv_out, L + (size_t)offset * (size_t)W_k, (size_t)k * (size_t)W_k * sizeof(uint64_t));
    }
    free(codes);
    free(L);
}

/* Parallel reverse-order row-panel RREF in place on full-row-rank m x (W*64) matrix (highest-bit pivots) */
static void rref6_rowpanel_rref(uint64_t *M, int m, int W, int *piv_cols, int threads) {
    uint64_t *codes = xmalloc((size_t)(m ? m : 1) * sizeof(uint64_t));
    int r_hi = m;
    while (r_hi > 0) {
        int b = (r_hi >= 48) ? 48 : r_hi;
        int r_lo = r_hi - b;
        for (int j = b - 1; j >= 0; j--) {
            int row_i = r_lo + j;
            uint64_t *ri = M + (size_t)row_i * (size_t)W;
            int pcol = -1;
            for (int w = W - 1; w >= 0; w--) {
                if (ri[w]) { pcol = (w << 6) + (63 - __builtin_clzll(ri[w])); break; }
            }
            if (pcol < 0) die("rank deficiency in rref6_rowpanel_rref");
            piv_cols[row_i] = pcol;
            int pw = pcol >> 6, pb = pcol & 63;
            for (int r = r_lo; r < r_hi; r++) {
                if (r == row_i) continue;
                uint64_t *rr = M + (size_t)r * (size_t)W;
                if ((rr[pw] >> pb) & 1ULL) {
                    for (int ww = 0; ww < W; ww++) rr[ww] ^= ri[ww];
                }
            }
        }
        for (int r = 0; r < m; r++) {
            if (r >= r_lo && r < r_hi) { codes[r] = 0; continue; }
            const uint64_t *rr = M + (size_t)r * (size_t)W;
            uint64_t cd = 0;
            for (int j = 0; j < b; j++) {
                int pc = piv_cols[r_lo + j];
                if ((rr[pc >> 6] >> (pc & 63)) & 1ULL) cd |= (1ULL << j);
            }
            codes[r] = cd;
        }
        dispatch_rref6_panel(threads, m, r_lo, r_hi, W, W, 0, b,
                             M, NULL, M + (size_t)r_lo * (size_t)W, NULL, codes);
        r_hi = r_lo;
    }
    free(codes);
}

/* ============================================================================
 * Independent-seed linear 64-bit hash + binary-search sorted Stage 2 tables
 * ============================================================================ */

typedef struct {
    int n_words;
    uint64_t (*tab)[256];
} LinHash64E2;

static void linhash_init_e2(LinHash64E2 *lh, int n_words, uint64_t seed) {
    lh->n_words = n_words;
    int nb = n_words * 8;
    lh->tab = xmalloc((size_t)nb * sizeof(*lh->tab));
    uint64_t s = seed;
    for (int bi = 0; bi < nb; bi++) {
        uint64_t bv[8];
        for (int k = 0; k < 8; k++) bv[k] = splitmix64_e2(s += 0x517cc1b727220a95ULL);
        lh->tab[bi][0] = 0;
        for (int k = 0; k < 8; k++) {
            int step = 1 << k;
            for (int m = 0; m < step; m++) lh->tab[bi][m | step] = lh->tab[bi][m] ^ bv[k];
        }
    }
}

static uint64_t linhash_eval_e2(const LinHash64E2 *lh, const uint64_t *words) {
    uint64_t h = 0;
    for (int w = 0; w < lh->n_words; w++) {
        uint64_t v = words[w];
        int base = w * 8;
        for (int b = 0; b < 8; b++) h ^= lh->tab[base + b][(v >> (8 * b)) & 0xFFu];
    }
    return h;
}

static void linhash_free_e2(LinHash64E2 *lh) { free(lh->tab); lh->tab = NULL; }

typedef struct { uint64_t h; uint32_t idx; } SortedEntry;

static int cmp_sorted_entry(const void *a, const void *b) {
    const SortedEntry *x = (const SortedEntry *)a, *y = (const SortedEntry *)b;
    if (x->h != y->h) return (x->h < y->h) ? -1 : 1;
    if (x->idx != y->idx) return (x->idx < y->idx) ? -1 : 1;
    return 0;
}

static size_t lower_bound_entry(const SortedEntry *arr, size_t n, uint64_t h) {
    size_t l = 0, r = n;
    while (l < r) {
        size_t mid = l + ((r - l) >> 1);
        if (arr[mid].h < h) l = mid + 1;
        else r = mid;
    }
    return l;
}

/* ============================================================================
 * Parallel exact d(B^perp) verification (Engine 2: hash set / reverse Plotkin)
 * ============================================================================ */

typedef struct { uint64_t lo, hi; uint8_t used; } U128Slot;

typedef struct {
    int tid, nthreads;
    int L, deg_B, n_pts;
    const uint64_t *beta_lo;
    const uint64_t *beta_hi;
    const U128Slot *hset;
    size_t hmask;
    uint64_t lookups, zero_hits;
} BperpArgE2;

static bool hset_contains_u128(const U128Slot *hset, size_t hmask, uint64_t lo, uint64_t hi) {
    size_t s = (size_t)splitmix64_e2(lo ^ (hi * 0x9e3779b97f4a7c15ULL)) & hmask;
    while (hset[s].used) {
        if (hset[s].lo == lo && hset[s].hi == hi) return true;
        s = (s + 1) & hmask;
    }
    return false;
}

void *engine2_bperp_worker(void *arg) {
    BperpArgE2 *w = (BperpArgE2 *)arg;
    uint64_t lk = 0, zh = 0;
    if (w->deg_B == 2) {
        uint64_t base_lo = w->beta_lo[0] ^ w->beta_lo[1] ^ w->beta_lo[2] ^ w->beta_lo[4];
        uint64_t base_hi = w->beta_hi[0] ^ w->beta_hi[1] ^ w->beta_hi[2] ^ w->beta_hi[4];
        int m = w->n_pts;
        if (w->tid == 0) {
            lk++;
            if (base_lo == 0 && base_hi == 0) zh++;
            for (int i = m - 1; i >= 0; i--) {
                lk++;
                if ((base_lo ^ w->beta_lo[i + 5]) == 0 && (base_hi ^ w->beta_hi[i + 5]) == 0) zh++;
            }
        }
        for (int i = m - 1 - w->tid; i >= 0; i -= w->nthreads) {
            uint64_t alo = base_lo ^ w->beta_lo[i + 5];
            uint64_t ahi = base_hi ^ w->beta_hi[i + 5];
            for (int j = i - 1; j >= 0; j--) {
                uint64_t tlo = alo ^ w->beta_lo[j + 5];
                uint64_t thi = ahi ^ w->beta_hi[j + 5];
                lk++;
                if (tlo == 0 && thi == 0) zh++;
                else if (hset_contains_u128(w->hset, w->hmask, tlo, thi)) {
                    if (!((tlo == w->beta_lo[i + 5] && thi == w->beta_hi[i + 5]) ||
                          (tlo == w->beta_lo[j + 5] && thi == w->beta_hi[j + 5]))) zh++;
                }
            }
        }
    } else {
        for (int mask = 63 - w->tid; mask >= 1; mask -= w->nthreads) {
            int wt = 0;
            for (int x = 31; x >= 0; x--) {
                int v = (mask & 1) ^ (__builtin_parity((unsigned)((mask >> 1) & x)));
                wt += v;
            }
            lk++;
            if (wt < 16) zh++;
        }
        if (w->tid == 0) {
            lk++;
            int wt = 0;
            for (int x = 0; x < 16; x++) wt += 1;
            if (wt < 16) zh++;
        }
    }
    w->lookups = lk;
    w->zero_hits = zh;
    return NULL;
}

typedef struct {
    int distance;
    uint64_t lookups, zero_hits;
    bool plotkin_base_verified, flat_verified;
} BperpResE2;

static void verify_bperp_e2(const Design *D, int threads, BperpResE2 *res) {
    memset(res, 0, sizeof(*res));
    res->distance = D->d_bperp;
    if (D->deg_B == 2) {
        int b_mons[128], nb = 0;
        for (int m = D->N - 1; m >= 0; m--) if (__builtin_popcount((unsigned)m) <= 2) b_mons[nb++] = m;
        if (nb > 128) die("RM(2, L) dim exceeds 128");
        uint64_t *blo = xcalloc((size_t)(D->N + 5), sizeof(uint64_t));
        uint64_t *bhi = xcalloc((size_t)(D->N + 5), sizeof(uint64_t));
        size_t hsz = 16;
        while (hsz < (size_t)D->N * 4) hsz <<= 1;
        size_t hmask = hsz - 1;
        U128Slot *hset = xcalloc(hsz, sizeof(U128Slot));
        int rem_idx = 0;
        for (int x = 0; x < D->N; x++) {
            uint64_t lo = 0, hi = 0;
            for (int j = 0; j < nb; j++) {
                if ((x & b_mons[j]) == b_mons[j]) {
                    if (j < 64) lo |= (1ULL << j); else hi |= (1ULL << (j - 64));
                }
            }
            if (x <= 4) { blo[x] = lo; bhi[x] = hi; }
            if (x != 0 && x != 1 && x != 2 && x != 4) {
                blo[5 + rem_idx] = lo; bhi[5 + rem_idx] = hi;
                size_t s = (size_t)splitmix64_e2(lo ^ (hi * 0x9e3779b97f4a7c15ULL)) & hmask;
                while (hset[s].used) s = (s + 1) & hmask;
                hset[s].lo = lo; hset[s].hi = hi; hset[s].used = 1;
                rem_idx++;
            }
        }
        int nt = (threads > 1) ? threads : 1;
        BperpArgE2 *args = xcalloc((size_t)nt, sizeof(BperpArgE2));
        pthread_t *tids = xcalloc((size_t)nt, sizeof(pthread_t));
        for (int t = 0; t < nt; t++) {
            args[t] = (BperpArgE2){ .tid = t, .nthreads = nt, .L = D->L, .deg_B = 2, .n_pts = rem_idx,
                                    .beta_lo = blo, .beta_hi = bhi, .hset = hset, .hmask = hmask };
        }
        if (nt == 1) engine2_bperp_worker(&args[0]);
        else {
            int launched = 0;
            for (int t = 0; t < nt; t++) {
                int rc = pthread_create(&tids[t], NULL, engine2_bperp_worker, &args[t]);
                if (rc != 0) {
                    for (int j = 0; j < launched; j++) pthread_join(tids[j], NULL);
                    fprintf(stderr, "ERROR: pthread_create failed for engine2_bperp_worker (rc=%d)\n", rc);
                    exit(1);
                }
                launched++;
            }
            for (int t = 0; t < nt; t++) pthread_join(tids[t], NULL);
        }
        uint64_t lk = 5, zh = 0;
        if ((blo[0] == 0 && bhi[0] == 0) ||
            ((blo[0] ^ blo[1]) == 0 && (bhi[0] ^ bhi[1]) == 0) ||
            ((blo[0] ^ blo[1] ^ blo[2]) == 0 && (bhi[0] ^ bhi[1] ^ bhi[2]) == 0) ||
            ((blo[0] ^ blo[1] ^ blo[2] ^ blo[3]) == 0 && (bhi[0] ^ bhi[1] ^ bhi[2] ^ bhi[3]) == 0)) zh++;
        for (int t = 0; t < nt; t++) { lk += args[t].lookups; zh += args[t].zero_hits; }
        res->lookups = lk; res->zero_hits = zh;
        free(args); free(tids); free(hset); free(blo); free(bhi);
        if (zh != 0) die("d(RM(2, L)^perp) verification failed");
    } else {
        int nt = (threads > 1) ? threads : 1;
        BperpArgE2 *args = xcalloc((size_t)nt, sizeof(BperpArgE2));
        pthread_t *tids = xcalloc((size_t)nt, sizeof(pthread_t));
        for (int t = 0; t < nt; t++) args[t] = (BperpArgE2){ .tid = t, .nthreads = nt, .L = D->L, .deg_B = 3 };
        if (nt == 1) engine2_bperp_worker(&args[0]);
        else {
            int launched = 0;
            for (int t = 0; t < nt; t++) {
                int rc = pthread_create(&tids[t], NULL, engine2_bperp_worker, &args[t]);
                if (rc != 0) {
                    for (int j = 0; j < launched; j++) pthread_join(tids[j], NULL);
                    fprintf(stderr, "ERROR: pthread_create failed for engine2_bperp_worker (rc=%d)\n", rc);
                    exit(1);
                }
                launched++;
            }
            for (int t = 0; t < nt; t++) pthread_join(tids[t], NULL);
        }
        uint64_t lk = 0, zh = 0;
        for (int t = 0; t < nt; t++) { lk += args[t].lookups; zh += args[t].zero_hits; }
        res->lookups = lk; res->zero_hits = zh;
        res->plotkin_base_verified = (zh == 0 && lk == 64);
        free(args); free(tids);
        if (!res->plotkin_base_verified) die("Plotkin base-case check failed");
    }

    if (D->n_witness == D->d_bperp) {
        uint8_t *in_f = xcalloc((size_t)D->N, 1);
        for (int i = 0; i < D->n_witness; i++) in_f[D->witness_F[i]] = 1;
        int base = D->witness_F[D->n_witness - 1];
        bool ok = true;
        for (int i = 0; i < D->n_witness && ok; i++) {
            for (int j = 0; j < D->n_witness; j++) {
                if (!in_f[base ^ (D->witness_F[i] ^ base) ^ (D->witness_F[j] ^ base)]) { ok = false; break; }
            }
        }
        res->flat_verified = ok;
        free(in_f);
    }
}

/* ============================================================================
 * Stage 2 (Engine 2: binary-search sorted tables + exact r_chk-bit check)
 * ============================================================================ */

typedef struct {
    int max_w, max_slack, r_chk, W_chk;
    int n_P, n_base, n_kept, k_rows, W_k, W_N;
    const int *col_P_kept, *col_K0, *col_K1, *col_to_pt, *R_to_base, *piv_mons;
    const uint64_t *syn_G0, *h_col, *G1_eval, *M_inv;

    bool tables_built, pp_built;
    SortedEntry *s_P, *s_K, *s_PP;
    size_t n_PP;
    uint32_t *s_P_bucket;
    uint64_t *h_P;

    uint64_t canonical_words[16], unsearched_slack_words[16];
    uint64_t lifts[16], accepted[16], harmful[16];
    uint64_t acc_none, acc_1P, acc_2P, acc_K, acc_3P, acc_PK;
    int least_acc_w, least_acc_cols[16];
    int least_base_w, least_base_pts[16];
} Stage2E2;

static void s2e2_ensure_tables(Stage2E2 *S, int need_slack) {
    if (!S->tables_built) {
        S->h_P = xmalloc((size_t)S->n_P * sizeof(uint64_t));
        S->s_P = xmalloc((size_t)S->n_P * sizeof(SortedEntry));
        for (int i = 0; i < S->n_P; i++) {
            uint64_t h = S->h_col[S->col_P_kept[i]];
            S->h_P[i] = h;
            S->s_P[i] = (SortedEntry){h, (uint32_t)i};
        }
        qsort(S->s_P, (size_t)S->n_P, sizeof(SortedEntry), cmp_sorted_entry);
        S->s_P_bucket = xcalloc(65537u, sizeof(uint32_t));
        for (int i = 0; i < S->n_P; i++) S->s_P_bucket[(S->s_P[i].h >> 48) + 1u]++;
        for (int b = 0; b < 65536; b++) S->s_P_bucket[b + 1] += S->s_P_bucket[b];
        S->s_K = xmalloc((size_t)S->n_base * sizeof(SortedEntry));
        for (int i = 0; i < S->n_base; i++) {
            uint64_t h = S->h_col[S->col_K0[i]] ^ S->h_col[S->col_K1[i]];
            S->s_K[i] = (SortedEntry){h, (uint32_t)i};
        }
        qsort(S->s_K, (size_t)S->n_base, sizeof(SortedEntry), cmp_sorted_entry);
        S->tables_built = true;
    }
    if (need_slack >= 2 && !S->pp_built && S->n_P <= 4096) {
        S->n_PP = (size_t)S->n_P * (size_t)(S->n_P - 1) / 2;
        S->s_PP = xmalloc((S->n_PP ? S->n_PP : 1) * sizeof(SortedEntry));
        size_t idx = 0;
        for (int i = 0; i < S->n_P; i++) {
            uint64_t hi = S->h_P[i];
            for (int j = i + 1; j < S->n_P; j++) {
                S->s_PP[idx++] = (SortedEntry){hi ^ S->h_P[j], ((uint32_t)i << 16) | (uint32_t)j};
            }
        }
        qsort(S->s_PP, S->n_PP, sizeof(SortedEntry), cmp_sorted_entry);
        S->pp_built = true;
    }
}

static bool s2e2_full_zero(const Stage2E2 *S, const int *cols, int nc) {
    for (int w = S->W_chk - 1; w >= 0; w--) {
        uint64_t acc = 0;
        for (int i = 0; i < nc; i++) acc ^= S->syn_G0[(size_t)cols[i] * (size_t)S->W_chk + w];
        if (acc != 0) return false;
    }
    return true;
}

static int s2e2_label_weight(const Stage2E2 *S, const int *cols, int nc, bool stop_first) {
    if (S->G1_eval) {
        int lwt = 0;
        for (int r = S->k_rows - 1; r >= 0; r--) {
            const uint64_t *row = S->G1_eval + (size_t)r * (size_t)S->W_N;
            int par = 0;
            for (int i = 0; i < nc; i++) {
                int x = S->col_to_pt[cols[i]];
                par ^= (int)((row[x >> 6] >> (x & 63)) & 1ULL);
            }
            if (par) {
                if (stop_first) return 1;
                lwt++;
            }
        }
        return lwt;
    }
    uint64_t *v_sum = xcalloc((size_t)S->W_k, sizeof(uint64_t));
    for (int i = 0; i < nc; i++) {
        int x = S->col_to_pt[cols[i]];
        for (int j = 0; j < S->k_rows; j++) {
            int m = S->piv_mons[j];
            if ((x & m) == m) v_sum[j >> 6] ^= (1ULL << (j & 63));
        }
    }
    int lwt = 0;
    for (int p = S->k_rows - 1; p >= 0; p--) {
        const uint64_t *mr = S->M_inv + (size_t)p * (size_t)S->W_k;
        uint64_t acc = 0;
        for (int w = 0; w < S->W_k; w++) acc ^= mr[w] & v_sum[w];
        if (__builtin_parityll(acc)) {
            if (stop_first) { free(v_sum); return 1; }
            lwt++;
        }
    }
    free(v_sum);
    return lwt;
}

static bool s2e2_harmful(const Stage2E2 *S, const int *cols, int nc) {
    return s2e2_label_weight(S, cols, nc, true) > 0;
}

static void sort_ints(int *a, int n) {
    for (int i = 1; i < n; i++) {
        int v = a[i], j = i - 1;
        while (j >= 0 && a[j] > v) { a[j + 1] = a[j]; j--; }
        a[j + 1] = v;
    }
}

static void s2e2_record(Stage2E2 *S, const int *cols, int nc, int kind) {
    if (!s2e2_full_zero(S, cols, nc)) return;
    int sorted[16];
    for (int i = 0; i < nc; i++) sorted[i] = cols[i];
    sort_ints(sorted, nc);
    S->accepted[nc - 1]++;
    if (kind == 0) S->acc_none++;
    else if (kind == 1) S->acc_1P++;
    else if (kind == 2) S->acc_2P++;
    else if (kind == 3) S->acc_K++;
    else if (kind == 4) S->acc_3P++;
    else if (kind == 5) S->acc_PK++;
    if (s2e2_harmful(S, sorted, nc)) S->harmful[nc - 1]++;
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
        for (int a = 0; a + 2 * b <= slack; a++) pl += comb_u64((uint64_t)n_P, a) * cb;
    }
    return (1ULL << w) * pl;
}

static void s2e2_process_word(Stage2E2 *S, const int *r_indices, int w, const int *R_pts) {
    if (w < 1 || w > S->max_w) return;
    S->canonical_words[w - 1]++;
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
    if (rem > S->max_slack) S->unsearched_slack_words[w - 1]++;
    int searched = (rem <= S->max_slack) ? rem : S->max_slack;
    S->lifts[w - 1] += lifts_per_word_u64(S->n_P, S->n_base, w, searched);
    if (searched >= 1) s2e2_ensure_tables(S, searched);

    int b_idx[16];
    for (int i = 0; i < w; i++) b_idx[i] = S->R_to_base[r_indices[i]];
    uint32_t n_or = 1u << w;
    int cols[16];
    for (uint32_t om = n_or; om > 0; ) {
        om--;
        uint64_t h = 0;
        for (int i = 0; i < w; i++) {
            int c = ((om >> i) & 1u) ? S->col_K1[b_idx[i]] : S->col_K0[b_idx[i]];
            cols[i] = c;
            h ^= S->h_col[c];
        }
        if (h == 0) s2e2_record(S, cols, w, 0);
        if (searched >= 1) {
            size_t pos = lower_bound_entry(S->s_P, (size_t)S->n_P, h);
            while (pos < (size_t)S->n_P && S->s_P[pos].h == h) {
                cols[w] = S->col_P_kept[S->s_P[pos].idx];
                s2e2_record(S, cols, w + 1, 1);
                pos++;
            }
        }
        if (searched >= 2) {
            if (S->pp_built) {
                size_t pos = lower_bound_entry(S->s_PP, S->n_PP, h);
                while (pos < S->n_PP && S->s_PP[pos].h == h) {
                    uint32_t pk = S->s_PP[pos].idx;
                    cols[w] = S->col_P_kept[pk >> 16];
                    cols[w + 1] = S->col_P_kept[pk & 0xFFFFu];
                    s2e2_record(S, cols, w + 2, 2);
                    pos++;
                }
            } else {
                for (int p1 = S->n_P - 1; p1 >= 0; p1--) {
                    uint64_t q = h ^ S->h_P[p1];
                    uint32_t bk = (uint32_t)(q >> 48);
                    for (uint32_t pos = S->s_P_bucket[bk]; pos < S->s_P_bucket[bk + 1]; pos++) {
                        if (S->s_P[pos].h == q) {
                            int p2 = (int)S->s_P[pos].idx;
                            if (p2 > p1) {
                                cols[w] = S->col_P_kept[p1];
                                cols[w + 1] = S->col_P_kept[p2];
                                s2e2_record(S, cols, w + 2, 2);
                            }
                        }
                    }
                }
            }
            size_t pos = lower_bound_entry(S->s_K, (size_t)S->n_base, h);
            while (pos < (size_t)S->n_base && S->s_K[pos].h == h) {
                int kb = (int)S->s_K[pos].idx;
                bool clash = false;
                for (int i = 0; i < w; i++) if (b_idx[i] == kb) { clash = true; break; }
                if (!clash) {
                    cols[w] = S->col_K0[kb]; cols[w + 1] = S->col_K1[kb];
                    s2e2_record(S, cols, w + 2, 3);
                }
                pos++;
            }
        }
        if (searched >= 3) {
            if (S->pp_built) {
                for (int p3 = S->n_P - 1; p3 >= 2; p3--) {
                    uint64_t q = h ^ S->h_P[p3];
                    size_t pos = lower_bound_entry(S->s_PP, S->n_PP, q);
                    while (pos < S->n_PP && S->s_PP[pos].h == q) {
                        uint32_t pk = S->s_PP[pos].idx;
                        int p1 = (int)(pk >> 16), p2 = (int)(pk & 0xFFFFu);
                        if (p2 < p3) {
                            cols[w] = S->col_P_kept[p1]; cols[w + 1] = S->col_P_kept[p2]; cols[w + 2] = S->col_P_kept[p3];
                            s2e2_record(S, cols, w + 3, 4);
                        }
                        pos++;
                    }
                }
            } else {
                for (int p1 = S->n_P - 1; p1 >= 0; p1--) {
                    uint64_t hp1 = h ^ S->h_P[p1];
                    for (int p2 = S->n_P - 1; p2 > p1; p2--) {
                        uint64_t q = hp1 ^ S->h_P[p2];
                        uint32_t bk = (uint32_t)(q >> 48);
                        for (uint32_t pos = S->s_P_bucket[bk]; pos < S->s_P_bucket[bk + 1]; pos++) {
                            if (S->s_P[pos].h == q) {
                                int p3 = (int)S->s_P[pos].idx;
                                if (p3 > p2) {
                                    cols[w] = S->col_P_kept[p1];
                                    cols[w + 1] = S->col_P_kept[p2];
                                    cols[w + 2] = S->col_P_kept[p3];
                                    s2e2_record(S, cols, w + 3, 4);
                                }
                            }
                        }
                    }
                }
            }
            for (int p1 = S->n_P - 1; p1 >= 0; p1--) {
                uint64_t q = h ^ S->h_P[p1];
                size_t pos = lower_bound_entry(S->s_K, (size_t)S->n_base, q);
                while (pos < (size_t)S->n_base && S->s_K[pos].h == q) {
                    int kb = (int)S->s_K[pos].idx;
                    bool clash = false;
                    for (int i = 0; i < w; i++) if (b_idx[i] == kb) { clash = true; break; }
                    if (!clash) {
                        cols[w] = S->col_P_kept[p1]; cols[w + 1] = S->col_K0[kb]; cols[w + 2] = S->col_K1[kb];
                        s2e2_record(S, cols, w + 3, 5);
                    }
                    pos++;
                }
            }
        }
    }
}

/* ============================================================================
 * Stage 1 Search Workers (Engine 2)
 * ============================================================================ */

typedef struct { uint64_t s[4]; uint64_t pk; uint8_t used; } Syn4HashSlot;

static uint64_t hash_syn4(const uint64_t s[4]) {
    return splitmix64_e2(s[0] ^ splitmix64_e2(s[1] ^ splitmix64_e2(s[2] ^ splitmix64_e2(s[3]))));
}

typedef struct {
    int tid, nthreads;
    bool low_dim_mode;
    int dim_DR, n_R, W_R;
    const uint64_t *DR_basis;
    int max_w;
    const uint8_t *is_anchor;
    uint64_t w1_to_w4[4];
    uint64_t total_cw_checked;
    int min_nonzero_wt;
    int *found_words, *found_lens;
    int n_found, cap_found;

    int W_syn;
    const uint64_t *syn_R;
    const int *rev_anchors;
    int n_anchors;
    const Syn4HashSlot *t3_hash;
    size_t t3_mask;
    uint64_t queries[4];
} SearchArgE2;

static void record_word_e2(SearchArgE2 *w, const int *idxs, int len) {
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

void *engine2_search_worker(void *arg) {
    SearchArgE2 *w = (SearchArgE2 *)arg;
    if (w->low_dim_mode) {
        uint64_t total = (w->dim_DR == 0) ? 1ULL : (1ULL << w->dim_DR);
        w->min_nonzero_wt = INT_MAX;
        uint64_t *cur = xmalloc((size_t)(w->W_R ? w->W_R : 1) * sizeof(uint64_t));
        for (uint64_t mask = 1ULL + (uint64_t)w->tid; mask < total; mask += (uint64_t)w->nthreads) {
            memset(cur, 0, (size_t)w->W_R * sizeof(uint64_t));
            uint64_t rem = mask;
            while (rem) {
                int b = __builtin_ctzll(rem);
                rem &= rem - 1;
                const uint64_t *row = w->DR_basis + (size_t)b * (size_t)w->W_R;
                for (int ww = 0; ww < w->W_R; ww++) cur[ww] ^= row[ww];
            }
            w->total_cw_checked++;
            int wt = 0;
            for (int ww = 0; ww < w->W_R; ww++) wt += __builtin_popcountll(cur[ww]);
            if (wt > 0 && wt < w->min_nonzero_wt) w->min_nonzero_wt = wt;
            if (wt >= 1 && wt <= 4) w->w1_to_w4[wt - 1]++;
            if (wt >= 1 && wt <= w->max_w) {
                int idxs[16], cnt = 0;
                for (int ww = w->W_R - 1; ww >= 0; ww--) {
                    uint64_t v = cur[ww];
                    while (v) {
                        int b = 63 - __builtin_clzll(v);
                        int rev_c = (ww << 6) + b;
                        idxs[cnt++] = w->n_R - 1 - rev_c;
                        v &= ~(1ULL << b);
                    }
                }
                sort_ints(idxs, cnt);
                if (w->is_anchor[idxs[0]]) record_word_e2(w, idxs, cnt);
            }
        }
        free(cur);
        return NULL;
    }

    int max_q = w->max_w - 4;
    if (max_q > 3) die("high-dimensional MITM search worker supports max_w <= 7 only");
    if (max_q < 1) return NULL;
    for (int ai = w->tid; ai < w->n_anchors; ai += w->nthreads) {
        int a = w->rev_anchors[ai];
        uint64_t sa[4] = {0, 0, 0, 0};
        for (int k = 0; k < w->W_syn; k++) sa[k] = w->syn_R[(size_t)a * (size_t)w->W_syn + k];

        for (int q1 = a - 1; q1 >= 0; q1--) {
            uint64_t s1[4];
            for (int k = 0; k < 4; k++) s1[k] = sa[k] ^ (k < w->W_syn ? w->syn_R[(size_t)q1 * (size_t)w->W_syn + k] : 0ULL);
            w->queries[1]++;
            size_t sl = (size_t)hash_syn4(s1) & w->t3_mask;
            while (w->t3_hash[sl].used) {
                if (memcmp(w->t3_hash[sl].s, s1, 4 * sizeof(uint64_t)) == 0) {
                    uint64_t pk = w->t3_hash[sl].pk;
                    int t1 = (int)(pk & 0xFFFFu), t2 = (int)((pk >> 16) & 0xFFFFu), t3 = (int)((pk >> 32) & 0xFFFFu);
                    if (t3 < q1) {
                        int idxs[5] = {t1, t2, t3, q1, a};
                        record_word_e2(w, idxs, 5);
                    }
                }
                sl = (sl + 1) & w->t3_mask;
            }
            if (max_q < 2) continue;
            for (int q2 = q1 - 1; q2 >= 0; q2--) {
                uint64_t s2[4];
                for (int k = 0; k < 4; k++) s2[k] = s1[k] ^ (k < w->W_syn ? w->syn_R[(size_t)q2 * (size_t)w->W_syn + k] : 0ULL);
                w->queries[2]++;
                sl = (size_t)hash_syn4(s2) & w->t3_mask;
                while (w->t3_hash[sl].used) {
                    if (memcmp(w->t3_hash[sl].s, s2, 4 * sizeof(uint64_t)) == 0) {
                        uint64_t pk = w->t3_hash[sl].pk;
                        int t1 = (int)(pk & 0xFFFFu), t2 = (int)((pk >> 16) & 0xFFFFu), t3 = (int)((pk >> 32) & 0xFFFFu);
                        if (t3 < q2) {
                            int idxs[6] = {t1, t2, t3, q2, q1, a};
                            record_word_e2(w, idxs, 6);
                        }
                    }
                    sl = (sl + 1) & w->t3_mask;
                }
                if (max_q < 3) continue;
                for (int q3 = q2 - 1; q3 >= 0; q3--) {
                    uint64_t s3[4];
                    for (int k = 0; k < 4; k++) s3[k] = s2[k] ^ (k < w->W_syn ? w->syn_R[(size_t)q3 * (size_t)w->W_syn + k] : 0ULL);
                    w->queries[3]++;
                    sl = (size_t)hash_syn4(s3) & w->t3_mask;
                    while (w->t3_hash[sl].used) {
                        if (memcmp(w->t3_hash[sl].s, s3, 4 * sizeof(uint64_t)) == 0) {
                            uint64_t pk = w->t3_hash[sl].pk;
                            int t1 = (int)(pk & 0xFFFFu), t2 = (int)((pk >> 16) & 0xFFFFu), t3 = (int)((pk >> 32) & 0xFFFFu);
                            if (t3 < q3) {
                                int idxs[7] = {t1, t2, t3, q3, q2, q1, a};
                                record_word_e2(w, idxs, 7);
                            }
                        }
                        sl = (sl + 1) & w->t3_mask;
                    }
                }
            }
        }
    }
    return NULL;
}

/* ============================================================================
 * Stripe-Parallel Chunked Reversed 9-bit Gray-Code Row-Packed M4RM for M_2 & M_3 (Engine 2)
 *   - 512-col stripes (SW=8), 7 x 9-bit fields per uint64_t (63 cols/pack),
 *     C_PASS = 32,760 cols -> M_pack <= 266 MB, tri_out <= 258 MB.
 * ============================================================================ */

enum { E2_SW = 8, E2_SCOLS = 512, E2_CPASS = 32760 };

typedef struct {
    int tid, nthreads;
    int n_sub;
    int n_packs;
    int n_stripes;
    const uint64_t *M_pack;
    const size_t *stripe_off;
    uint64_t *tri_out;
} MomentStripeArgE2;

void *engine2_moment_worker(void *arg) {
    MomentStripeArgE2 *w = (MomentStripeArgE2 *)arg;
    uint64_t (*tbl)[512][E2_SW] = xmalloc(7u * sizeof(*tbl));
    for (int st = w->n_stripes - 1 - w->tid; st >= 0; st -= w->nthreads) {
        int c0 = st * E2_SCOLS;
        int clen = (c0 + E2_SCOLS <= w->n_sub) ? E2_SCOLS : (w->n_sub - c0);
        uint64_t *out = w->tri_out + w->stripe_off[st];
        for (int pk = 0; pk < w->n_packs; pk++) {
            const uint64_t *mp = w->M_pack + (size_t)pk * (size_t)w->n_sub;
            for (int g = 0; g < 7; g++) {
                uint64_t b9[9][E2_SW];
                memset(b9, 0, sizeof(b9));
                int sh = g * 9;
                for (int j = 0; j < clen; j++) {
                    uint32_t v = (uint32_t)((mp[c0 + j] >> sh) & 0x1FFu);
                    if (!v) continue;
                    int wd = j >> 6;
                    uint64_t bit = 1ULL << (j & 63);
                    while (v) {
                        int k = __builtin_ctz(v);
                        b9[k][wd] |= bit;
                        v &= v - 1;
                    }
                }
                memset(tbl[g][0], 0, sizeof(tbl[g][0]));
                int prev_g = 0;
                for (int idx = 1; idx < 512; idx++) {
                    int gr = idx ^ (idx >> 1);
                    int bit = __builtin_ctz((unsigned)(gr ^ prev_g));
                    const uint64_t *src = tbl[g][prev_g];
                    const uint64_t *bk = b9[bit];
                    uint64_t *dst = tbl[g][gr];
                    for (int wd = 0; wd < E2_SW; wd++) dst[wd] = src[wd] ^ bk[wd];
                    prev_g = gr;
                }
            }
            for (int r = c0; r < w->n_sub; r++) {
                uint64_t pack = mp[r];
                if (!pack) continue;
                const uint64_t *t0 = tbl[0][pack & 0x1FFu];
                const uint64_t *t1 = tbl[1][(pack >> 9) & 0x1FFu];
                const uint64_t *t2 = tbl[2][(pack >> 18) & 0x1FFu];
                const uint64_t *t3 = tbl[3][(pack >> 27) & 0x1FFu];
                const uint64_t *t4 = tbl[4][(pack >> 36) & 0x1FFu];
                const uint64_t *t5 = tbl[5][(pack >> 45) & 0x1FFu];
                const uint64_t *t6 = tbl[6][(pack >> 54) & 0x1FFu];
                uint64_t *orow = out + (size_t)(r - c0) * E2_SW;
                for (int wd = 0; wd < E2_SW; wd++) {
                    orow[wd] ^= t0[wd] ^ t1[wd] ^ t2[wd] ^ t3[wd] ^ t4[wd] ^ t5[wd] ^ t6[wd];
                }
            }
        }
    }
    free(tbl);
    return NULL;
}

typedef struct {
    int tid, nthreads;
    int n_sub, row_start, k_rows, W_N, W_kept;
    int c_len, n_packs;
    const int *cols_pass;
    const int *col_to_pt;
    const uint64_t *G1_eval;
    const uint64_t *G0_rows;
    uint64_t *M_pack;
} PackArgE2;

static void *pack_rows_e2(void *arg) {
    PackArgE2 *w = (PackArgE2 *)arg;
    for (int r = w->tid; r < w->n_sub; r += w->nthreads) {
        int orig_r = w->row_start + (w->n_sub - 1 - r);
        if (orig_r < w->k_rows) {
            const uint64_t *rr = w->G1_eval + (size_t)orig_r * (size_t)w->W_N;
            for (int pk = 0; pk < w->n_packs; pk++) {
                int base = pk * 63;
                int lim = (base + 63 <= w->c_len) ? 63 : (w->c_len - base);
                uint64_t word = 0;
                for (int k = 0; k < lim; k++) {
                    int x = w->col_to_pt[w->cols_pass[base + k]];
                    if ((rr[x >> 6] >> (x & 63)) & 1ULL) word |= (1ULL << k);
                }
                w->M_pack[(size_t)pk * (size_t)w->n_sub + (size_t)r] = word;
            }
        } else {
            const uint64_t *rr = w->G0_rows + (size_t)(orig_r - w->k_rows) * (size_t)w->W_kept;
            for (int pk = 0; pk < w->n_packs; pk++) {
                int base = pk * 63;
                int lim = (base + 63 <= w->c_len) ? 63 : (w->c_len - base);
                uint64_t word = 0;
                for (int k = 0; k < lim; k++) {
                    int c = w->cols_pass[base + k];
                    if ((rr[c >> 6] >> (c & 63)) & 1ULL) word |= (1ULL << k);
                }
                w->M_pack[(size_t)pk * (size_t)w->n_sub + (size_t)r] = word;
            }
        }
    }
    return NULL;
}

static uint64_t m4rm9_check_gram_e2(const uint64_t *G1_eval, const uint64_t *G0_rows,
                                    const int *col_to_pt, int k_rows, int W_N, int W_kept, int n_kept,
                                    int anchor_row, int row_start, int n_sub, int threads,
                                    int *cols_buf, uint64_t *M_pack, uint64_t *tri_out,
                                    uint64_t *out_direct) {
    int C = 0;
    if (anchor_row < 0) {
        for (int c = n_kept - 1; c >= 0; c--) cols_buf[C++] = c;
    } else if (anchor_row < k_rows) {
        const uint64_t *arow = G1_eval + (size_t)anchor_row * (size_t)W_N;
        for (int c = n_kept - 1; c >= 0; c--) {
            int x = col_to_pt[c];
            if ((arow[x >> 6] >> (x & 63)) & 1ULL) cols_buf[C++] = c;
        }
    } else {
        const uint64_t *arow = G0_rows + (size_t)(anchor_row - k_rows) * (size_t)W_kept;
        for (int w = W_kept - 1; w >= 0; w--) {
            uint64_t v = arow[w];
            while (v) {
                int b = 63 - __builtin_clzll(v);
                int c = (w << 6) + b;
                if (c < n_kept) cols_buf[C++] = c;
                v &= ~(1ULL << b);
            }
        }
    }

    int n_stripes = (n_sub + E2_SCOLS - 1) / E2_SCOLS;
    size_t *stripe_off = xmalloc((size_t)(n_stripes + 1) * sizeof(size_t));
    size_t off = 0;
    for (int st = 0; st < n_stripes; st++) {
        stripe_off[st] = off;
        off += (size_t)(n_sub - st * E2_SCOLS) * E2_SW;
    }
    stripe_off[n_stripes] = off;
    memset(tri_out, 0, off * sizeof(uint64_t));

    int nt = (threads > 1) ? threads : 1;
    MomentStripeArgE2 *margs = xcalloc((size_t)nt, sizeof(MomentStripeArgE2));
    PackArgE2 *pargs = xcalloc((size_t)nt, sizeof(PackArgE2));
    pthread_t *tids = xcalloc((size_t)nt, sizeof(pthread_t));

    for (int p0 = 0; p0 < C; p0 += E2_CPASS) {
        int clen = (p0 + E2_CPASS <= C) ? E2_CPASS : (C - p0);
        int n_packs = (clen + 62) / 63;

        if (nt == 1 || n_sub < 256) {
            PackArgE2 pa = { 0, 1, n_sub, row_start, k_rows, W_N, W_kept, clen, n_packs, cols_buf + p0, col_to_pt, G1_eval, G0_rows, M_pack };
            pack_rows_e2(&pa);
        } else {
            int launched = 0;
            for (int t = 0; t < nt; t++) {
                pargs[t] = (PackArgE2){ t, nt, n_sub, row_start, k_rows, W_N, W_kept, clen, n_packs, cols_buf + p0, col_to_pt, G1_eval, G0_rows, M_pack };
                int rc = pthread_create(&tids[t], NULL, pack_rows_e2, &pargs[t]);
                if (rc != 0) {
                    for (int j = 0; j < launched; j++) pthread_join(tids[j], NULL);
                    fprintf(stderr, "ERROR: pthread_create failed for engine2_moment_worker (rc=%d)\n", rc);
                    exit(1);
                }
                launched++;
            }
            for (int t = 0; t < nt; t++) pthread_join(tids[t], NULL);
        }

        for (int t = 0; t < nt; t++) {
            margs[t] = (MomentStripeArgE2){ t, nt, n_sub, n_packs, n_stripes, M_pack, stripe_off, tri_out };
        }
        if (nt == 1) {
            engine2_moment_worker(&margs[0]);
        } else {
            int launched = 0;
            for (int t = 0; t < nt; t++) {
                int rc = pthread_create(&tids[t], NULL, engine2_moment_worker, &margs[t]);
                if (rc != 0) {
                    for (int j = 0; j < launched; j++) pthread_join(tids[j], NULL);
                    fprintf(stderr, "ERROR: pthread_create failed for engine2_moment_worker (rc=%d)\n", rc);
                    exit(1);
                }
                launched++;
            }
            for (int t = 0; t < nt; t++) pthread_join(tids[t], NULL);
        }
    }

    uint64_t bad = 0;
    int anchor_rev = (anchor_row >= row_start && anchor_row < row_start + n_sub)
                         ? (n_sub - 1 - (anchor_row - row_start))
                         : -1;
    for (int st = 0; st < n_stripes; st++) {
        int c0 = st * E2_SCOLS;
        int clen = (c0 + E2_SCOLS <= n_sub) ? E2_SCOLS : (n_sub - c0);
        const uint64_t *out = tri_out + stripe_off[st];
        int a_j = (anchor_rev >= 0) ? (anchor_rev - c0) : -1;
        for (int r = c0; r < n_sub; r++) {
            if (r == anchor_rev) continue;
            int max_j = (r - c0 < clen) ? (r - c0) : clen;
            if (max_j <= 0) continue;
            const uint64_t *orow = out + (size_t)(r - c0) * E2_SW;
            int full_w = max_j >> 6, rem_b = max_j & 63;
            for (int wd = 0; wd < full_w; wd++) {
                uint64_t v = orow[wd];
                if (a_j >= (wd << 6) && a_j < ((wd + 1) << 6)) v &= ~(1ULL << (a_j & 63));
                if (v) bad += (uint64_t)__builtin_popcountll(v);
            }
            if (rem_b > 0) {
                uint64_t v = orow[full_w] & ((1ULL << rem_b) - 1ULL);
                if (a_j >= (full_w << 6) && a_j < (full_w << 6) + rem_b) v &= ~(1ULL << (a_j & 63));
                if (v) bad += (uint64_t)__builtin_popcountll(v);
            }
        }
    }

    free(tids);
    free(pargs);
    free(margs);
    free(stripe_off);

    if (out_direct) {
        uint64_t m_eff = (uint64_t)((anchor_rev >= 0) ? (n_sub - 1) : n_sub);
        *out_direct += m_eff * (m_eff - 1) / 2;
    }
    return bad;
}

/* ============================================================================
 * Main driver (Engine 2)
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
    const char *design_path = NULL, *json_out = NULL;
    int max_weight = 4, threads = 1;
    bool check_moments = false, tamper_w4 = false;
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
        else die("unknown CLI argument");
    }
    if (!design_path) die("--design required");
    if (threads < 1 || threads > 64) die("invalid --threads");

    uint64_t t_start = now_ms();
    Design D;
    load_design(design_path, &D);
    if (max_weight < 1 || max_weight >= D.d_bperp) die("--max-weight out of range");

    SymGroup G;
    build_sym_group(&D, &G);
    int *pt_to_P = xmalloc((size_t)D.N * sizeof(int));
    for (int x = 0; x < D.N; x++) pt_to_P[x] = -1;
    for (int i = 0; i < D.k; i++) pt_to_P[D.pts_P[i]] = i;

    bool aut_verified = true;
    if (D.aut_declared) {
        for (int g = 0; g < G.n_gens; g++) {
            for (int i = 0; i < D.k; i++) {
                int j = pt_to_P[G.gen_pt[g][D.pts_P[i]]];
                if (j < 0 || D.copy_h[j] != D.copy_h[i]) die("symmetry does not preserve (P, h)");
            }
        }
    }

    /* 2. DESCENDING monomial order for A and B */
    int *a_mons = xmalloc((size_t)D.N * sizeof(int));
    int *b_mons = xmalloc((size_t)D.N * sizeof(int));
    int dim_A = 0, dim_B = 0;
    for (int m = D.N - 1; m >= 0; m--) {
        int wt = __builtin_popcount((unsigned)m);
        if (wt <= D.r) a_mons[dim_A++] = m;
        if (wt <= D.deg_B) b_mons[dim_B++] = m;
    }
    if (D.k > dim_A) die("rank(A|_P) < |P|");
    int delta_A0 = dim_A - D.k;
    int r_chk = delta_A0 + dim_B;
    int n_rows = D.k + r_chk;
    int n_base = D.N - D.k;
    int W_k = (D.k + 63) / 64;
    int W_kept = (D.n + 63) / 64;
    int W_chk = (r_chk + 63) / 64;
    int W_N = (D.N + 63) / 64;

    /* 3. Combined reverse-order panel-48 pivot selection, two-pass inversion, and C_A0 extraction */
    int *piv_mons = xmalloc((size_t)D.k * sizeof(int));
    int *nonpiv_mons = xmalloc((size_t)(delta_A0 ? delta_A0 : 1) * sizeof(int));
    uint64_t *M_inv = xmalloc((size_t)D.k * (size_t)W_k * sizeof(uint64_t));
    uint64_t *C_A0 = (delta_A0 > 0) ? xmalloc((size_t)delta_A0 * (size_t)W_k * sizeof(uint64_t)) : NULL;
    {
        uint64_t *M_all = xmalloc((size_t)dim_A * (size_t)W_k * sizeof(uint64_t));
        uint64_t *bit_mask = xcalloc((size_t)D.L * (size_t)W_k, sizeof(uint64_t));
        for (int i = 0; i < D.k; i++) {
            int p = D.pts_P[i];
            for (int b = 0; b < D.L; b++) if ((p >> b) & 1) bit_mask[(size_t)b * (size_t)W_k + (i >> 6)] |= (1ULL << (i & 63));
        }
        int *row_ids = xmalloc((size_t)dim_A * sizeof(int));
        uint64_t tail_mask = (D.k & 63) ? ((1ULL << (D.k & 63)) - 1ULL) : ~0ULL;
        for (int mi = 0; mi < dim_A; mi++) {
            row_ids[mi] = mi;
            int m = a_mons[mi];
            uint64_t *row = M_all + (size_t)mi * (size_t)W_k;
            for (int w = 0; w < W_k; w++) row[w] = ~0ULL;
            row[W_k - 1] = tail_mask;
            for (int b = 0; b < D.L; b++) if ((m >> b) & 1) {
                const uint64_t *bm = bit_mask + (size_t)b * (size_t)W_k;
                for (int w = 0; w < W_k; w++) row[w] &= bm[w];
            }
        }
        free(bit_mask);
        reverse_rref6_find_pivots_and_invert(M_all, dim_A, D.k, W_k, row_ids, M_inv, C_A0, threads);
        free(M_all);
        for (int j = 0; j < delta_A0; j++) nonpiv_mons[j] = a_mons[row_ids[j]];
        for (int j = 0; j < D.k; j++) piv_mons[j] = a_mons[row_ids[delta_A0 + j]];
        free(row_ids);
    }

    /* 4. Map kept coordinates */
    int *kept_col_of = xmalloc((size_t)D.n_parent * sizeof(int));
    int *col_to_pt = xmalloc((size_t)D.n * sizeof(int));
    int *col_to_copy = xmalloc((size_t)D.n * sizeof(int));
    for (int i = 0; i < D.n_parent; i++) kept_col_of[i] = -1;
    int kept_cnt = 0;
    for (int c = 0; c < 2; c++) {
        for (int x = 0; x < D.N; x++) {
            int pi = pt_to_P[x];
            if (pi >= 0 && D.copy_h[pi] == c) continue;
            kept_col_of[c * D.N + x] = kept_cnt;
            col_to_copy[kept_cnt] = c;
            col_to_pt[kept_cnt] = x;
            kept_cnt++;
        }
    }
    if (kept_cnt != D.n) die("kept column count mismatch");
    int *col_P_kept = xmalloc((size_t)D.k * sizeof(int));
    for (int i = 0; i < D.k; i++) col_P_kept[i] = kept_col_of[(1 - D.copy_h[i]) * D.N + D.pts_P[i]];
    int *base_pts = xmalloc((size_t)n_base * sizeof(int));
    int *pt_to_base = xmalloc((size_t)D.N * sizeof(int));
    int *col_K0 = xmalloc((size_t)n_base * sizeof(int));
    int *col_K1 = xmalloc((size_t)n_base * sizeof(int));
    {
        int bi = 0;
        for (int x = 0; x < D.N; x++) {
            if (pt_to_P[x] >= 0) { pt_to_base[x] = -1; continue; }
            pt_to_base[x] = bi; base_pts[bi] = x;
            col_K0[bi] = kept_col_of[x]; col_K1[bi] = kept_col_of[D.N + x];
            bi++;
        }
    }

    /* 5. Direct monomial evaluation (NO Mobius transform!) in point chunks of 16,384 via parallel 6-bit Gray M4RM */
    uint64_t *G1_eval = check_moments ? xcalloc((size_t)D.k * (size_t)W_N, sizeof(uint64_t)) : NULL;
    uint64_t *G0_rows = xcalloc((size_t)r_chk * (size_t)W_kept, sizeof(uint64_t));
    uint64_t *A0_eval = xcalloc((size_t)(delta_A0 ? delta_A0 : 1) * (size_t)W_N, sizeof(uint64_t));
    bool g1_id_g0_zero_ok = true;

    /* When !check_moments, verify G_1|_Pi == I_k directly via M_inv * M_piv == I_k (when check_moments, checked directly on G1_chk) */
    if (!check_moments) {
        uint64_t *M_piv = xcalloc((size_t)D.k * (size_t)W_k, sizeof(uint64_t));
        for (int j = 0; j < D.k; j++) {
            int m = piv_mons[j];
            uint64_t *row = M_piv + (size_t)j * (size_t)W_k;
            for (int i = 0; i < D.k; i++) if ((D.pts_P[i] & m) == m) row[i >> 6] |= (1ULL << (i & 63));
        }
        uint64_t *prod = xcalloc((size_t)D.k * (size_t)W_k, sizeof(uint64_t));
        m4rm6_xor_mul(M_inv, M_piv, prod, D.k, D.k, W_k, W_k, threads);
        free(M_piv);
        for (int p = 0; p < D.k; p++) {
            const uint64_t *pr = prod + (size_t)p * (size_t)W_k;
            for (int w = 0; w < W_k; w++) {
                uint64_t expw = (w == (p >> 6)) ? (1ULL << (p & 63)) : 0ULL;
                if (pr[w] != expw) g1_id_g0_zero_ok = false;
            }
        }
        free(prod);
        if (!g1_id_g0_zero_ok) die("G_1 failed identity check on punctured coordinates");
    }

    /* Compute ANF pivot-combination matrix C_B (dim_B x W_k); C_A0 was already computed in Step 3 */
    uint64_t *C_B = xcalloc((size_t)dim_B * (size_t)W_k, sizeof(uint64_t));
    {
        uint64_t *M_bp1 = xcalloc((size_t)dim_B * (size_t)W_k, sizeof(uint64_t));
        for (int i = 0; i < dim_B; i++) {
            int m = b_mons[i];
            uint64_t *row = M_bp1 + (size_t)i * (size_t)W_k;
            for (int p = 0; p < D.k; p++) if (D.copy_h[p] == 1 && ((D.pts_P[p] & m) == m)) row[p >> 6] |= (1ULL << (p & 63));
        }
        m4rm6_xor_mul(M_bp1, M_inv, C_B, dim_B, D.k, W_k, W_k, threads);
        free(M_bp1);
    }

    /* Evaluate directly on F_2^L in chunks of X_CHUNK = 16384 points (W_CHUNK = 256 words) */
    {
        enum { X_CHUNK = 16384, W_CHUNK = 256 };
        uint64_t *var_chk = xmalloc((size_t)D.L * W_CHUNK * sizeof(uint64_t));
        uint64_t *E_piv_chk = xmalloc((size_t)D.k * W_CHUNK * sizeof(uint64_t));
        uint64_t *A0_chk = xmalloc((size_t)(delta_A0 ? delta_A0 : 1) * W_CHUNK * sizeof(uint64_t));
        uint64_t *CB_chk = xmalloc((size_t)dim_B * W_CHUNK * sizeof(uint64_t));
        uint64_t *G1_chk = check_moments ? xmalloc((size_t)D.k * W_CHUNK * sizeof(uint64_t)) : NULL;

        for (int x0 = 0; x0 < D.N; x0 += X_CHUNK) {
            int xlen = (x0 + X_CHUNK <= D.N) ? X_CHUNK : (D.N - x0);
            int wlen = (xlen + 63) / 64;
            int w_off = x0 >> 6;
            uint64_t last_mask = (xlen & 63) ? ((1ULL << (xlen & 63)) - 1ULL) : ~0ULL;

            memset(var_chk, 0, (size_t)D.L * (size_t)wlen * sizeof(uint64_t));
            for (int dx = 0; dx < xlen; dx++) {
                int x = x0 + dx;
                for (int b = 0; b < D.L; b++) if ((x >> b) & 1) var_chk[(size_t)b * (size_t)wlen + (dx >> 6)] |= (1ULL << (dx & 63));
            }
            /* Direct monomial evaluation of all k pivot monomials on this chunk */
            for (int j = 0; j < D.k; j++) {
                int m = piv_mons[j];
                uint64_t *dst = E_piv_chk + (size_t)j * (size_t)wlen;
                for (int w = 0; w < wlen; w++) dst[w] = ~0ULL;
                dst[wlen - 1] = last_mask;
                for (int b = 0; b < D.L; b++) if ((m >> b) & 1) {
                    const uint64_t *vb = var_chk + (size_t)b * (size_t)wlen;
                    for (int w = 0; w < wlen; w++) dst[w] &= vb[w];
                }
            }

            /* 5a. Materialize compact G1_eval chunk if --check-moments and verify G_1|_Pi == I_k */
            if (check_moments) {
                memset(G1_chk, 0, (size_t)D.k * (size_t)wlen * sizeof(uint64_t));
                m4rm6_xor_mul(M_inv, E_piv_chk, G1_chk, D.k, D.k, W_k, wlen, threads);
                for (int p = 0; p < D.k; p++) {
                    const uint64_t *gp = G1_chk + (size_t)p * (size_t)wlen;
                    memcpy(G1_eval + (size_t)p * (size_t)W_N + w_off, gp, (size_t)wlen * sizeof(uint64_t));
                    for (int w = 0; w < wlen; w++) {
                        uint64_t v = gp[w];
                        while (v) {
                            int b = __builtin_ctzll(v);
                            int x = x0 + (w << 6) + b;
                            int pi = pt_to_P[x];
                            if (pi >= 0 && pi != p) g1_id_g0_zero_ok = false;
                            v &= v - 1;
                        }
                    }
                    int px = D.pts_P[p];
                    if (px >= x0 && px < x0 + xlen) {
                        int dx = px - x0;
                        if (((gp[dx >> 6] >> (dx & 63)) & 1ULL) != 1ULL) g1_id_g0_zero_ok = false;
                    }
                }
            }

            /* 5b. Evaluate A_0 chunk */
            if (delta_A0 > 0) {
                for (int i = 0; i < delta_A0; i++) {
                    int m = nonpiv_mons[i];
                    uint64_t *dst = A0_chk + (size_t)i * (size_t)wlen;
                    for (int w = 0; w < wlen; w++) dst[w] = ~0ULL;
                    dst[wlen - 1] = last_mask;
                    for (int b = 0; b < D.L; b++) if ((m >> b) & 1) {
                        const uint64_t *vb = var_chk + (size_t)b * (size_t)wlen;
                        for (int w = 0; w < wlen; w++) dst[w] &= vb[w];
                    }
                }
                m4rm6_xor_mul(C_A0, E_piv_chk, A0_chk, delta_A0, D.k, W_k, wlen, threads);
                for (int i = 0; i < delta_A0; i++) {
                    const uint64_t *ar = A0_chk + (size_t)i * (size_t)wlen;
                    memcpy(A0_eval + (size_t)i * (size_t)W_N + w_off, ar, (size_t)wlen * sizeof(uint64_t));
                    uint64_t *dst = G0_rows + (size_t)i * (size_t)W_kept;
                    for (int w = 0; w < wlen; w++) {
                        uint64_t v = ar[w];
                        while (v) {
                            int x = x0 + (w << 6) + __builtin_ctzll(v);
                            if (pt_to_P[x] >= 0) g1_id_g0_zero_ok = false;
                            int kc0 = kept_col_of[x], kc1 = kept_col_of[D.N + x];
                            if (kc0 >= 0) dst[kc0 >> 6] |= (1ULL << (kc0 & 63));
                            if (kc1 >= 0) dst[kc1 >> 6] |= (1ULL << (kc1 & 63));
                            v &= v - 1;
                        }
                    }
                }
            }

            /* 5c. Evaluate B-rows of G_0 on this chunk */
            memset(CB_chk, 0, (size_t)dim_B * (size_t)wlen * sizeof(uint64_t));
            m4rm6_xor_mul(C_B, E_piv_chk, CB_chk, dim_B, D.k, W_k, wlen, threads);
            for (int i = 0; i < dim_B; i++) {
                int m = b_mons[i];
                const uint64_t *cr = CB_chk + (size_t)i * (size_t)wlen;
                uint64_t *dst = G0_rows + (size_t)(delta_A0 + i) * (size_t)W_kept;
                for (int w = 0; w < wlen; w++) {
                    uint64_t mv = (w == wlen - 1) ? last_mask : ~0ULL;
                    for (int b = 0; b < D.L; b++) if ((m >> b) & 1) mv &= var_chk[(size_t)b * (size_t)wlen + w];
                    uint64_t c0v = cr[w];
                    uint64_t c1v = c0v ^ mv;
                    uint64_t v = c0v;
                    while (v) {
                        int x = x0 + (w << 6) + __builtin_ctzll(v);
                        int pi = pt_to_P[x];
                        if (pi >= 0 && D.copy_h[pi] == 0) g1_id_g0_zero_ok = false;
                        int kc0 = kept_col_of[x];
                        if (kc0 >= 0) dst[kc0 >> 6] |= (1ULL << (kc0 & 63));
                        v &= v - 1;
                    }
                    v = c1v;
                    while (v) {
                        int x = x0 + (w << 6) + __builtin_ctzll(v);
                        int pi = pt_to_P[x];
                        if (pi >= 0 && D.copy_h[pi] == 1) g1_id_g0_zero_ok = false;
                        int kc1 = kept_col_of[D.N + x];
                        if (kc1 >= 0) dst[kc1 >> 6] |= (1ULL << (kc1 & 63));
                        v &= v - 1;
                    }
                }
            }
        }
        free(G1_chk); free(CB_chk); free(A0_chk); free(E_piv_chk); free(var_chk);
    }
    free(C_B); free(C_A0);
    if (check_moments) {
        free(M_inv);
        M_inv = NULL;
    }
    if (!g1_id_g0_zero_ok) die("G_1 or G_0 puncture condition failed");

    /* 6. Direct monomial-sum localization polynomial verification (NO Mobius transform!) */
    bool localized = (D.n_loc_polys > 0);
    bool loc_verified = false;
    int loc_fb_checked = 0, loc_total_monomials = 0;
    uint8_t *in_Z = xmalloc((size_t)D.N);
    memset(in_Z, 1, (size_t)D.N);
    if (localized) {
        int *a0_piv = xmalloc((size_t)(delta_A0 ? delta_A0 : 1) * sizeof(int));
        uint64_t *A0_rref = xmalloc((size_t)(delta_A0 ? delta_A0 : 1) * (size_t)W_N * sizeof(uint64_t));
        memcpy(A0_rref, A0_eval, (size_t)delta_A0 * (size_t)W_N * sizeof(uint64_t));
        if (delta_A0 > 0) rref6_rowpanel_rref(A0_rref, delta_A0, W_N, a0_piv, threads);

        uint64_t *var_eval = xcalloc((size_t)D.L * (size_t)W_N, sizeof(uint64_t));
        for (int x = 0; x < D.N; x++) {
            for (int b = 0; b < D.L; b++) if ((x >> b) & 1) var_eval[(size_t)b * (size_t)W_N + (x >> 6)] |= (1ULL << (x & 63));
        }
        uint64_t *f_vec = xmalloc((size_t)W_N * sizeof(uint64_t));
        uint64_t *mon_v = xmalloc((size_t)W_N * sizeof(uint64_t));
        int W_A0 = (delta_A0 + 63) / 64;
        uint64_t *batch_v = xmalloc(256u * (size_t)W_N * sizeof(uint64_t));
        uint64_t *batch_rec = xmalloc(256u * (size_t)W_N * sizeof(uint64_t));
        uint64_t *batch_piv = xmalloc(256u * (size_t)(W_A0 ? W_A0 : 1) * sizeof(uint64_t));

        for (int pi = 0; pi < D.n_loc_polys; pi++) {
            loc_total_monomials += D.loc_poly_lens[pi];
            memset(f_vec, 0, (size_t)W_N * sizeof(uint64_t));
            /* Direct monomial-sum evaluation of f_pi on F_2^L */
            for (int j = 0; j < D.loc_poly_lens[pi]; j++) {
                int m = D.loc_polys[pi][j];
                for (int w = 0; w < W_N; w++) mon_v[w] = ~0ULL;
                for (int b = 0; b < D.L; b++) if ((m >> b) & 1) {
                    const uint64_t *vb = var_eval + (size_t)b * (size_t)W_N;
                    for (int w = 0; w < W_N; w++) mon_v[w] &= vb[w];
                }
                for (int w = 0; w < W_N; w++) f_vec[w] ^= mon_v[w];
            }
            for (int x = 0; x < D.N; x++) if ((f_vec[x >> 6] >> (x & 63)) & 1ULL) in_Z[x] = 0;
            for (int i = 0; i < D.k; i++) {
                int p = D.pts_P[i];
                if ((f_vec[p >> 6] >> (p & 63)) & 1ULL) die("loc poly nonzero on P");
            }
            /* Batch-check f_pi * m_B in rowspace(A_0) via parallel 6-bit Gray M4RM */
            for (int b0 = 0; b0 < dim_B; b0 += 256) {
                int bcnt = (dim_B - b0 >= 256) ? 256 : (dim_B - b0);
                memset(batch_piv, 0, (size_t)bcnt * (size_t)(W_A0 ? W_A0 : 1) * sizeof(uint64_t));
                for (int t = 0; t < bcnt; t++) {
                    int m = b_mons[b0 + t];
                    uint64_t *dst = batch_v + (size_t)t * (size_t)W_N;
                    memcpy(dst, f_vec, (size_t)W_N * sizeof(uint64_t));
                    for (int b = 0; b < D.L; b++) if ((m >> b) & 1) {
                        const uint64_t *vb = var_eval + (size_t)b * (size_t)W_N;
                        for (int w = 0; w < W_N; w++) dst[w] &= vb[w];
                    }
                    uint64_t *bp = batch_piv + (size_t)t * (size_t)(W_A0 ? W_A0 : 1);
                    for (int j = 0; j < delta_A0; j++) {
                        int pc = a0_piv[j];
                        if ((dst[pc >> 6] >> (pc & 63)) & 1ULL) bp[j >> 6] |= (1ULL << (j & 63));
                    }
                }
                memset(batch_rec, 0, (size_t)bcnt * (size_t)W_N * sizeof(uint64_t));
                if (delta_A0 > 0) m4rm6_xor_mul(batch_piv, A0_rref, batch_rec, bcnt, delta_A0, W_A0, W_N, threads);
                for (int t = 0; t < bcnt; t++) {
                    if (memcmp(batch_v + (size_t)t * (size_t)W_N, batch_rec + (size_t)t * (size_t)W_N, (size_t)W_N * sizeof(uint64_t)) != 0)
                        die("f_i * m_B NOT in rowspace(A_0)");
                    loc_fb_checked++;
                }
            }
        }
        free(batch_piv); free(batch_rec); free(batch_v); free(mon_v); free(f_vec); free(var_eval);
        free(A0_rref); free(a0_piv);
        loc_verified = true;
    }

    /* Extract localized R */
    int *R_pts = xmalloc((size_t)n_base * sizeof(int));
    int *R_to_base = xmalloc((size_t)n_base * sizeof(int));
    int *pt_to_R = xmalloc((size_t)D.N * sizeof(int));
    for (int x = 0; x < D.N; x++) pt_to_R[x] = -1;
    int n_R = 0;
    for (int x = 0; x < D.N; x++) {
        if (pt_to_P[x] >= 0) continue;
        if (!localized || in_Z[x]) {
            pt_to_R[x] = n_R; R_pts[n_R] = x; R_to_base[n_R] = pt_to_base[x]; n_R++;
        }
    }
    free(in_Z);
    if (D.aut_declared) {
        for (int g = 0; g < G.n_gens; g++) {
            for (int i = 0; i < n_R; i++) if (pt_to_R[G.gen_pt[g][R_pts[i]]] < 0) die("G does not preserve R");
        }
    }

    /* Build syn_G0 and verify slack ranks (highest-bit reduction, reverse x order) */
    uint64_t *syn_G0 = xcalloc((size_t)D.n * (size_t)W_chk, sizeof(uint64_t));
    for (int r = 0; r < r_chk; r++) {
        const uint64_t *row = G0_rows + (size_t)r * (size_t)W_kept;
        int rw = r >> 6; uint64_t rbit = 1ULL << (r & 63);
        for (int w = 0; w < W_kept; w++) {
            uint64_t v = row[w];
            while (v) { int c = (w << 6) + __builtin_ctzll(v); syn_G0[(size_t)c * (size_t)W_chk + rw] |= rbit; v &= v - 1; }
        }
    }
    int slack_beta_rk = 0, slack_syn_rk = 0, slack_joint_rk = 0;
    {
        int W_B = (dim_B + 63) / 64, W_J = W_B + W_chk;
        uint64_t **bb = xcalloc((size_t)W_B * 64u, sizeof(uint64_t *)), *bp = xcalloc((size_t)dim_B * (size_t)W_B, sizeof(uint64_t));
        uint64_t **sb = xcalloc((size_t)W_chk * 64u, sizeof(uint64_t *)), *sp = xcalloc((size_t)(dim_B + 8) * (size_t)W_chk, sizeof(uint64_t));
        uint64_t **jb = xcalloc((size_t)W_J * 64u, sizeof(uint64_t *)), *jp = xcalloc((size_t)(dim_B + 8) * (size_t)W_J, sizeof(uint64_t));
        uint64_t *bv = xmalloc((size_t)W_B * sizeof(uint64_t)), *sv = xmalloc((size_t)W_chk * sizeof(uint64_t)), *jv = xmalloc((size_t)W_J * sizeof(uint64_t));
        for (int x = D.N - 1; x >= 0; x--) {
            memset(bv, 0, (size_t)W_B * sizeof(uint64_t));
            for (int j = 0; j < dim_B; j++) if ((x & b_mons[j]) == b_mons[j]) bv[j >> 6] |= (1ULL << (j & 63));
            int pi = pt_to_P[x];
            if (pi >= 0) memcpy(sv, syn_G0 + (size_t)col_P_kept[pi] * (size_t)W_chk, (size_t)W_chk * sizeof(uint64_t));
            else {
                int bi = pt_to_base[x];
                for (int w = 0; w < W_chk; w++) sv[w] = syn_G0[(size_t)col_K0[bi] * (size_t)W_chk + w] ^ syn_G0[(size_t)col_K1[bi] * (size_t)W_chk + w];
            }
            memcpy(jv, bv, (size_t)W_B * sizeof(uint64_t));
            memcpy(jv + W_B, sv, (size_t)W_chk * sizeof(uint64_t));
            for (int w = W_B - 1; w >= 0; w--) while (bv[w]) {
                int col = (w << 6) + (63 - __builtin_clzll(bv[w]));
                if (bb[col]) { for (int ww = 0; ww <= w; ww++) bv[ww] ^= bb[col][ww]; }
                else { bb[col] = bp + (size_t)slack_beta_rk * (size_t)W_B; memcpy(bb[col], bv, (size_t)W_B * sizeof(uint64_t)); slack_beta_rk++; goto db2; }
            }
        db2:
            for (int w = W_chk - 1; w >= 0; w--) while (sv[w]) {
                int col = (w << 6) + (63 - __builtin_clzll(sv[w]));
                if (sb[col]) { for (int ww = 0; ww <= w; ww++) sv[ww] ^= sb[col][ww]; }
                else { if (slack_syn_rk >= dim_B + 8) die("slack_syn_rk overflow"); sb[col] = sp + (size_t)slack_syn_rk * (size_t)W_chk; memcpy(sb[col], sv, (size_t)W_chk * sizeof(uint64_t)); slack_syn_rk++; goto ds2; }
            }
        ds2:
            for (int w = W_J - 1; w >= 0; w--) while (jv[w]) {
                int col = (w << 6) + (63 - __builtin_clzll(jv[w]));
                if (jb[col]) { for (int ww = 0; ww <= w; ww++) jv[ww] ^= jb[col][ww]; }
                else { if (slack_joint_rk >= dim_B + 8) die("slack_joint_rk overflow"); jb[col] = jp + (size_t)slack_joint_rk * (size_t)W_J; memcpy(jb[col], jv, (size_t)W_J * sizeof(uint64_t)); slack_joint_rk++; goto dj2; }
            }
        dj2:;
        }
        free(bb); free(bp); free(sb); free(sp); free(jb); free(jp); free(bv); free(sv); free(jv);
        if (slack_beta_rk != dim_B || slack_syn_rk != dim_B || slack_joint_rk != dim_B) die("slack rank failed");
    }

    /* 7. Verify d(B^perp) */
    BperpResE2 bperp;
    verify_bperp_e2(&D, threads, &bperp);

    /* 8. Extract D_R check matrix over REVERSED column ordering + highest-bit RREF */
    int W_R = (n_R + 63) / 64;
    uint64_t **r_basis = xcalloc((size_t)(n_R ? n_R : 1), sizeof(uint64_t *));
    uint64_t *r_pool = xcalloc((size_t)(n_R ? n_R : 1) * (size_t)(W_R ? W_R : 1), sizeof(uint64_t));
    int r_R = 0;
    {
        uint64_t *row = xmalloc((size_t)(W_R ? W_R : 1) * sizeof(uint64_t));
        for (int r = delta_A0 - 1; r >= 0; r--) {
            memset(row, 0, (size_t)W_R * sizeof(uint64_t));
            const uint64_t *a0r = A0_eval + (size_t)r * (size_t)W_N;
            for (int i = 0; i < n_R; i++) {
                int x = R_pts[i];
                int rc = n_R - 1 - i;
                if ((a0r[x >> 6] >> (x & 63)) & 1ULL) row[rc >> 6] |= (1ULL << (rc & 63));
            }
            for (int w = W_R - 1; w >= 0; w--) {
                while (row[w]) {
                    int col = (w << 6) + (63 - __builtin_clzll(row[w]));
                    if (r_basis[col]) { for (int ww = 0; ww <= w; ww++) row[ww] ^= r_basis[col][ww]; }
                    else {
                        r_basis[col] = r_pool + (size_t)r_R * (size_t)W_R;
                        memcpy(r_basis[col], row, (size_t)W_R * sizeof(uint64_t));
                        r_R++;
                        goto next_hr_e2;
                    }
                }
            }
        next_hr_e2:;
        }
        free(row);
    }
    free(A0_eval);
    A0_eval = NULL;

    for (int col = 0; col < n_R; col++) {
        if (!r_basis[col]) continue;
        int w = col >> 6, bit = col & 63;
        for (int c2 = col + 1; c2 < n_R; c2++) {
            if (r_basis[c2] && ((r_basis[c2][w] >> bit) & 1ULL)) {
                for (int ww = 0; ww <= w; ww++) r_basis[c2][ww] ^= r_basis[col][ww];
            }
        }
    }
    int dim_DR = n_R - r_R;
    int W_syn = (r_R + 63) / 64;
    uint64_t *H_R_rev = xcalloc((size_t)(r_R ? r_R : 1) * (size_t)(W_R ? W_R : 1), sizeof(uint64_t));
    {
        int ri = 0;
        for (int col = 0; col < n_R; col++) {
            if (r_basis[col]) memcpy(H_R_rev + (size_t)(ri++) * (size_t)W_R, r_basis[col], (size_t)W_R * sizeof(uint64_t));
        }
    }
    uint64_t *syn_R = xcalloc((size_t)(n_R ? n_R : 1) * (size_t)(W_syn ? W_syn : 1), sizeof(uint64_t));
    for (int r = 0; r < r_R; r++) {
        const uint64_t *hr = H_R_rev + (size_t)r * (size_t)W_R;
        int rw = r >> 6; uint64_t rbit = 1ULL << (r & 63);
        for (int i = 0; i < n_R; i++) {
            int rc = n_R - 1 - i;
            if ((hr[rc >> 6] >> (rc & 63)) & 1ULL) syn_R[(size_t)i * (size_t)W_syn + rw] |= rbit;
        }
    }
    if (r_R > 0 && r_R <= 256 && dim_DR > EXHAUSTIVE_DUAL_MAX_DIM) {
        uint64_t *S_mat = xcalloc((size_t)r_R * (size_t)W_syn, sizeof(uint64_t));
        uint64_t *S_inv = xmalloc((size_t)r_R * (size_t)W_syn * sizeof(uint64_t));
        uint64_t rng = 0x20261208deadc0deULL;
        for (int i = 0; i < r_R; i++) {
            S_mat[(size_t)i * (size_t)W_syn + (i >> 6)] |= (1ULL << (i & 63));
            for (int j = i + 1; j < r_R; j++) {
                rng = splitmix64_e2(rng);
                if (rng & 1ULL) S_mat[(size_t)i * (size_t)W_syn + (j >> 6)] |= (1ULL << (j & 63));
            }
        }
        for (int i = r_R - 1; i >= 1; i--) {
            rng = splitmix64_e2(rng);
            int src = (int)(rng % (uint64_t)i);
            for (int w = 0; w < W_syn; w++) S_mat[(size_t)i * (size_t)W_syn + w] ^= S_mat[(size_t)src * (size_t)W_syn + w];
        }
        reverse_rref6_invert_square(S_mat, S_inv, r_R, W_syn, 1);
        free(S_inv);
        uint64_t *tmp_s = xcalloc((size_t)n_R * (size_t)W_syn, sizeof(uint64_t));
        for (int i = 0; i < n_R; i++) {
            const uint64_t *si = syn_R + (size_t)i * (size_t)W_syn;
            uint64_t *di = tmp_s + (size_t)i * (size_t)W_syn;
            for (int r = 0; r < r_R; r++) {
                uint64_t acc = 0;
                const uint64_t *sr = S_mat + (size_t)r * (size_t)W_syn;
                for (int w = 0; w < W_syn; w++) acc ^= sr[w] & si[w];
                if (__builtin_parityll(acc)) di[r >> 6] |= (1ULL << (r & 63));
            }
        }
        free(syn_R);
        syn_R = tmp_s;
        free(S_mat);
    }

    /* R orbits via Union-Find */
    uint8_t *is_R_anchor = xcalloc((size_t)(n_R ? n_R : 1), 1);
    int *R_rev_anchors = xmalloc((size_t)(n_R ? n_R : 1) * sizeof(int));
    int n_R_anchors = 0;
    if (!D.aut_declared) {
        for (int i = 0; i < n_R; i++) { is_R_anchor[i] = 1; R_rev_anchors[n_R_anchors++] = i; }
    } else {
        int *par = xmalloc((size_t)(n_R ? n_R : 1) * sizeof(int));
        for (int i = 0; i < n_R; i++) par[i] = i;
        for (int g = 0; g < G.n_gens; g++) {
            for (int i = 0; i < n_R; i++) {
                int j = pt_to_R[G.gen_pt[g][R_pts[i]]];
                if (j >= 0) uf_union_min(par, i, j);
            }
        }
        int *orb_max = xmalloc((size_t)(n_R ? n_R : 1) * sizeof(int));
        for (int i = 0; i < n_R; i++) orb_max[i] = -1;
        for (int i = 0; i < n_R; i++) {
            int root = uf_find(par, i);
            if (i > orb_max[root]) orb_max[root] = i;
        }
        for (int i = 0; i < n_R; i++) {
            if (uf_find(par, i) == i) {
                is_R_anchor[i] = 1;
                R_rev_anchors[n_R_anchors++] = orb_max[i];
            }
        }
        free(orb_max); free(par);
    }

    /* 9. Handle --tamper-w4 */
    int tamper_base_weight = 0;
    if (tamper_w4) {
        int sw = slack_kind_weight(tamper_slack);
        tamper_base_weight = 4 - sw;
        if (tamper_base_weight < 1 || tamper_base_weight > n_R) die("invalid tamper_base_weight");
        int t_r[4];
        for (int i = 0; i < tamper_base_weight; i++) t_r[i] = i;
        int slack_cols[4], n_sl = 0;
        if (tamper_slack == 1) slack_cols[n_sl++] = col_P_kept[0];
        else if (tamper_slack == 2) { slack_cols[n_sl++] = col_P_kept[0]; slack_cols[n_sl++] = col_P_kept[1]; }
        else if (tamper_slack == 3) {
            int kb = -1;
            for (int b = 0; b < n_base; b++) {
                bool cl = false;
                for (int i = 0; i < tamper_base_weight; i++) if (R_to_base[t_r[i]] == b) cl = true;
                if (!cl) { kb = b; break; }
            }
            if (kb < 0) die("no K point for tamper");
            slack_cols[n_sl++] = col_K0[kb]; slack_cols[n_sl++] = col_K1[kb];
        } else if (tamper_slack == 4) {
            slack_cols[n_sl++] = col_P_kept[0]; slack_cols[n_sl++] = col_P_kept[1]; slack_cols[n_sl++] = col_P_kept[2];
        } else if (tamper_slack == 5) {
            int kb = -1;
            for (int b = 0; b < n_base; b++) {
                bool cl = false;
                for (int i = 0; i < tamper_base_weight; i++) if (R_to_base[t_r[i]] == b) cl = true;
                if (!cl) { kb = b; break; }
            }
            if (kb < 0) die("no K point for tamper");
            slack_cols[n_sl++] = col_P_kept[0]; slack_cols[n_sl++] = col_K0[kb]; slack_cols[n_sl++] = col_K1[kb];
        }
        int last_r = t_r[tamper_base_weight - 1];
        for (int w = 0; w < W_syn; w++) {
            uint64_t acc = 0;
            for (int i = 0; i < tamper_base_weight - 1; i++) acc ^= syn_R[(size_t)t_r[i] * (size_t)W_syn + w];
            syn_R[(size_t)last_r * (size_t)W_syn + w] = acc;
        }
        int last_rc = n_R - 1 - last_r;
        for (int r = 0; r < r_R; r++) {
            uint64_t bit = (syn_R[(size_t)last_r * (size_t)W_syn + (r >> 6)] >> (r & 63)) & 1ULL;
            if (bit) H_R_rev[(size_t)r * (size_t)W_R + (last_rc >> 6)] |= (1ULL << (last_rc & 63));
            else H_R_rev[(size_t)r * (size_t)W_R + (last_rc >> 6)] &= ~(1ULL << (last_rc & 63));
        }
        int b_last = R_to_base[last_r];
        int c0_last = col_K0[b_last], c1_last = col_K1[b_last];
        for (int w = 0; w < W_chk; w++) {
            uint64_t sl = 0;
            for (int i = 0; i < n_sl; i++) sl ^= syn_G0[(size_t)slack_cols[i] * (size_t)W_chk + w];
            uint64_t s0 = sl, s1 = sl;
            for (int i = 0; i < tamper_base_weight - 1; i++) {
                int bi = R_to_base[t_r[i]];
                s0 ^= syn_G0[(size_t)col_K0[bi] * (size_t)W_chk + w];
                s1 ^= syn_G0[(size_t)col_K1[bi] * (size_t)W_chk + w];
            }
            syn_G0[(size_t)c0_last * (size_t)W_chk + w] = s0;
            syn_G0[(size_t)c1_last * (size_t)W_chk + w] = s1;
        }
        memset(r_basis, 0, (size_t)n_R * sizeof(uint64_t *));
        int nrk = 0;
        uint64_t *tmp = xmalloc((size_t)W_R * sizeof(uint64_t));
        for (int r = r_R - 1; r >= 0; r--) {
            memcpy(tmp, H_R_rev + (size_t)r * (size_t)W_R, (size_t)W_R * sizeof(uint64_t));
            for (int w = W_R - 1; w >= 0; w--) {
                while (tmp[w]) {
                    int col = (w << 6) + (63 - __builtin_clzll(tmp[w]));
                    if (r_basis[col]) { for (int ww = 0; ww <= w; ww++) tmp[ww] ^= r_basis[col][ww]; }
                    else { r_basis[col] = r_pool + (size_t)nrk * (size_t)W_R; memcpy(r_basis[col], tmp, (size_t)W_R * sizeof(uint64_t)); nrk++; goto ntr2; }
                }
            }
        ntr2:;
        }
        free(tmp);
        for (int col = 0; col < n_R; col++) {
            if (!r_basis[col]) continue;
            int w = col >> 6, bit = col & 63;
            for (int c2 = col + 1; c2 < n_R; c2++) {
                if (r_basis[c2] && ((r_basis[c2][w] >> bit) & 1ULL)) {
                    for (int ww = 0; ww <= w; ww++) r_basis[c2][ww] ^= r_basis[col][ww];
                }
            }
        }
        dim_DR = n_R - nrk;
    }

    /* 10. Stage 2 context */
    LinHash64E2 lh;
    linhash_init_e2(&lh, W_chk, 0x20261208e2d4e5f6ULL);
    uint64_t *h_col = xmalloc((size_t)D.n * sizeof(uint64_t));
    for (int c = 0; c < D.n; c++) h_col[c] = linhash_eval_e2(&lh, syn_G0 + (size_t)c * (size_t)W_chk);

    Stage2E2 S2;
    memset(&S2, 0, sizeof(S2));
    S2.max_w = max_weight; S2.max_slack = MAX_STAGE2_SLACK;
    S2.r_chk = r_chk; S2.W_chk = W_chk;
    S2.n_P = D.k; S2.n_base = n_base; S2.n_kept = D.n; S2.k_rows = D.k; S2.W_k = W_k; S2.W_N = W_N;
    S2.col_P_kept = col_P_kept; S2.col_K0 = col_K0; S2.col_K1 = col_K1; S2.col_to_pt = col_to_pt;
    S2.R_to_base = R_to_base; S2.piv_mons = piv_mons;
    S2.syn_G0 = syn_G0; S2.h_col = h_col; S2.G1_eval = G1_eval; S2.M_inv = M_inv;

    /* 11. Stage 1 + Stage 2 */
    uint64_t t_s0 = now_ms();
    uint64_t w1_to_w4[4] = {0, 0, 0, 0};
    bool low_dim_mode = (dim_DR <= EXHAUSTIVE_DUAL_MAX_DIM);
    bool anchored_ran = false;
    uint64_t table_items = 0, table_items_exp = 0;
    uint64_t queries[4] = {0, 0, 0, 0}, queries_exp[4] = {0, 0, 0, 0};
    int table_set_size = 0, dr_min_wt = -1;

    if (low_dim_mode) {
        int *free_cols = xmalloc((size_t)(dim_DR ? dim_DR : 1) * sizeof(int));
        int nf = 0;
        for (int col = 0; col < n_R; col++) if (!r_basis[col]) free_cols[nf++] = col;
        if (nf != dim_DR) die("D_R free column count mismatch");
        uint64_t *DR_basis = xcalloc((size_t)(dim_DR ? dim_DR : 1) * (size_t)(W_R ? W_R : 1), sizeof(uint64_t));
        for (int f = 0; f < dim_DR; f++) {
            int fc = free_cols[f];
            uint64_t *v = DR_basis + (size_t)f * (size_t)W_R;
            v[fc >> 6] |= (1ULL << (fc & 63));
            for (int col = 0; col < n_R; col++) {
                if (r_basis[col] && ((r_basis[col][fc >> 6] >> (fc & 63)) & 1ULL)) v[col >> 6] |= (1ULL << (col & 63));
            }
        }
        free(free_cols);
        int nt = (threads > 1) ? threads : 1;
        SearchArgE2 *sargs = xcalloc((size_t)nt, sizeof(SearchArgE2));
        pthread_t *tids = xcalloc((size_t)nt, sizeof(pthread_t));
        for (int t = 0; t < nt; t++) {
            sargs[t] = (SearchArgE2){ .tid = t, .nthreads = nt, .low_dim_mode = true,
                                      .dim_DR = dim_DR, .n_R = n_R, .W_R = W_R, .DR_basis = DR_basis,
                                      .max_w = max_weight, .is_anchor = is_R_anchor };
        }
        if (nt == 1) engine2_search_worker(&sargs[0]);
        else {
            int launched = 0;
            for (int t = 0; t < nt; t++) {
                int rc = pthread_create(&tids[t], NULL, engine2_search_worker, &sargs[t]);
                if (rc != 0) {
                    for (int j = 0; j < launched; j++) pthread_join(tids[j], NULL);
                    fprintf(stderr, "ERROR: pthread_create failed for engine2_search_worker (rc=%d)\n", rc);
                    exit(1);
                }
                launched++;
            }
            for (int t = 0; t < nt; t++) pthread_join(tids[t], NULL);
        }
        int bmin = INT_MAX;
        uint64_t cwc = 0;
        for (int t = 0; t < nt; t++) {
            for (int k = 0; k < 4; k++) w1_to_w4[k] += sargs[t].w1_to_w4[k];
            cwc += sargs[t].total_cw_checked;
            if (sargs[t].min_nonzero_wt < bmin) bmin = sargs[t].min_nonzero_wt;
            for (int fi = 0; fi < sargs[t].n_found; fi++) {
                s2e2_process_word(&S2, sargs[t].found_words + (size_t)fi * 16u, sargs[t].found_lens[fi], R_pts);
            }
            free(sargs[t].found_words); free(sargs[t].found_lens);
        }
        dr_min_wt = (bmin == INT_MAX) ? -1 : bmin;
        table_items = cwc;
        table_items_exp = (dim_DR == 0) ? 0ULL : ((1ULL << dim_DR) - 1ULL);
        free(sargs); free(tids); free(DR_basis);
    } else {
        if (max_weight > 7) die("high-dimensional MITM search backend supports --max-weight <= 7 only (requires dim(D_R) <= 24 for higher weights)");
        if (W_syn > 4) die("high-dimensional search backend requires r_R <= 256");
        for (int i = 0; i < n_R; i++) {
            uint64_t z = 0;
            for (int k = 0; k < W_syn; k++) z |= syn_R[(size_t)i * (size_t)W_syn + k];
            if (z == 0) {
                w1_to_w4[0]++;
                if (is_R_anchor[i]) { int idxs[1] = {i}; s2e2_process_word(&S2, idxs, 1, R_pts); }
            }
        }
        size_t s_hsz = 16; while (s_hsz < (size_t)n_R * 4) s_hsz <<= 1;
        size_t s_mask = s_hsz - 1;
        Syn4HashSlot *sh = xcalloc(s_hsz, sizeof(Syn4HashSlot));
        for (int i = 0; i < n_R; i++) {
            uint64_t sv[4] = {0, 0, 0, 0};
            for (int k = 0; k < W_syn; k++) sv[k] = syn_R[(size_t)i * (size_t)W_syn + k];
            size_t sl = (size_t)hash_syn4(sv) & s_mask;
            while (sh[sl].used) {
                if (memcmp(sh[sl].s, sv, 4 * sizeof(uint64_t)) == 0) {
                    int u = (int)sh[sl].pk;
                    w1_to_w4[1]++;
                    if (is_R_anchor[u] && max_weight >= 2) { int idxs[2] = {u, i}; s2e2_process_word(&S2, idxs, 2, R_pts); }
                }
                sl = (sl + 1) & s_mask;
            }
            memcpy(sh[sl].s, sv, 4 * sizeof(uint64_t)); sh[sl].pk = (uint64_t)i; sh[sl].used = 1;
        }
        size_t n_pairs = (size_t)n_R * (size_t)(n_R - 1) / 2;
        size_t p_hsz = 16; while (p_hsz < n_pairs * 2 + 16) p_hsz <<= 1;
        size_t p_mask = p_hsz - 1;
        Syn4HashSlot *ph = xcalloc(p_hsz, sizeof(Syn4HashSlot));
        for (int i = 0; i < n_R; i++) {
            for (int j = i + 1; j < n_R; j++) {
                uint64_t pv[4] = {0, 0, 0, 0};
                for (int k = 0; k < W_syn; k++) pv[k] = syn_R[(size_t)i * (size_t)W_syn + k] ^ syn_R[(size_t)j * (size_t)W_syn + k];
                size_t sl = (size_t)hash_syn4(pv) & s_mask;
                while (sh[sl].used) {
                    if (memcmp(sh[sl].s, pv, 4 * sizeof(uint64_t)) == 0) {
                        int s_idx = (int)sh[sl].pk;
                        if (s_idx > j) {
                            w1_to_w4[2]++;
                            if (is_R_anchor[i] && max_weight >= 3) {
                                int idxs[3] = {i, j, s_idx};
                                s2e2_process_word(&S2, idxs, 3, R_pts);
                            }
                        }
                    }
                    sl = (sl + 1) & s_mask;
                }
                sl = (size_t)hash_syn4(pv) & p_mask;
                while (ph[sl].used) {
                    if (memcmp(ph[sl].s, pv, 4 * sizeof(uint64_t)) == 0) {
                        int i0 = (int)(ph[sl].pk & 0xFFFFu), j0 = (int)(ph[sl].pk >> 16);
                        if (j0 < i) {
                            w1_to_w4[3]++;
                            if (is_R_anchor[i0] && max_weight >= 4) {
                                int idxs[4] = {i0, j0, i, j};
                                s2e2_process_word(&S2, idxs, 4, R_pts);
                            }
                        }
                    }
                    sl = (sl + 1) & p_mask;
                }
                memcpy(ph[sl].s, pv, 4 * sizeof(uint64_t));
                ph[sl].pk = (uint64_t)i | ((uint64_t)j << 16);
                ph[sl].used = 1;
            }
        }
        free(ph); free(sh);

        if (max_weight >= 5) {
            if (n_R > 1024) die("high-dim uuv_rm2 MITM limited to |R| <= 1024");
            anchored_ran = true;
            table_set_size = 3;
            size_t n_t3 = (size_t)n_R * (size_t)(n_R - 1) * (size_t)(n_R - 2) / 6;
            table_items = n_t3; table_items_exp = n_t3;
            size_t t3_hsz = 16; while (t3_hsz < n_t3 * 2 + 16) t3_hsz <<= 1;
            size_t t3_mask = t3_hsz - 1;
            Syn4HashSlot *t3h = xcalloc(t3_hsz, sizeof(Syn4HashSlot));
            for (int i = 0; i < n_R; i++) {
                for (int j = i + 1; j < n_R; j++) {
                    uint64_t s12[4] = {0, 0, 0, 0};
                    for (int k = 0; k < W_syn; k++) s12[k] = syn_R[(size_t)i * (size_t)W_syn + k] ^ syn_R[(size_t)j * (size_t)W_syn + k];
                    for (int l = j + 1; l < n_R; l++) {
                        uint64_t s123[4] = {0, 0, 0, 0};
                        for (int k = 0; k < W_syn; k++) s123[k] = s12[k] ^ syn_R[(size_t)l * (size_t)W_syn + k];
                        size_t sl = (size_t)hash_syn4(s123) & t3_mask;
                        while (t3h[sl].used) sl = (sl + 1) & t3_mask;
                        memcpy(t3h[sl].s, s123, 4 * sizeof(uint64_t));
                        t3h[sl].pk = (uint64_t)i | ((uint64_t)j << 16) | ((uint64_t)l << 32);
                        t3h[sl].used = 1;
                    }
                }
            }
            int max_q = max_weight - 4;
            for (int ai = 0; ai < n_R_anchors; ai++) {
                int rem = R_rev_anchors[ai];
                for (int q = 1; q <= max_q; q++) queries_exp[q] += comb_u64((uint64_t)rem, q);
            }
            int nt = (threads > 1) ? threads : 1;
            SearchArgE2 *sargs = xcalloc((size_t)nt, sizeof(SearchArgE2));
            pthread_t *tids = xcalloc((size_t)nt, sizeof(pthread_t));
            for (int t = 0; t < nt; t++) {
                sargs[t] = (SearchArgE2){ .tid = t, .nthreads = nt, .low_dim_mode = false,
                                          .n_R = n_R, .W_syn = W_syn, .syn_R = syn_R,
                                          .rev_anchors = R_rev_anchors, .n_anchors = n_R_anchors,
                                          .t3_hash = t3h, .t3_mask = t3_mask, .max_w = max_weight };
            }
            if (nt == 1) engine2_search_worker(&sargs[0]);
            else {
                int launched = 0;
                for (int t = 0; t < nt; t++) {
                    int rc = pthread_create(&tids[t], NULL, engine2_search_worker, &sargs[t]);
                    if (rc != 0) {
                        for (int j = 0; j < launched; j++) pthread_join(tids[j], NULL);
                        fprintf(stderr, "ERROR: pthread_create failed for engine2_search_worker (rc=%d)\n", rc);
                        exit(1);
                    }
                    launched++;
                }
                for (int t = 0; t < nt; t++) pthread_join(tids[t], NULL);
            }
            for (int t = 0; t < nt; t++) {
                for (int q = 0; q < 4; q++) queries[q] += sargs[t].queries[q];
                for (int fi = 0; fi < sargs[t].n_found; fi++) {
                    s2e2_process_word(&S2, sargs[t].found_words + (size_t)fi * 16u, sargs[t].found_lens[fi], R_pts);
                }
                free(sargs[t].found_words); free(sargs[t].found_lens);
            }
            free(sargs); free(tids); free(t3h);
        }
    }
    uint64_t search_ms = now_ms() - t_s0;

    /* 12. Verify explicit witness */
    bool witness_verified = false;
    int witness_wt = 0, witness_label_wt = 0, witness_cols[32];
    if (D.n_witness > 0 && D.n_witness <= 32) {
        bool ok = true;
        for (int i = 0; i < D.n_witness; i++) {
            int pi = pt_to_P[D.witness_F[i]];
            if (pi < 0) { ok = false; break; }
            witness_cols[i] = col_P_kept[pi];
        }
        if (ok) {
            sort_ints(witness_cols, D.n_witness);
            bool g0z = s2e2_full_zero(&S2, witness_cols, D.n_witness);
            int lwt = s2e2_label_weight(&S2, witness_cols, D.n_witness, false);
            witness_wt = D.n_witness; witness_label_wt = lwt;
            witness_verified = g0z && (lwt > 0);
        }
    }

    /* Free Stage 1/2 memory before Step 13 */
    if (S2.tables_built) { free(S2.s_P); free(S2.s_K); free(S2.s_P_bucket); free(S2.h_P); }
    if (S2.pp_built) free(S2.s_PP);
    linhash_free_e2(&lh);
    free(h_col); free(syn_G0);
    free(r_basis); free(r_pool); free(H_R_rev); free(syn_R);
    free(is_R_anchor); free(R_rev_anchors);
    free(R_pts); free(R_to_base); free(pt_to_R);
    free(M_inv);

    /* 13. Kept-column orbits via Union-Find + Moments M_1, M_2, M_3 */
    int kept_orbits = 0, max_kept_orbit = 1;
    if (!D.aut_declared) { kept_orbits = D.n; max_kept_orbit = 1; }
    else {
        int *par = xmalloc((size_t)D.n * sizeof(int));
        int *osz = xcalloc((size_t)D.n, sizeof(int));
        for (int i = 0; i < D.n; i++) par[i] = i;
        for (int g = 0; g < G.n_gens; g++) {
            for (int kc = 0; kc < D.n; kc++) {
                int v = kept_col_of[col_to_copy[kc] * D.N + (int)G.gen_pt[g][col_to_pt[kc]]];
                if (v < 0) die("symmetry broke kept columns");
                uf_union_min(par, kc, v);
            }
        }
        for (int i = 0; i < D.n; i++) osz[uf_find(par, i)]++;
        for (int i = 0; i < D.n; i++) if (osz[i] > 0) { kept_orbits++; if (osz[i] > max_kept_orbit) max_kept_orbit = osz[i]; }
        free(osz); free(par);
    }

    uint64_t moments_ms = 0;
    uint64_t m1_bad = 0, m2_bad = 0, m3_bad = 0, m3_direct = 0;
    int n_p_anchors = 0, n_s0_anchors = 0;
    bool moments_passed = false, g0_inv_verified = false, g1_equiv_verified = false;

    if (check_moments) {
        uint64_t t_m0 = now_ms();
        uint64_t *kept_par_mask = xcalloc((size_t)W_N, sizeof(uint64_t));
        for (int c = 0; c < D.n; c++) {
            int x = col_to_pt[c];
            kept_par_mask[x >> 6] ^= (1ULL << (x & 63));
        }
        for (int r = r_chk - 1; r >= 0; r--) {
            const uint64_t *row = G0_rows + (size_t)r * (size_t)W_kept;
            int wt = 0;
            for (int w = 0; w < W_kept; w++) wt += __builtin_popcountll(row[w]);
            if ((wt & 1) != 0) m1_bad++;
        }
        for (int r = D.k - 1; r >= 0; r--) {
            const uint64_t *row = G1_eval + (size_t)r * (size_t)W_N;
            int wt = 0;
            for (int w = 0; w < W_N; w++) wt += __builtin_popcountll(row[w] & kept_par_mask[w]);
            if ((wt & 1) != 1) m1_bad++;
        }
        free(kept_par_mask);

        int *p_anchors = xmalloc((size_t)D.k * sizeof(int));
        if (!D.aut_declared) {
            for (int i = 0; i < D.k; i++) p_anchors[n_p_anchors++] = i;
        } else {
            int *par = xmalloc((size_t)D.k * sizeof(int));
            for (int i = 0; i < D.k; i++) par[i] = i;
            for (int g = 0; g < G.n_gens; g++) {
                for (int i = 0; i < D.k; i++) uf_union_min(par, i, pt_to_P[G.gen_pt[g][D.pts_P[i]]]);
            }
            for (int i = 0; i < D.k; i++) if (uf_find(par, i) == i) p_anchors[n_p_anchors++] = i;
            free(par);
        }

        int *s0_anchors = xmalloc((size_t)r_chk * sizeof(int));
        if (!D.aut_declared) {
            for (int i = 0; i < r_chk; i++) s0_anchors[n_s0_anchors++] = D.k + i;
            g0_inv_verified = true; g1_equiv_verified = true;
        } else {
            int *c_piv = xmalloc((size_t)r_chk * sizeof(int));
            uint64_t *G0_rref = xmalloc((size_t)r_chk * (size_t)W_kept * sizeof(uint64_t));
            memcpy(G0_rref, G0_rows, (size_t)r_chk * (size_t)W_kept * sizeof(uint64_t));
            rref6_rowpanel_rref(G0_rref, r_chk, W_kept, c_piv, threads);

            int *pinv_arr[MAX_AUT_GENS];
            for (int g = 0; g < G.n_gens; g++) {
                pinv_arr[g] = xmalloc((size_t)D.n * sizeof(int));
                for (int kc = 0; kc < D.n; kc++) {
                    int dst = kept_col_of[col_to_copy[kc] * D.N + (int)G.gen_pt[g][col_to_pt[kc]]];
                    pinv_arr[g][dst] = kc;
                }
            }

            enum { INV_BATCH = 1024 };
            uint64_t *bv = xmalloc((size_t)INV_BATCH * (size_t)W_kept * sizeof(uint64_t));
            uint64_t *br = xmalloc((size_t)INV_BATCH * (size_t)W_kept * sizeof(uint64_t));
            uint64_t *bp = xmalloc((size_t)INV_BATCH * (size_t)W_chk * sizeof(uint64_t));
            for (int g = G.n_gens - 1; g >= 0; g--) {
                const int *pinv = pinv_arr[g];
                for (int base_r = 0; base_r < n_rows; base_r += INV_BATCH) {
                    int bcnt = (n_rows - base_r >= INV_BATCH) ? INV_BATCH : (n_rows - base_r);
                    memset(bv, 0, (size_t)bcnt * (size_t)W_kept * sizeof(uint64_t));
                    memset(bp, 0, (size_t)bcnt * (size_t)W_chk * sizeof(uint64_t));
                    for (int t = 0; t < bcnt; t++) {
                        int r = base_r + t;
                        uint64_t *dst = bv + (size_t)t * (size_t)W_kept;
                        if (r < D.k) {
                            const uint64_t *src = G1_eval + (size_t)r * (size_t)W_N;
                            int gp = pt_to_P[G.gen_pt[g][D.pts_P[r]]];
                            const uint64_t *rgp = G1_eval + (size_t)gp * (size_t)W_N;
                            for (int c = 0; c < D.n; c++) {
                                int sx = col_to_pt[pinv[c]];
                                int dx = col_to_pt[c];
                                uint64_t bit = ((src[sx >> 6] >> (sx & 63)) ^ (rgp[dx >> 6] >> (dx & 63))) & 1ULL;
                                if (bit) dst[c >> 6] |= (1ULL << (c & 63));
                            }
                        } else {
                            const uint64_t *src = G0_rows + (size_t)(r - D.k) * (size_t)W_kept;
                            for (int c = 0; c < D.n; c++) {
                                int sc = pinv[c];
                                if ((src[sc >> 6] >> (sc & 63)) & 1ULL) dst[c >> 6] |= (1ULL << (c & 63));
                            }
                        }
                        uint64_t *bpt = bp + (size_t)t * (size_t)W_chk;
                        for (int j = 0; j < r_chk; j++) {
                            int pc = c_piv[j];
                            if ((dst[pc >> 6] >> (pc & 63)) & 1ULL) bpt[j >> 6] |= (1ULL << (j & 63));
                        }
                    }
                    memset(br, 0, (size_t)bcnt * (size_t)W_kept * sizeof(uint64_t));
                    m4rm6_xor_mul(bp, G0_rref, br, bcnt, r_chk, W_chk, W_kept, threads);
                    for (int t = 0; t < bcnt; t++) {
                        if (memcmp(bv + (size_t)t * (size_t)W_kept, br + (size_t)t * (size_t)W_kept, (size_t)W_kept * sizeof(uint64_t)) != 0)
                            die("G_0 invariance or G_1 equivariance FAILED");
                    }
                }
            }
            free(bv); free(br); free(bp);
            g0_inv_verified = true; g1_equiv_verified = true;

            uint64_t *M_gen[MAX_AUT_GENS];
            for (int g = 0; g < G.n_gens; g++) {
                M_gen[g] = xcalloc((size_t)r_chk * (size_t)W_chk, sizeof(uint64_t));
                const int *pinv = pinv_arr[g];
                for (int r = 0; r < r_chk; r++) {
                    const uint64_t *gr = G0_rref + (size_t)r * (size_t)W_kept;
                    uint64_t *mr = M_gen[g] + (size_t)r * (size_t)W_chk;
                    for (int j = 0; j < r_chk; j++) {
                        int sc = pinv[c_piv[j]];
                        if ((gr[sc >> 6] >> (sc & 63)) & 1ULL) mr[j >> 6] |= (1ULL << (j & 63));
                    }
                }
            }
            free(G0_rref);

            uint64_t **sbas = xcalloc((size_t)r_chk, sizeof(uint64_t *));
            uint64_t *spool = xcalloc((size_t)r_chk * (size_t)W_chk, sizeof(uint64_t));
            int srk = 0;
            uint64_t *vc = xmalloc((size_t)W_chk * sizeof(uint64_t)), *vr = xmalloc((size_t)W_chk * sizeof(uint64_t));
            uint64_t *qv = xmalloc((size_t)(G.order + 4) * (size_t)W_chk * sizeof(uint64_t)), *vn = xmalloc((size_t)W_chk * sizeof(uint64_t));
            for (int r = r_chk - 1; r >= 0 && srk < r_chk; r--) {
                memset(vc, 0, (size_t)W_chk * sizeof(uint64_t));
                const uint64_t *row = G0_rows + (size_t)r * (size_t)W_kept;
                for (int j = 0; j < r_chk; j++) {
                    int pc = c_piv[j];
                    if ((row[pc >> 6] >> (pc & 63)) & 1ULL) vc[j >> 6] |= (1ULL << (j & 63));
                }
                memcpy(vr, vc, (size_t)W_chk * sizeof(uint64_t));
                bool in_sp = true;
                for (int w = W_chk - 1; w >= 0; w--) while (vr[w]) {
                    int col = (w << 6) + (63 - __builtin_clzll(vr[w]));
                    if (sbas[col]) { for (int ww = 0; ww <= w; ww++) vr[ww] ^= sbas[col][ww]; }
                    else { in_sp = false; goto cd2; }
                }
            cd2:
                if (in_sp) continue;
                s0_anchors[n_s0_anchors++] = D.k + r;
                int qh = 0, qt = 1;
                memcpy(qv, vc, (size_t)W_chk * sizeof(uint64_t));
                memcpy(vr, vc, (size_t)W_chk * sizeof(uint64_t));
                for (int w = W_chk - 1; w >= 0; w--) while (vr[w]) {
                    int col = (w << 6) + (63 - __builtin_clzll(vr[w]));
                    if (sbas[col]) { for (int ww = 0; ww <= w; ww++) vr[ww] ^= sbas[col][ww]; }
                    else { sbas[col] = spool + (size_t)srk * (size_t)W_chk; memcpy(sbas[col], vr, (size_t)W_chk * sizeof(uint64_t)); srk++; goto i02; }
                }
            i02:
                while (qh < qt && srk < r_chk) {
                    const uint64_t *u = qv + (size_t)(qh++) * (size_t)W_chk;
                    for (int g = 0; g < G.n_gens; g++) {
                        memset(vn, 0, (size_t)W_chk * sizeof(uint64_t));
                        for (int w = 0; w < W_chk; w++) {
                            uint64_t bits = u[w];
                            while (bits) {
                                int idx = (w << 6) + __builtin_ctzll(bits);
                                const uint64_t *mg = M_gen[g] + (size_t)idx * (size_t)W_chk;
                                for (int ww = 0; ww < W_chk; ww++) vn[ww] ^= mg[ww];
                                bits &= bits - 1;
                            }
                        }
                        memcpy(vr, vn, (size_t)W_chk * sizeof(uint64_t));
                        for (int w = W_chk - 1; w >= 0; w--) while (vr[w]) {
                            int col = (w << 6) + (63 - __builtin_clzll(vr[w]));
                            if (sbas[col]) { for (int ww = 0; ww <= w; ww++) vr[ww] ^= sbas[col][ww]; }
                            else {
                                sbas[col] = spool + (size_t)srk * (size_t)W_chk;
                                memcpy(sbas[col], vr, (size_t)W_chk * sizeof(uint64_t));
                                srk++;
                                if (qt < G.order + 4) memcpy(qv + (size_t)(qt++) * (size_t)W_chk, vn, (size_t)W_chk * sizeof(uint64_t));
                                goto ngi2;
                            }
                        }
                    ngi2:;
                    }
                }
            }
            if (srk != r_chk) die("S_0 spanning orbits incomplete");
            free(vn); free(qv); free(vr); free(vc); free(spool); free(sbas);
            for (int g = 0; g < G.n_gens; g++) { free(M_gen[g]); free(pinv_arr[g]); }
            free(c_piv);
        }

        int max_packs = (E2_CPASS + 62) / 63;
        int max_stripes = (n_rows + E2_SCOLS - 1) / E2_SCOLS;
        size_t max_tri = 0;
        for (int st = 0; st < max_stripes; st++) max_tri += (size_t)(n_rows - st * E2_SCOLS) * E2_SW;
        int *cols_buf = xmalloc((size_t)D.n * sizeof(int));
        uint64_t *M_pack = xmalloc((size_t)max_packs * (size_t)n_rows * sizeof(uint64_t));
        uint64_t *tri_out = xmalloc((max_tri ? max_tri : 1) * sizeof(uint64_t));

        m2_bad = m4rm9_check_gram_e2(G1_eval, G0_rows, col_to_pt, D.k, W_N, W_kept, D.n, -1, 0, n_rows, threads, cols_buf, M_pack, tri_out, NULL);
        for (int idx = n_s0_anchors - 1; idx >= 0; idx--) {
            m3_bad += m4rm9_check_gram_e2(G1_eval, G0_rows, col_to_pt, D.k, W_N, W_kept, D.n, s0_anchors[idx], 0, n_rows, threads, cols_buf, M_pack, tri_out, &m3_direct);
        }
        for (int idx = n_p_anchors - 1; idx >= 0; idx--) {
            m3_bad += m4rm9_check_gram_e2(G1_eval, G0_rows, col_to_pt, D.k, W_N, W_kept, D.n, p_anchors[idx], 0, D.k, threads, cols_buf, M_pack, tri_out, &m3_direct);
        }

        free(tri_out); free(M_pack); free(cols_buf);
        free(p_anchors); free(s0_anchors);
        moments_passed = (m1_bad == 0 && m2_bad == 0 && m3_bad == 0 && g0_inv_verified && g1_equiv_verified);
        moments_ms = now_ms() - t_m0;
    }

    uint64_t total_ms = now_ms() - t_start;

    int max_j = D.d_bperp + 1;
    int d_ge_state[20];
    for (int j = 5; j <= max_j; j++) {
        bool fb = false;
        for (int w = 1; w < j && w <= max_weight; w++) if (S2.accepted[w - 1] > 0) { fb = true; break; }
        if (fb) { d_ge_state[j] = 0; continue; }
        if (witness_verified && witness_wt < j) { d_ge_state[j] = 0; continue; }
        if (j - 1 <= max_weight && j <= D.d_bperp) {
            bool uns = false;
            for (int w = 1; w < j; w++) if (S2.canonical_words[w - 1] > 0 && (j - 1 - w) > MAX_STAGE2_SLACK) { uns = true; break; }
            d_ge_state[j] = uns ? -1 : 1;
        } else d_ge_state[j] = -1;
    }
    bool slack_cov_complete = true;
    for (int w = 0; w < D.d_bperp - 1; w++) if (S2.unsearched_slack_words[w] > 0) slack_cov_complete = false;

    FILE *out = stdout;
    if (json_out) {
        out = fopen(json_out, "wb");
        if (!out) die("cannot open --json-out");
    }
    int arr_len = D.d_bperp - 1;
    fprintf(out, "{\n");
    fprintf(out, "  \"schema\": \"msd_phase15_engine_v1\",\n");
    fprintf(out, "  \"engine\": \"msd_phase15_engine2\",\n");
    fprintf(out, "  \"algorithm\": \"descending_panel48_rref6_direct_bin_dr_sorted_m4rm9_gray_512\",\n");
    fprintf(out, "  \"family\": \"%s\",\n", D.family);
    fprintf(out, "  \"mode\": \"%s\",\n", localized ? "localized-two-stage" : "two-stage");
    fprintf(out, "  \"L\": %d,\n  \"r\": %d,\n  \"s\": %d,\n  \"deg_B\": %d,\n", D.L, D.r, D.s, D.deg_B);
    fprintf(out, "  \"n\": %d,\n  \"k\": %d,\n  \"r_chk\": %d,\n  \"n_parent\": %d,\n", D.n, D.k, r_chk, D.n_parent);
    fprintf(out, "  \"dim_A\": %d,\n  \"dim_B\": %d,\n", dim_A, dim_B);
    fprintf(out, "  \"G1_identity_and_G0_zero_on_punctures\": %s,\n", g1_id_g0_zero_ok ? "true" : "false");
    fprintf(out, "  \"aut_declared\": %s,\n  \"aut_group_verified\": %s,\n", D.aut_declared ? "true" : "false", aut_verified ? "true" : "false");
    fprintf(out, "  \"aut_mode\": %d,\n  \"aut_group_order\": %d,\n", D.aut_mode, G.order);
    fprintf(out, "  \"max_kept_orbit_size\": %d,\n  \"aut_kept_orbits\": %d,\n", max_kept_orbit, kept_orbits);

    fprintf(out, "  \"base\": {\n");
    fprintf(out, "    \"n_base\": %d,\n    \"n_loc_base\": %d,\n    \"delta\": %d,\n", n_base, n_R, delta_A0);
    fprintf(out, "    \"r_loc_checks\": %d,\n    \"dim_loc_dual\": %d,\n", r_R, dim_DR);
    fprintf(out, "    \"n_P\": %d,\n    \"rank_A_on_P\": %d,\n    \"double_punctures\": 0,\n", D.k, D.k);
    fprintf(out, "    \"localized\": %s,\n    \"loc_verified\": %s,\n", localized ? "true" : "false", loc_verified ? "true" : "false");
    fprintf(out, "    \"loc_max_deg\": %d,\n    \"loc_poly_count\": %d,\n    \"loc_monomials_total\": %d,\n", D.loc_max_deg, D.n_loc_polys, loc_total_monomials);
    fprintf(out, "    \"loc_fb_in_A0_checked\": %d,\n", loc_fb_checked);
    fprintf(out, "    \"hypotheses_verified\": true,\n");
    fprintf(out, "    \"bperp_distance\": %d,\n    \"bperp_zero_sum_sets\": %" PRIu64 ",\n    \"bperp_lookups\": %" PRIu64 ",\n",
            bperp.distance, bperp.zero_hits, bperp.lookups);
    fprintf(out, "    \"bperp_plotkin_base_verified\": %s,\n    \"bperp_flat_verified\": %s,\n",
            bperp.plotkin_base_verified ? "true" : "false", bperp.flat_verified ? "true" : "false");
    fprintf(out, "    \"slack_beta_rank\": %d,\n    \"slack_syn_rank\": %d,\n    \"slack_joint_rank\": %d,\n", slack_beta_rk, slack_syn_rk, slack_joint_rk);
    fprintf(out, "    \"aut_group_order\": %d,\n    \"orbits\": %d\n", G.order, n_R_anchors);
    fprintf(out, "  },\n");

    fprintf(out, "  \"tamper_w4\": %s,\n  \"tamper_slack\": \"%s\",\n  \"tamper_base_weight\": %d,\n",
            tamper_w4 ? "true" : "false", tamper_w4 ? slack_kind_name(tamper_slack) : "none", tamper_base_weight);
    fprintf(out, "  \"base_words_all_w1_to_w4\": [%" PRIu64 ", %" PRIu64 ", %" PRIu64 ", %" PRIu64 "],\n", w1_to_w4[0], w1_to_w4[1], w1_to_w4[2], w1_to_w4[3]);
    fprintf(out, "  \"base_words\": [");
    for (int i = 0; i < arr_len; i++) fprintf(out, "%s%" PRIu64, i ? ", " : "", S2.canonical_words[i]);
    fprintf(out, "],\n");
    for (int j = 5; j <= max_j; j++) fprintf(out, "  \"d_ge_%d\": %s,\n", j, d_ge_state[j] < 0 ? "null" : (d_ge_state[j] ? "true" : "false"));
    fprintf(out, "  \"explicit_witness_verified\": %s,\n  \"explicit_witness_weight\": %d,\n  \"explicit_witness_label_weight\": %d,\n",
            witness_verified ? "true" : "false", witness_wt, witness_label_wt);
    fprintf(out, "  \"explicit_witness_cols\": [");
    for (int i = 0; i < witness_wt; i++) fprintf(out, "%s%d", i ? ", " : "", witness_cols[i]);
    fprintf(out, "],\n");

    fprintf(out, "  \"search\": {\n");
    fprintf(out, "    \"code\": \"%s\",\n", localized ? "localized_D_R" : "unlocalized_D");
    fprintf(out, "    \"method\": \"%s\",\n", low_dim_mode ? "exhaustive_dual_enumeration" : "orbit_reduced_mitm");
    fprintf(out, "    \"columns\": %d,\n    \"syndrome_bits\": %d,\n    \"dim_dual\": %d,\n", n_R, r_R, dim_DR);
    fprintf(out, "    \"orbit_reduced\": %s,\n    \"anchors\": %d,\n    \"max_weight_requested\": %d,\n", D.aut_declared ? "true" : "false", n_R_anchors, max_weight);
    fprintf(out, "    \"anchored_ran\": %s,\n    \"table_set_size\": %d,\n", anchored_ran ? "true" : "false", table_set_size);
    fprintf(out, "    \"table_items\": %" PRIu64 ",\n    \"table_items_expected\": %" PRIu64 ",\n", table_items, table_items_exp);
    fprintf(out, "    \"dr_min_nonzero_weight\": ");
    if (dr_min_wt < 0) fprintf(out, "null,\n"); else fprintf(out, "%d,\n", dr_min_wt);
    fprintf(out, "    \"queries\": [%" PRIu64 ", %" PRIu64 ", %" PRIu64 ", %" PRIu64 "],\n", queries[0], queries[1], queries[2], queries[3]);
    fprintf(out, "    \"queries_expected\": [%" PRIu64 ", %" PRIu64 ", %" PRIu64 ", %" PRIu64 "]\n", queries_exp[0], queries_exp[1], queries_exp[2], queries_exp[3]);
    fprintf(out, "  },\n");

    fprintf(out, "  \"stage2\": {\n");
    fprintf(out, "    \"max_total_weight\": %d,\n    \"max_slack_weight\": %d,\n    \"syndrome_bits\": %d,\n", max_weight, MAX_STAGE2_SLACK, r_chk);
    fprintf(out, "    \"kept_copies_of_P\": %d,\n    \"base_points\": %d,\n    \"localized_base_points\": %d,\n", D.k, n_base, n_R);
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
        uint64_t np = nr * (nr - 1) / 2, nt3 = nr * (nr - 1) * (nr - 2) / 6;
        fprintf(out, "  \"moments\": {\n");
        fprintf(out, "    \"passed\": %s,\n    \"rows\": %d,\n", moments_passed ? "true" : "false", n_rows);
        fprintf(out, "    \"singles_checked\": %d,\n    \"singles_bad\": %" PRIu64 ",\n", n_rows, m1_bad);
        fprintf(out, "    \"pairs_checked\": %" PRIu64 ",\n    \"pairs_bad\": %" PRIu64 ",\n", np, m2_bad);
        fprintf(out, "    \"triples_checked\": %" PRIu64 ",\n    \"triples_bad\": %" PRIu64 ",\n", nt3, m3_bad);
        fprintf(out, "    \"triples_mode\": \"%s\",\n", D.aut_declared ? "orbit_reduced_exact_s0_and_p" : "exhaustive_exact");
        fprintf(out, "    \"p_anchors\": %d,\n    \"s0_anchors\": %d,\n", n_p_anchors, n_s0_anchors);
        fprintf(out, "    \"g0_invariance_verified\": %s,\n    \"g1_equivariance_verified\": %s,\n",
                g0_inv_verified ? "true" : "false", g1_equiv_verified ? "true" : "false");
        fprintf(out, "    \"triples_direct\": %" PRIu64 "\n", m3_direct);
        fprintf(out, "  },\n");
    }
    fprintf(out, "  \"timings_ms\": {\"total\": %" PRIu64 ", \"search\": %" PRIu64 ", \"moments\": %" PRIu64 "}\n", total_ms, search_ms, moments_ms);
    fprintf(out, "}\n");
    if (json_out) {
        if (ferror(out) || fflush(out) != 0) {
            fclose(out);
            die("write/flush failed on --json-out");
        }
        if (fclose(out) != 0) die("fclose failed on --json-out");
    } else {
        if (ferror(stdout) || fflush(stdout) != 0) die("stdout write failed");
    }

    free(G1_eval);
    free(G0_rows);
    free(col_K0); free(col_K1); free(pt_to_base); free(base_pts); free(col_P_kept);
    free(col_to_copy); free(col_to_pt); free(kept_col_of);
    free(nonpiv_mons); free(piv_mons); free(b_mons); free(a_mons); free(pt_to_P);
    for (int g = 0; g < G.n_gens; g++) { free(G.gen_pt[g]); free(G.gen_inv[g]); }
    for (int i = 0; i < D.n_loc_polys; i++) free(D.loc_polys[i]);
    free(D.witness_F); free(D.pts_Q); free(D.copy_h); free(D.pts_P); free(D.family);
    return 0;
}
