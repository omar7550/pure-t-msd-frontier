INTERNAL WORKING NOTE — DO NOT DISTRIBUTE

> Kept inside the lab's private repository. Submission to the factory catalogue, arXiv or any public forum requires explicit sign-off from the project owner.

# Phase 12: the distance-8 pure-T factory `[[55904,9632,8]]` at `γ < 0.846`, by exact degree-4 localization at `L = 15, r = 6`

Phase 12 certifies the pure-`T` magic-state factory `[[55904,9632,8]]` with overhead exponent `γ ∈ [0.845681405, 0.845681406]`, decisively breaking both the `γ < 0.860` and `γ < 0.850` barriers at exact distance 8, strictly beating Phase 11's `[[14042,2342,8]]` (`γ ∈ [0.861311817, 0.861311818]`), and pushing the finite-versus-asymptotic crossing against Wills arXiv:2608.24000v1 Lemma 4.1 from `m = 52` to **`m = 56`** (beating both `m = 52` and `m = 54`). It comes from the quadratic `(u | u+v)` parent `W = {(a, a + b) : a ∈ RM(6, 15), b ∈ RM(2, 15)}` (`2N = 65,536`, `2r + 2 = 14 < 15`), punctured once on `|P| = 9,632` points contained inside the 13,072-point zero set `Z(f)` of an explicit degree-4 localization polynomial `f ∈ RM(4, 15)` invariant under the hyperplane group `C_43 ⋊ C_2` (order 86). Because `f · RM(2, 15) ⊆ A_0` and `d(RM(2, 15)^⊥) = 8`, every low-weight base codeword of `D = A_0^⊥` (weight `≤ 7`) is provably localized to the `3,440`-point complement `R = Z(f) \ P` (`r_R = 196` checks). Exhaustive orbit-reduced MITM on `D_R` certifies **`d(D_R) ≥ 8`** (literally zero nonzero base words of weight `≤ 7`), giving `d_Z = 8` with zero Stage 2 lifts. Every number below is produced by `scripts/render_msd_phase12_note.py` from the JSON files under `data/msd_triorthogonal/phase12/`; `tests/test_msd_phase12.py` re-renders the note and fails on any difference.

## 1. Certified factory

“Certified” means: listed in `data/msd_triorthogonal/phase12/phase12_summary.json` with a certificate file in which two separately written exact C11 engines, both compiled with `-std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all -pthread`, agree on every deterministic field compared by `scripts/msd_phase12_certify.py`.

| certificate | parent | symmetry of `P` | factory | checks `r_chk` | rows `N` | `γ = ln(n/k)/ln d` (9 dp, rounded outward) | `d·k − n` | mode |
|---|---|---|---|---:|---:|---|---:|---|
| `uuv_rm2_l15_r6_hyper14_c86_s0_55904_9632` → `qc-msd-55904-9632-8.json` | `(u | u+v)`, `RM(6, 15)`, `RM(2, 15)` | `C_43 ⋊ C_2` on the low 14 bits, order 86 | `[[55904,9632,8]]` | 438 | 10,070 | [0.845681405, 0.845681406] | 21,152 | `localized-two-stage` |

**`[[55904,9632,8]]` (`L = 15`, `r = 6`, no double punctures).** `γ ∈ [0.845681405, 0.845681406]`; to 80 decimal places, rounded outward, `γ ∈ [0.84568140538568582581580975351542104028567857510366895452651745072900548681127891, 0.84568140538568582581580975351542104028567857510366895452651745072900548681127892]`. Exact integer power tests (`n^q < d^p · k^q`): `43/50` (`n^50 < d^43 * k^50`: `True`), `17/20` (`n^20 < d^17 * k^20`: `True`), `423/500` (`n^500 < d^423 * k^500`: `True`), `148/175` (`n^175 < d^148 * k^175`: `True`). `8 · 9,632 − 55,904 = 21,152 > 0`. Both engines rebuild `G_0` (438 rows) and `G_1` (9,632 rows) on all 55,904 kept columns, verify all hypotheses of Theorems 1 and 2 (rank of `RM(6, 15)` on `P` equal to 9,632; 0 double punctures; all 317 folded base checks in `rowspace(G_0)`; slack-column injectivity rank 121/121/121; localization polynomial `f ∈ RM(4, 15)` with 777 ANF monomials vanishing on `P` and `f · m ∈ rowspace(A_0)` for all 121 monomials `m ∈ RM(2, 15)`; exhaustive `d(RM(2, 15)^⊥) = 8`), exhaustively search the localized base code `D_R` (3,440 columns, 196 checks, 58 anchors) up to weight 7 (w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=0, 0 lifts needed), verify all kept-column moments `M_1, M_2` exhaustively and `M_3` via exact `G`-orbit reduction covering all `170,140,524,740` triples (0 violations), and confirm a harmful weight-8 witness on `[G_1; G_0]`. Hence `d_Z = 8`.

## 2. The localized two-stage reduction
**Setting.** Let `N = 2^L`, `A = RM(r, L)`, `B = RM(2, L)` with `2r + 2 < L`, and `W = {(a, a + b) : a ∈ A, b ∈ B} ⊆ F_2^{2N}`, with coordinates `(c, x)`, copy `c ∈ {0, 1}`, point `x ∈ F_2^L`. Let `P ⊆ F_2^L` be punctured once per point with copy bits `h(x) ∈ {0, 1}`, `Π = {(h(x), x) : x ∈ P}`, `P_c = {x ∈ P : h(x) = c}`, and `K = F_2^L \ P`. Let `G_0` denote a basis of words of `W` vanishing on `Π` restricted to the `2N − |P|` kept coordinates, and `G_1` denote `|P|` words of `W` restricting to the identity on `Π`, restricted to the kept coordinates. Put `A_0 = {a ∈ A : a|_P = 0}` and `D = A_0^⊥ ⊆ F_2^K`.

Assume (H1) `rank(A|_P) = |P|` and (H2) zero double punctures.

**Theorem 1 (two-stage reduction).** Fix a basis `b_1, …, b_m` of `B` and let `β(x) = (b_1(x), …, b_m(x))`. Under (H1), each `u ∈ D` extends uniquely to `ũ ∈ A^⊥`; set `τ(u) = β(supp(ũ) ∩ P_1)`. For any kept-column vector `e = (e_0, e_1)` with fold `u = (e_0 + e_1)|_K`, `C_1 = {x ∈ supp(u) : e_1(x) = 1}`, `S_P = {x ∈ P : e_{1 − h(x)}(x) = 1}`, and `S_K = {x ∈ K \ supp(u) : e_0(x) = e_1(x) = 1}`, we have `wt(e) = wt(u) + |S_P| + 2|S_K|` and
`G_0 e = 0`  if and only if  `u ∈ D` and `τ(u) = β(C_1 ∪ S_P ∪ S_K)`.
In particular, if `t < d(B^⊥)` and no lift of weight `≤ t` of any nonzero `u ∈ D` of weight `≤ t` satisfies `G_0 e = 0`, then `d_Z ≥ t + 1`. Conversely, if `F ⊆ P` supports a word of `B^⊥` of weight `d(B^⊥)`, then the kept copies of `F` form a harmful vector of weight `d(B^⊥)`, so `d_Z ≤ d(B^⊥)`.

**Theorem 2 (exact degree-`d_f` localization of low-weight base words).** Let `f ∈ RM(d_f, L)` with `d_f + 2 ≤ r` satisfy `P ⊆ Z(f) := {x ∈ F_2^L : f(x) = 0}`, and set `R := Z(f) \ P ⊆ K` and `D_R := (A_0|_R)^⊥ ⊆ F_2^R`. Then for every `g ∈ B = RM(2, L)`, the pointwise product `f · g` has degree `≤ d_f + 2 ≤ r` and vanishes on `P`, so `f · g ∈ A_0`. Now let `y ∈ D = A_0^⊥` have weight `wt(y) < d(B^⊥)`, and let `ŷ ∈ F_2^N` be its zero-extension to `F_2^L`. Then `z := f · ŷ` has weight `≤ wt(y) < d(B^⊥)` and satisfies
`⟨g, z⟩ = ⟨f · g, y⟩ = 0` for every `g ∈ B`,
so `z ∈ B^⊥` and hence `z = 0`. Since `f(x) = 1` on `K \ R = F_2^L \ Z(f)`, this forces `y(x) = 0` for every `x ∈ K \ R`, i.e., **`supp(y) ⊆ R` and `y ∈ D_R`**. In particular, if `d(D_R) ≥ d(B^⊥)` (zero nonzero words of weight `≤ d(B^⊥) − 1` in `D_R`), then `d(D) ≥ d(B^⊥)` and **`d_Z ≥ d(B^⊥)`** with zero Stage 2 lifts.

**Proposition 3 (exact `G`-orbit-reduced triple-moment certification).** Let `T(u, v, w) = Σ_{j} u_j v_j w_j (mod 2)` on kept columns. Suppose a point-permutation group `G` preserves `(P, h)`, `rowspace(G_0)`, and satisfies `G_1`-equivariance `g(r_p) + r_{g(p)} ∈ rowspace(G_0)` for every generator `g` of `G` and every `p ∈ P`. Suppose `M_1` and `M_2` hold exhaustively on `[G_1; G_0]`. Then:
1. Checking `T(u_1, u_2, w) = 0` for all pairs `(u_1, u_2)` of basis rows of `G_0` and all `w ∈ [G_1; G_0]` implies `T(z_1, z_2, w) = 0` for all `z_1, z_2 ∈ rowspace(G_0)` and all `w ∈ [G_1; G_0]`.
2. Checking `T(u, r_{p_0}, r_q) = 0` for all `u ∈ G_0`, one anchor `p_0` per `G`-orbit of `P`, and all `q ∈ P \ {p_0}` implies `T(z, r_p, r_q) = 0` for all `z ∈ rowspace(G_0)` and all `p, q ∈ P`.
3. Consequently `T(r_{g(p)}, r_{g(q)}, r_{g(s)}) = T(r_p, r_q, r_s)` for all `g ∈ G` and all `p, q, s ∈ P`, so checking `T(r_{p_0}, r_q, r_s) = 0` over anchored triples `(p_0, q, s)` certifies `T = 0` on all `C(N_rows, 3)` row triples with zero gaps.

**Application to `[[55904,9632,8]]`.** Here `A = RM(6, 15)` (dimension 9,949), `B = RM(2, 15)` (dimension 121), and on `F_2^15 = {0, 1} × GF(2^14)` (`GF(2^14) = F_2[x]/(x^14 + x^5 + x^3 + x + 1)`), the localization polynomial is `f(x_14, y) = 1 + Tr_14(y^43) + Tr_7(y^645) + Tr_7(y^1161) + x_14 · Tr_7(y^129) ∈ RM(4, 15)` (777 ANF monomials, max degree 4). Its zero set `Z(f)` has `13,072` points (`rank(RM(6, 15)|_{Z(f)}) = 9,828`, `dim(A_0(Z)) = 121`). Under the hyperplane group `G = C_43 ⋊ C_2` (order 86, `g_43 = 3505` and 7-fold Frobenius `y → y^128`), `Z(f)` splits into 212 orbits: `R = Z(f) \ P` comprises 58 orbits (34 on `x_14 = 0`, 24 on `x_14 = 1`; `|R| = 3,440`, `r_R = 196` checks), leaving `P` of 154 orbits (58 on `x_14 = 0`, 96 on `x_14 = 1`; `|P| = 9,632`, 4,687 punctured on copy 1 and 4,945 on copy 0). Exhaustive orbit-reduced search on `D_R` establishes `base_words_all_w1_to_w4 = [0, 0, 0, 0]` and `canonical_words = [0, 0, 0, 0, 0, 0, 0]`, so `d(D_R) ≥ 8` and `d_Z ≥ 8`. `P` contains the affine 3-flat `[113, 129, 288, 464, 2125, 2237, 2332, 2540]`, so `d_Z = 8`.

## 3. Exact integer comparisons

*Evidence class: confirmed.* Every comparison at distance 8 uses exact integer cross-multiplication `n · k′ < n′ · k` (no floating point). Published populations come from the pinned snapshot `data/msd_triorthogonal/frontier_snapshot.json` (catalogue commit `7f738166`, pure-T filter via `uuv_d4_catalogue_gates.json`, 1,522 rows; and TABLE V of arXiv:2610.06535v1, 220 rows) together with arXiv:2608.24000v1 Lemma 4.1 and Example 3.8 (`1 ≤ w < r`).

| factory | compared with | population | reference | reference `γ` (9 dp) | `n · k′` vs `n′ · k` | references at or below the factory |
|---|---|---|---|---|---|---:|
| `[[55904,9632,8]]` | catalogue | 19 rows with exact `d = 8`, any length | `[[1893,155,8]]` | [1.203444763, 1.203444764] | 8,665,120 < 18,233,376 | 0 |
| `[[55904,9632,8]]` | TABLE V | 1 row with exact `d = 8` | `[[742,36,8]]` | [1.455116791, 1.455116792] | 2,012,544 < 7,146,944 | 0 |
| `[[55904,9632,8]]` | lab certificate | Phase 11 | `[[14042,2342,8]]` | [0.861311817, 0.861311818] | 130,927,168 < 135,252,544 | 0 |
| `[[55904,9632,8]]` | lab certificate | Phase 9 | `[[14055,2329,8]]` | [0.864433636, 0.864433637] | 130,200,416 < 135,377,760 | 0 |
| `[[55904,9632,8]]` | lab certificate | Phase 8 | `[[14094,2290,8]]` | [0.873887205, 0.873887206] | 128,020,160 < 135,753,408 | 0 |
| `[[55904,9632,8]]` | lab certificate | Phase 7 | `[[3544,552,8]]` | [0.894212810, 0.894212811] | 30,859,008 < 34,135,808 | 0 |
| `[[55904,9632,8]]` | lab certificate | Phase 6 | `[[3589,507,8]]` | [0.941174756, 0.941174757] | 28,343,328 < 34,569,248 | 0 |
| `[[55904,9632,8]]` | Lemma 4.1, `d = 8` | every member with `m < 56`; lowest at `m = 54` | `[[15388204756843596,2626193752638388,8]]` | [0.850259889, 0.850259890] | 146,814,735,547,496,442,752 < 148,219,188,217,917,516,672 | 0 |
| `[[55904,9632,8]]` | Example 3.8, `d = 8` | every `m` (`1 ≤ w < r`); lowest at `m = 19` | `[[507624,16664,8]]` | [1.642984539, 1.642984544] | 931,584,256 < 4,889,434,368 | 0 |

- **Phase 11 comparison.** `[[55904,9632,8]]` strictly beats Phase 11's `[[14042,2342,8]]` (`γ ∈ [0.861311817, 0.861311818]`): `55,904 · 2,342 = 130,927,168 < 14,042 · 9,632 = 135,252,544`.
- **Lemma 4.1 crossing.** Every admissible `(h, w, r)` of distance 8 was enumerated for `m = 3, …, 56`. `[[55904,9632,8]]` beats every member with `m < 56` (best beaten at `m = 54`, `γ ∈ [0.850259889, 0.850259890]`, strictly beating both `m = 52` and `m = 54`). The first crossing moves from `m = 52` to **`m = 56`**, `(h, w, r) = (24, 25, 26)`, `[[61428138177456032,10629455860471904,8]]` (`γ ∈ [0.843610637, 0.843610638]`), whose length is more than `1,098,814,721,262` times `55,904`.
- **Thresholds.** `γ < 43/50` (`n^50 < d^43 * k^50`, 238 vs 239 digits): `True`; `γ < 17/20` (`n^20 < d^17 * k^20`, 95 vs 96 digits): `True`; `γ < 423/500` (`n^500 < d^423 * k^500`, 2374 vs 2374 digits): `True`; `γ < 148/175` (`n^175 < d^148 * k^175`, 831 vs 831 digits): `True`.

## 4. What the two independent engines check

- **Engine 1 (`scripts/msd_phase12_engine1.c`):** ascending monomial order, forward 8-bit block Gauss–Jordan (M4RI) elimination for `[G_1; G_0]` (512-bit syndromes) and `A_0`, fast Möbius evaluation of `f`, forward echelon verification of `f · RM(2, 15) ⊆ A_0` and extraction of `D_R` (256-bit syndromes), BFS group closure + explicit `G_1`-equivariance check mod `G_0`, parallel sorted binary search for `d(RM(2, 15)^⊥) = 8`, sorted pair array for weights 1–4, forward canonical order (`anchor < Q < T`) with pair-bucketed pass splitting (`pass_bits = 16`), L2-resident quantized `uint8_t max_t1_hi` filter + chained linked-list buckets (full 256-bit syndrome check; Stage 1 query loops scan ordered pair buckets), open-addressing hash tables for Stage 2 slack lookups (up to slack 3, marking `d_ge_j` indeterminate whenever a base word requires unsearched slack `> 3`), 8-wide Gray-code Stage 2 orientation scan for matched weight-7 words, duplicate-column rejection, and forward `G`-orbit-reduced moment verification.
- **Engine 2 (`scripts/msd_phase12_engine2.c`):** descending monomial order, reverse-order 6-bit block RREF for `[G_1; G_0]`, upper-triangular point-evaluation basis reduction with top-down triangular back-solve (no row elimination) for `A_0`, direct monomial-sum evaluation of `f` (no Möbius transform), highest-bit reduced basis checks for `f · RM(2, 15) ⊆ A_0` and `D_R` multiplied by a verified-invertible deterministic 256-bit `GF(2)` check scramble, union-find orbits, parallel open-addressing hash set for `d(RM(2, 15)^⊥) = 8`, open-addressing hash tables for weights 1–4, mirrored canonical order (`T < Q < anchor`) with flat contiguous counting-sorted arrays and `uint8_t min_t3_lo` filter (full 256-bit syndrome check; Stage 1 query loops scan ordered pair buckets), binary-search sorted Stage 2 slack lookups (up to slack 3, marking `d_ge_j` indeterminate whenever a base word requires unsearched slack `> 3`), 4-wide counting-order Stage 2 orientation scan for matched weight-7 words, duplicate-column rejection, and reversed `G`-orbit-reduced moment verification.

### `[[55904,9632,8]]` (design SHA-256 `7f84f0ae40afbcb6…`)

- **Matrices.** `G_1` (9,632 rows) is the identity and `G_0` (438 rows) is zero on all punctured coordinates (`True`); 55,904 kept columns.
- **Group.** Order 86 on kept columns (866 orbits, largest 86) and localized base `R` (58 orbits, largest 86); verified on `(P, h, f)`, `G_0`, `G_1` equivariance mod `G_0`, and `A_0` by both engines.
- **Hypotheses.** Rank of `RM(6, 15)` on `P`: 9,632 / 9,632; double punctures: 0; folded base checks in `rowspace(G_0)`: 317/317 (`True`); slack-column ranks (`β`, slack syndromes, joint): 121, 121, 121 (Engine 1) and 121, 121, 121 (Engine 2); localization `f · m ∈ rowspace(A_0)`: 121/121 (`True`).
- **`d(RM(2, 15)^⊥) = 8`.** 225 affine generators verified; orbit chain `[32768, 32767, 32766, 32764]`; 536,756,236 lookups, 0 zero-sum sets of weight ≤ 7; design 3-flat verified (`True`).
- **Stage 1, localized base code `D_R`.** 3,440 columns, 196-bit syndromes, 58 anchors. Table triples: `6,778,681,680` (`C(3,440, 3)`, exact match `True`). Anchored queries `[|Q|=0..3]`: `[0, 84394, 88930465, 73880531900]` (exact match `True`). All words w1..w4: `[0, 0, 0, 0]`. Canonical words — Engine 1: w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=0; Engine 2: w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=0.
- **Stage 2, streaming lifts.** 438-bit factory syndromes. Accepted/harmful lifts by total weight — Engine 1: w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=0; Engine 2: w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=0.
- **Moments.** All 10,070 singles and 50,697,415 pairs checked exhaustively; all `170,140,524,740` triples certified via exact `orbit_reduced_exact` (154 `P`-anchors, `3,430,804,073` direct triples evaluated in both engines): 0 violations (Engine 1, 371.1 s) and 0 violations (Engine 2, 350.5 s).
- **Witness.** Kept columns `[27936, 128, 276, 429, 1900, 2001, 2085, 30084]`: weight 8, `G_0 e = 0`, `wt(G_1 e) = 8`; identical in both engines: `True`.
- **Recorded full proof run (3 threads, `nice -n 15`, strict UBSan).** Engine 1: 601.1 s (search 188.0 s, moments 371.1 s); Engine 2: 614.7 s (search 240.0 s, moments 350.5 s).

## 5. Controls and negative tests

- **Injected faults of weight 4, one for each slack kind (`--tamper-w4 --tamper-slack`).** Both engines detect the injected base word in `D_R` and both zero-syndrome lifts, reject `d ≥ 5`, and agree on every deterministic field:
  - `none` (no slack column): injected base weight 4; canonical words w1=0, w2=0, w3=0, w4=1; accepted lifts w1=0, w2=0, w3=0, w4=2 (slack `none` = 2); `d ≥ 5` rejected: `True`; dual-engine agreement: `True`.
  - `P` (the kept copy of one point of `P`): injected base weight 3; canonical words w1=0, w2=0, w3=1, w4=0; accepted lifts w1=0, w2=0, w3=0, w4=2 (slack `one_P` = 2); `d ≥ 5` rejected: `True`; dual-engine agreement: `True`.
  - `PP` (the kept copies of two points of `P`): injected base weight 2; canonical words w1=0, w2=1, w3=0, w4=0; accepted lifts w1=0, w2=0, w3=0, w4=2 (slack `two_P` = 2); `d ≥ 5` rejected: `True`; dual-engine agreement: `True`.
  - `K` (both copies of one further base point): injected base weight 2; canonical words w1=0, w2=1, w3=0, w4=0; accepted lifts w1=0, w2=0, w3=0, w4=2 (slack `pair_K` = 2); `d ≥ 5` rejected: `True`; dual-engine agreement: `True`.
  - `PPP` (the kept copies of three points of `P`): injected base weight 1; canonical words w1=1, w2=0, w3=0, w4=0; accepted lifts w1=0, w2=0, w3=0, w4=2 (slack `three_P` = 2); `d ≥ 5` rejected: `True`; dual-engine agreement: `True`.
  - `PK` (the kept copy of one point of `P` and both copies of one further base point): injected base weight 1; canonical words w1=1, w2=0, w3=0, w4=0; accepted lifts w1=0, w2=0, w3=0, w4=2 (slack `one_P_and_pair_K` = 2); `d ≥ 5` rejected: `True`; dual-engine agreement: `True`.
- **Control design: all punctures on copy 0 (`control_copy0_55904_9632.json`, weights up to 4).** Same `P` and `R`, `h = 0`. Both engines confirm `base_words_all_w1_to_w4 = [0, 0, 0, 0]` and `d_ge_5 = True` (establishing `d(D_R) ≥ 5` on this weight-4 replay; `d(D_R) ≥ 8` holds independently of copy bits by the pinned full search because `A_0|_R` depends on `P` and `R` only); dual-engine agreement: `True`.
- **Positive control design: weakened localized `L = 15, r = 6` (`control_localized_r36_copy0_55744_9792.json`, `r_R = 36`, `h = 0`, weights up to 4).** Moving 160 non-pivot points of `R` into `P` preserves `rank(RM(6, 15)|_P) = 9,792` while reducing `r_R` to 36. Both engines find `base_words_all_w1_to_w4 = [0, 0, 1, 61]` and harmful lifts w1=0, w2=0, w3=1, w4=61 (least cols `[863, 8752, 8755]`), giving `d_Z ≤ 3`; dual-engine agreement: `True`.
- **Baseline gate: Phase 11 `[[14042, 2342, 8]]` (`r_D = 38`, unlocalized `R = K`, weights up to 4).** Both Phase 12 engines reproduce `base_words_all_w1_to_w4 = [0, 0, 0, 910]`, `canonical_words[0..3] = [0, 0, 0, 18]`, and 0 accepted lifts (`d_ge_5 = True`); dual-engine agreement: `True`.
- **Additional live checks in `tests/test_msd_phase12.py`:** independent Python verification of `f ∈ RM(4, 15)`, `P ⊆ Z(f)`, `f · RM(2, 15) ⊆ A_0`, `G`-invariance, and witness 3-flat; live toy-factory exact two-stage vs direct brute-force and DP comparison (including live `--tamper-w7` and localized toy test); negative tamper controls (broken `G`-invariance, corrupted `f`, duplicate points/witnesses, symlink replay protection, strict JSON duplicate-key/CRLF/NaN rejection); `ast.Assert == 0` check across all Phase 12 Python modules; `LD_PRELOAD` `pthread_create` `EAGAIN` fail-closed test (`test_pthread_create_eagain`) on all 6 worker functions; renderer `--check`; and hygiene scan.

## 6. Prior-art pin

- Observed `2026-12-07T11:45:38Z` (stored in `data/msd_triorthogonal/phase12/prior_art_pin.json`):
  - catalogue `refs/heads/main` = `7f738166c013444c401f7afde04294f8627afc4e` (matches snapshot commit: `True`).
  - open catalogue pull requests: 2 listed; factories named in titles: `[[974, 50, 9]]`; with `d ≥ 8` and `n/k ≤ 55904/9632`: `0`.
  - arXiv versions: `2608.24000` `['[v1]']`, `2610.06535` `['[v1]']`.
  - recent arXiv queries: `all:triorthogonal`: 10 listed, 0 new since Phase 11 pin; `abs:"magic state distillation"`: 10 listed, 0 new since Phase 11 pin; `abs:"weighted Reed-Muller"`: 6 listed, 0 new since Phase 11 pin.

## 7. Reproduction

```bash
uv run python scripts/msd_phase12_designs.py --check
uv run python scripts/msd_phase12_certify.py --replay dist/msd_phase12_replay --only baseline_phase11_w4
uv run python scripts/msd_phase12_certify.py --replay dist/msd_phase12_replay
uv run python scripts/render_msd_phase12_note.py --check
uv run pytest -v -W error tests/test_msd_phase12.py
```
