INTERNAL WORKING NOTE — DO NOT DISTRIBUTE

> Kept inside the lab's private repository. Submission to the factory catalogue, arXiv or any public forum requires explicit sign-off from the project owner.

# Phase 11: the distance-8 pure-T factory `[[14042,2342,8]]` at `γ < 0.862`, by streaming two-stage reduction at `r_D = 38`

Phase 11 certifies the pure-`T` magic-state factory `[[14042,2342,8]]`, strictly improving on Phase 9's `[[14055,2329,8]]` (`+13` logical magic states and `−13` physical qubits at exact distance 8). It comes from the quadratic `(u | u+v)` parent `W = {(a, a + b) : a ∈ RM(5, 13), b ∈ RM(2, 13)}`, punctured once on each point of a set `P` of 2,342 points that is a union of 23 orbits of the hyperplane group `C_13 ⋊ C_12` (order 156). Its base code `D` on the 5,850 points outside `P` has only `r_D = 38` checks (13 fewer than Phase 9's 51 checks) and already contains words of weight 4, 5, 6 and 7 — including 1,184,899,187 anchored weight-7 base supports (at least one retained per `G`-orbit) and 1,136,544,221,056 candidate lifts of weight at most 7 covered. Every number below is produced by `scripts/render_msd_phase11_note.py` from the JSON files under `data/msd_triorthogonal/phase11/`; `tests/test_msd_phase11.py` re-renders the note and fails on any difference.

## 1. Certified factory

“Certified” means: listed in `data/msd_triorthogonal/phase11/phase11_summary.json` with a certificate file in which two separately written exact C11 engines, both compiled with `-std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all -pthread`, agree on every deterministic field compared by `scripts/msd_phase11_certify.py`.

| certificate | parent | symmetry of `P` | factory | checks `r_chk` | rows `N` | `γ = ln(n/k)/ln d` (9 dp, rounded outward) | `d·k − n` | mode |
|---|---|---|---|---:|---:|---|---:|---|
| `uuv_rm2_l13_r5_hyper12_c156_s0_14042_2342` → `qc-msd-14042-2342-8.json` | `(u | u+v)`, `RM(5, 13)`, `RM(2, 13)` | `C_13 ⋊ C_12` on the low 12 bits, order 156 | `[[14042,2342,8]]` | 130 | 2,472 | [0.861311817, 0.861311818] | 4,694 | `two-stage` |

**`[[14042,2342,8]]` (`L = 13`, `r = 5`, no double punctures).** `γ ∈ [0.861311817, 0.861311818]`; to 80 decimal places, rounded outward, `γ ∈ [0.86131181738952322644233567417242195720366339275119595775794572750883156872984977, 0.86131181738952322644233567417242195720366339275119595775794572750883156872984978]`. Exact integer power tests (`n^q < d^p · k^q`): `87/100` (`n^100 < d^87 * k^100`: `True`), `173/200` (`n^200 < d^173 * k^200`: `True`), `431/500` (`n^500 < d^431 * k^500`: `True`), `603/700` (`n^700 < d^603 * k^700`: `True`). `8 · 2,342 − 14,042 = 4,694 > 0`. Both engines rebuild `G_0` (130 rows) and `G_1` (2,342 rows) on all 14,042 kept columns and the base code `D` on 5,850 points with 38 checks, verify all hypotheses of the two-stage reduction (rank of `RM(5, 13)` on `P` equal to 2,342; 0 double punctures; all 38 folded base checks in `rowspace(G_0)`; slack-column injectivity rank 92/92/92; exhaustive `d(RM(2, 13)^⊥) = 8`), enumerate every word of `D` up to weight 7 up to the group (anchored-support counts retaining at least one support per `G`-orbit: w1=0, w2=0, w3=0, w4=18, w5=1,734, w6=1,412,251, w7=1,184,899,187), cover all 1,136,544,221,056 candidate lifts of weight at most 7 against `G_0 e = 0` (using exact necessary syndrome-key filtering for slack 1–3; 0 accepted, 0 harmful), verify all kept-column moments `M_1, M_2, M_3` exhaustively (0 violations), and confirm a harmful weight-8 witness on `[G_1; G_0]`. Hence `d_Z = 8`.

## 2. The two-stage reduction
**Setting.** Let `N = 2^L`, `A, B ⊆ F_2^N` be linear codes and `W = {(a, a + b) : a ∈ A, b ∈ B} ⊆ F_2^{2N}`, with coordinates `(c, x)`, copy `c ∈ {0, 1}`, point `x ∈ F_2^L`. Let `P ⊆ F_2^L` be a set of points, `h(x) ∈ {0, 1}` a copy bit for each `x ∈ P`, `Π = {(h(x), x) : x ∈ P}` the punctured coordinates, `P_c = {x ∈ P : h(x) = c}`, and `K = F_2^L \ P`. Each `x ∈ K` has both copies kept; each `x ∈ P` has one kept copy `1 − h(x)`. Let `G_0` denote a basis of the words of `W` vanishing on `Π`, restricted to the kept coordinates, and `G_1` denote `|P|` words of `W` restricting to the identity on `Π`, restricted to the kept coordinates. A kept-column vector `e` is *harmful* when `G_0 e = 0` and `G_1 e ≠ 0`; `d_Z` is the least weight of a harmful vector. Put `A_0 = {a ∈ A : a = 0 on P}` and define the *base code*

`D = {y ∈ F_2^K : ⟨a, y⟩ = 0 for every a ∈ A_0}`.

Assume (H1) `A` restricted to `P` has rank `|P|`, and (H2) every point of `P` is punctured on exactly one copy (zero double punctures).

**Lift decomposition.** Extending `e` by zero on `Π` and writing `e = (e_0, e_1)`, its *fold* on `K` is `u = (e_0 + e_1)|_K`. The remaining entries of `e` are determined by `C_1 = {x ∈ supp(u) : e_1(x) = 1}`, `S_P = {x ∈ P : e_{1 − h(x)}(x) = 1}`, and `S_K = {x ∈ K \ supp(u) : e_0(x) = e_1(x) = 1}`, with

`wt(e) = wt(u) + |S_P| + 2 |S_K|`.

A word `u ∈ D` of weight `w` has `2^w · Σ_{s_P + 2 s_K ≤ s} C(|P|, s_P) · C(|K| − w, s_K)` lifts of weight at most `w + s`.

**Theorem (two-stage reduction).** Fix a basis `b_1, …, b_m` of `B` and let `β(x) = (b_1(x), …, b_m(x))`, `β(T) = Σ_{x ∈ T} β(x)`. Under (H1), each `u ∈ D` extends uniquely to a word `ũ ∈ A^⊥`; set `τ(u) = β(supp(ũ) ∩ P_1)`. Under (H1) and (H2), a kept-column vector `e` with quadruple `(u, C_1, S_P, S_K)` satisfies

`G_0 e = 0`  if and only if  `u ∈ D` and `τ(u) = β(C_1 ∪ S_P ∪ S_K)`.

**Corollary.** Under (H1) and (H2), for any `t < d(B^⊥)`:
1. If `e ≠ 0` has `G_0 e = 0` and `u = 0`, then `S_P ∪ S_K` is a nonempty word of `B^⊥`, so `wt(e) ≥ |S_P| + |S_K| ≥ d(B^⊥)`.
2. Otherwise `u ∈ D` is nonzero with `wt(u) ≤ wt(e)` and `e` is a lift of `u`.

Hence if no lift of weight at most `t` of any nonzero word of `D` of weight at most `t` satisfies `G_0 e = 0`, then `d_Z ≥ t + 1`. Under any point-permutation group `G` preserving `A`, `B`, `P` and `h`, it suffices to lift one canonical representative per `G`-orbit of words of `D`. Conversely, if `F ⊆ P` supports a word of `B^⊥` of weight `d(B^⊥)`, then the kept copies of `F` form a harmful vector of weight `d(B^⊥)`, so `d_Z ≤ d(B^⊥)`.

**Application to `[[14042,2342,8]]`.** Here `A = RM(5, 13)` (dimension 2,380), `B = RM(2, 13)` (dimension 92), `|P| = 2,342` (1,106 points on half `x_12 = 0` across 11 orbits, 1,236 points on half `x_12 = 1` across 12 orbits), `|K| = 5,850`, and `D` has `r_D = 38` checks. The copy rule is constant on orbits (alternating by listed orbit index within each half: 1,157 points punctured on copy 1 and 1,185 on copy 0). Base words of `D` appear from weight 4 (`base_words_all_w1_to_w4 = [0, 0, 0, 910]`; anchored-support counts w1=0, w2=0, w3=0, w4=18, w5=1,734, w6=1,412,251, w7=1,184,899,187). Each anchored base support has candidate lifts of weight at most 7 numbering: weight 4 → 34,474,614,592 (slack ≤ 3), weight 5 → 87,983,968 (slack ≤ 2), weight 6 → 149,952 (slack ≤ 1), weight 7 → 128 (slack 0), totalling 1,136,544,221,056 candidate lifts covered across all anchored base supports. `P` contains the affine 3-flat `[0, 13, 117, 120, 1974, 1979, 1987, 1998]`, so `d_Z ≤ 8`.

## 3. Exact integer comparisons

*Evidence class: confirmed.* Every comparison at distance 8 uses exact integer cross-multiplication `n · k′ < n′ · k` (no floating point). Published populations come from the pinned snapshot `data/msd_triorthogonal/frontier_snapshot.json` (catalogue commit `7f738166`, pure-T filter via `uuv_d4_catalogue_gates.json`, 1,522 rows; and TABLE V of arXiv:2610.06535v1, 220 rows) together with arXiv:2608.24000v1 Lemma 4.1 and Example 3.8.

| factory | compared with | population | reference | reference `γ` (9 dp) | `n · k′` vs `n′ · k` | references at or below the factory |
|---|---|---|---|---|---|---:|
| `[[14042,2342,8]]` | catalogue | 19 rows with exact `d = 8`, any length | `[[1893,155,8]]` | [1.203444763, 1.203444764] | 2,176,510 < 4,433,406 | 0 |
| `[[14042,2342,8]]` | TABLE V | 1 row with exact `d = 8` | `[[742,36,8]]` | [1.455116791, 1.455116792] | 505,512 < 1,737,764 | 0 |
| `[[14042,2342,8]]` | lab certificate | Phase 9 | `[[14055,2329,8]]` | [0.864433636, 0.864433637] | 32,703,818 < 32,916,810 | 0 |
| `[[14042,2342,8]]` | lab certificate | Phase 8 | `[[14094,2290,8]]` | [0.873887205, 0.873887206] | 32,156,180 < 33,008,148 | 0 |
| `[[14042,2342,8]]` | lab certificate | Phase 7 | `[[3544,552,8]]` | [0.894212810, 0.894212811] | 7,751,184 < 8,300,048 | 0 |
| `[[14042,2342,8]]` | lab certificate | Phase 6 | `[[3589,507,8]]` | [0.941174756, 0.941174757] | 7,119,294 < 8,405,438 | 0 |
| `[[14042,2342,8]]` | Lemma 4.1, `d = 8` | every member with `m < 52`; lowest at `m = 50` | `[[965973590168268,159926316674356,8]]` | [0.864858795, 0.864858796] | 2,245,685,338,741,306,952 < 2,262,310,148,174,083,656 | 0 |
| `[[14042,2342,8]]` | Example 3.8, `d = 8` | every `m`; lowest at `m = 19` | `[[507624,16664,8]]` | [1.642984539, 1.642984544] | 233,995,888 < 1,188,855,408 | 0 |

- **Phase 9 comparison.** `[[14042,2342,8]]` strictly beats Phase 9's `[[14055,2329,8]]` (`γ ∈ [0.864433636, 0.864433637]`): `14,042 · 2,329 = 32,703,818 < 14,055 · 2,342 = 32,916,810`.
- **Lemma 4.1 crossing.** Every admissible `(h, w, r)` of distance 8 was enumerated for `m = 3, …, 52`. `[[14042,2342,8]]` beats every member with `m < 52` (best below crossing at `m = 50`, `γ ∈ [0.864858795, 0.864858796]`). The crossing remains at `m = 52`, `(h, w, r) = (22, 23, 24)`, `[[3855250900403824,648348726966672,8]]` (`γ ∈ [0.857327615, 0.857327616]`), whose length is more than `274,551,410,084` times `14,042`.
- **Thresholds.** `γ < 87/100` (`n^100 < d^87 * k^100`, 415 vs 416 digits): `True`; `γ < 173/200` (`n^200 < d^173 * k^200`, 830 vs 831 digits): `True`; `γ < 431/500` (`n^500 < d^431 * k^500`, 2074 vs 2075 digits): `True`; `γ < 603/700` (`n^700 < d^603 * k^700`, 2904 vs 2904 digits): `True`.

## 4. What the two independent engines check

- **Engine 1 (`scripts/msd_phase11_engine1.c`):** ascending monomial order, forward row Gauss–Jordan elimination for `[G_1; G_0]` and `A_0`, BFS group closure, sorted binary search for `d(RM(2, 13)^⊥) = 8`, sorted pair array for weights 1–4, forward canonical order (`anchor < Q < T`) with pair-bucketed pass splitting (`pass_bits = 17`), L2-resident quantized `uint8_t max_t1_hi` filter (valid for base lengths `< 8,160`; here `5,850`) + chained linked-list buckets (exact 64-bit syndrome verify), open-addressing hash tables for Stage 2 slack lookups, 8-wide Gray-code unrolled weight-7 lift scan on `w0`, and `l > j` column-major moment accumulation.
- **Engine 2 (`scripts/msd_phase11_engine2.c`):** descending monomial order, reverse-order RREF for `[G_1; G_0]`, point-evaluation basis reduction (no row elimination) for `D` multiplied by a verified-invertible deterministic `GF(2)` check scramble, highest-bit reduced basis checks + union-find orbits, open-addressing hash set for `d(RM(2, 13)^⊥) = 8`, open-addressing hash tables for weights 1–4, mirrored canonical order (`T < Q < anchor`) with flat contiguous counting-sorted arrays and `uint8_t min_t3_lo` filter (valid for base lengths `< 8,192`; here `5,850`), sorted arrays with binary search for Stage 2 slack lookups, 4-wide counting-order weight-7 lift scan checking `w1` first, and `l < i` column-major moment accumulation.

### `[[14042,2342,8]]` (design SHA-256 `456e9c029bf65743…`)

- **Matrices.** `G_1` (2,342 rows) is the identity and `G_0` (130 rows) is zero on all punctured coordinates (`True`); 14,042 kept columns.
- **Group.** Order 156 on kept columns (125 orbits, largest 156) and base points (51 orbits, largest 156); verified on `G_0`, `[G_1; G_0]`, and `A_0` by both engines.
- **Hypotheses.** Rank of `RM(5, 13)` on `P`: 2,342 / 2,342; double punctures: 0; folded base checks in `rowspace(G_0)`: 38/38 (`True`); slack-column ranks (`β`, slack syndromes, joint): 92, 92, 92 (Engine 1) and 92, 92, 92 (Engine 2).
- **`d(RM(2, 13)^⊥) = 8`.** 169 affine generators verified; orbit chain `[8192, 8191, 8190, 8188]`; 33,525,772 lookups, 0 zero-sum sets of weight ≤ 7; design 3-flat verified (`True`).
- **Stage 1, base code `D`.** 5,850 columns, 38-bit syndromes, 51 anchors. Table triples: `33,349,828,200` (`C(5,850, 3)`, exact match `True`). Anchored queries `[|Q|=0..3]`: `[0, 118821, 224895605, 330097336791]` (exact match `True`). All words w1..w4: `[0, 0, 0, 910]`. Anchored supports found (`canonical_words`, retaining at least one support per `G`-orbit) — Engine 1: w1=0, w2=0, w3=0, w4=18, w5=1,734, w6=1,412,251, w7=1,184,899,187; Engine 2: w1=0, w2=0, w3=0, w4=18, w5=1,734, w6=1,412,251, w7=1,184,899,187.
- **Stage 2, streaming lifts.** 130-bit factory syndromes. Candidate lifts covered by base-word weight — Engine 1: w4=620,543,062,656, w5=152,564,200,512, w6=211,769,861,952, w7=151,667,095,936; Engine 2: w4=620,543,062,656, w5=152,564,200,512, w6=211,769,861,952, w7=151,667,095,936 (total `1,136,544,221,056`). Accepted/harmful lifts by total weight — Engine 1: w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=0; Engine 2: w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=0. Least anchored base support: `[3, 649, 6748, 6969]` (weight 4, identical in both engines: `True`).
- **Moments.** All 2,472 singles, 3,054,156 pairs, and 2,514,588,440 triples of rows of `[G_1; G_0]` on the 14,042 kept columns: 0 violations (Engine 1, 33.1 s) and 0 violations (Engine 2, 30.1 s).
- **Witness.** Kept columns `[7007, 12, 7114, 7117, 1780, 8777, 1792, 1802]`: weight 8, `G_0 e = 0`, `wt(G_1 e) = 8`; identical in both engines: `True`.
- **Recorded full proof run (3 threads, `nice -n 15`, strict UBSan).** Engine 1: 1035.6 s (search 999.2 s, moments 33.1 s); Engine 2: 1631.7 s (search 1596.3 s, moments 30.1 s).

## 5. Controls and negative tests

- **Injected faults of weight 4, one for each slack kind (`--tamper-w4 --tamper-slack`).** Both engines detect the injected base word and both zero-syndrome lifts, reject `d ≥ 5`, and agree on every deterministic field:
  - `none` (no slack column): injected base weight 4; canonical words w1=0, w2=0, w3=0, w4=19; accepted lifts w1=0, w2=0, w3=0, w4=2 (slack `none` = 2); `d ≥ 5` rejected: `True`; dual-engine agreement: `True`.
  - `P` (the kept copy of one point of `P`): injected base weight 3; canonical words w1=0, w2=0, w3=1, w4=18; accepted lifts w1=0, w2=0, w3=0, w4=2 (slack `one_P` = 2); `d ≥ 5` rejected: `True`; dual-engine agreement: `True`.
  - `PP` (the kept copies of two points of `P`): injected base weight 2; canonical words w1=0, w2=1, w3=0, w4=18; accepted lifts w1=0, w2=0, w3=0, w4=2 (slack `two_P` = 2); `d ≥ 5` rejected: `True`; dual-engine agreement: `True`.
  - `K` (both copies of one further base point): injected base weight 2; canonical words w1=0, w2=1, w3=0, w4=18; accepted lifts w1=0, w2=0, w3=0, w4=2 (slack `pair_K` = 2); `d ≥ 5` rejected: `True`; dual-engine agreement: `True`.
  - `PPP` (the kept copies of three points of `P`): injected base weight 1; canonical words w1=1, w2=0, w3=0, w4=18; accepted lifts w1=0, w2=0, w3=0, w4=2 (slack `three_P` = 2); `d ≥ 5` rejected: `True`; dual-engine agreement: `True`.
  - `PK` (the kept copy of one point of `P` and both copies of one further base point): injected base weight 1; canonical words w1=1, w2=0, w3=0, w4=18; accepted lifts w1=0, w2=0, w3=0, w4=2 (slack `one_P_and_pair_K` = 2); `d ≥ 5` rejected: `True`; dual-engine agreement: `True`.
- **Control design: all punctures on copy 0 (`control_copy0_14042_2342.json`, weights up to 4).** Same `P` (18 canonical weight-4 base words), `P_1 = ∅`, `τ = 0`. Both engines find 18 harmful weight-4 lifts (all `none` slack, least cols `[2, 529, 4857, 5011]`), giving `d_Z ≤ 4`; dual-engine agreement: `True`.
- **Control design: only the two fixed points on copy 1 (`control_fixed_points_14042_2342.json`, weights up to 5).** Same `P` (18 canonical weight-4 and 1,734 canonical weight-5 base words). Both engines find harmful lifts w1=0, w2=0, w3=0, w4=9, w5=473 (`none` = 481, `one_P` = 1), giving `d_Z ≤ 4`; dual-engine agreement: `True`.
- **Additional live checks in `tests/test_msd_phase11.py`:** independent Python/NumPy reconstruction of `G_0` and direct verification of `τ(u) = β(C_1 ∪ S_P ∪ S_K)` on the lightest base word; live toy-factory exact two-stage vs direct brute-force comparison (including live `--tamper-w7`); negative tamper controls (broken `G`-invariance, bad copy bits, malformed inputs); `LD_PRELOAD` `pthread_create` `EAGAIN` fail-closed test on all 4 worker functions; renderer `--check`; and hygiene scan.

## 6. Prior-art pin

- Observed `2026-12-04T22:22:36Z` (stored in `data/msd_triorthogonal/phase11/prior_art_pin.json`):
  - catalogue `refs/heads/main` = `7f738166c013444c401f7afde04294f8627afc4e` (matches snapshot commit: `True`).
  - open catalogue pull requests: 2 listed; factories named in titles: `[[979, 45, 9], [1008, 16, 11]]`; with `d ≥ 8` and `n/k ≤ 14042/2342`: `0`.
  - arXiv versions: `2608.24000` `['[v1]']`, `2610.06535` `['[v1]']`.
  - recent arXiv queries: `all:triorthogonal`: 10 listed, 0 new since Phase 9 pin; `abs:"magic state distillation"`: 10 listed, 0 new since Phase 9 pin; `abs:"weighted Reed-Muller"`: 6 listed, 0 new since Phase 9 pin.

## 7. Reproduction

```bash
uv run python scripts/msd_phase11_designs.py --check
uv run python scripts/msd_phase11_certify.py --replay dist/msd_phase11_replay --only main_inject_K --only main_inject_PK --only ctrl_copy0_w4
uv run python scripts/msd_phase11_certify.py --replay dist/msd_phase11_replay
uv run python scripts/render_msd_phase11_note.py --check
uv run pytest -q tests/test_msd_phase11.py
```
