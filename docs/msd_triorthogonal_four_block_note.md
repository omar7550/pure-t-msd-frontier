# Distance-3 pure-T factories from one-copy punctures of the four-block parent

## 1. Results

Six binary pure-`T^{⊗k}` generalised triorthogonal (CSS) factories with exact `d_Z = 3`. Each one strictly lowers the overhead exponent `γ = log(n/k)/log 3` of every distance-3 pure-T factory with `n' ≤ n`, both in Table 1 of Jain–Wills–Singh, arXiv:2610.06535 (Oct 2026), and in the live factory catalogue that accompanies it (`shubhamj810/magic-state-factory-repo`, commit `7f73816`, 10 Nov 2026, 1,525 pure-T rows). For the five records at `n ≤ 1000` the prior best is the same entry in both sources. For `[[1574,474,3]]` the table lists the live catalogue's prior best; the paper's is `[[750,210,3]]`, `γ = 1.158703`.

| factory | `L` | removed 4-flats | `N = k + r` | `γ` | prior best `γ` at `n' ≤ n` | best d=3 for `n ≤` | best at any `d` for `n ≤` | dominates | `A_3` | certificate |
|---|---:|---:|---:|---:|---|---:|---:|---|---:|---|
| **`[[209,47,3]]`** | 6 | 0 | 56 | **1.358247** | `[[208,44,3]]` 1.413919 | 260 | 242 | `[[210,46,3]]` | 2,910 | `data/msd_triorthogonal/qc-msd-209-47-3.json` |
| **`[[359,89,3]]`** | 7 | 1 | 99 | **1.269498** | `[[359,87,3]]` 1.290186 | 404 | 404 | `[[359,87,3]]`, `[[360,88,3]]` | 7,767 | `data/msd_triorthogonal/qc-msd-359-89-3.json` |
| **`[[407,105,3]]`** | 7 | 0 | 115 | **1.233240** | `[[406,102,3]]` 1.257387 | 507 | 425 | `[[408,104,3]]`, `[[407,101,3]]` | 11,747 | `data/msd_triorthogonal/qc-msd-407-105-3.json` |
| **`[[654,178,3]]`** | 8 | 3 | 189 | **1.184516** | `[[606,162,3]]` 1.200864 | 678 | 678 | `[[655,177,3]]` | 25,770 | `data/msd_triorthogonal/qc-msd-654-178-3.json` |
| **`[[798,226,3]]`** | 8 | 0 | 237 | **1.148334** | `[[750,210,3]]` 1.158703 | 1,576 | 845 | `[[800,224,3]]` | 49,716 | `data/msd_triorthogonal/qc-msd-798-226-3.json` |
| `[[1574,474,3]]` (outside `n ≤ 1000`) | 9 | 0 | 486 | 1.092440 | `[[1199,337,3]]` 1.155239 (live) | 2,359 | — | `[[1577,471,3]]` | 215,813 | `data/msd_triorthogonal/qc-msd-1574-474-3.json` |

How to read the table:

- **"best d=3 for n ≤ X"**: no catalogued distance-3 pure-T factory with `n' ≤ X` has a lower `γ`. The first lower catalogue entries are `[[261,59,3]]`, `[[405,101,3]]`, `[[508,132,3]]`, `[[679,185,3]]`, `[[1577,471,3]]` and `[[2360,712,3]]`.
- **"best at any d for n ≤ X"**: the same comparison taken against every `d ≥ 3` entry, with `γ = log(n/k)/log d`. The first lower entries are `[[243,37,4]]`, `[[405,101,3]]`, `[[426,80,4]]`, `[[679,185,3]]` and `[[846,122,6]]`.
- **"dominates"**: listed entries with `n' ≥ n`, `k' ≤ k` and `d' ≤ 3`.

**Headline.** `[[798,226,3]]` has `γ = 1.148334` (`n/k = 3.530973`). The lowest distance-3 exponent at `n ≤ 1000` in Table 3 of arXiv:2610.06535 is `[[750,210,3]]`, printed `γ = 1.159` (exactly 1.158703); the live catalogue's best is the same entry. For every `n ≤ 845`, `[[798,226,3]]` is the lowest-`γ` pure-T factory known at any distance.

**Regime coverage.**

| regime | outcome |
|---|---|
| `n ≤ 128` (Regime 1) | No record. Section 5 proves that the method cannot reach `k ≥ 20` at `L = 5` when `a ≥ 1`, which is what `[[108,20,3]]` would need. The `a = 0` case (`[[107,21,3]]`) was sampled without success. |
| `n ∈ [101, 500]` (Regime 2) | New records `[[209,47,3]]`, `[[359,89,3]]` and `[[407,105,3]]`. |
| `n ≤ 1000` | New records `[[654,178,3]]` and `[[798,226,3]]`; the latter beats Table 3's `d = 3` entry. |
| `d = 4, 5` | Not attempted. The design analysis below is specific to `d = 3`. |
| CCZ / CS targets | Not attempted. |

## 2. The four-block parent and one-copy designs

### 2.1 The parent

Fix `L ≥ 4` and let `V = F_2^L`. Let `S` be `V` minus a list of pairwise disjoint affine 4-flats, with its `M` points numbered in increasing order. Write `Q_S` for the span of the functions `1, x_i, x_i x_j` restricted to `S` ("quadratics on `S`"), and let `F = Q_S^⊥ ⊆ F_2^S`. For `S = V`, `F = RM(2,L)^⊥ = RM(L-3,L)`. Let `A` be the span of `1, x_0, .., x_{L-1}` on `S`.

On the `4M` coordinates `(b, p)`, `b ∈ {0,1,2,3}`, `p ∈ S`, the parent `W` is spanned by the following rows:

- `(f, f, f, f)` for `f ∈ F`;
- `(0, a, 0, a)` for `a ∈ A`;
- `(0, 0, a, a)` for `a ∈ A`.

This is the `four-block` family of the catalogue, with the same numbering `b·M + i` and the same reduced basis of `F` (`qc_lab.msd_triorthogonal.four_block_parent`). With this numbering, our `columns_sha256` is directly comparable with the catalogue's construction digests.

**Lemma 1.** Every single, pair and triple moment of `W` is even.

*Proof.* Consider a product of at most three rows.

- If no `A`-type row occurs, every block carries the same product, so the weight is a multiple of 4.
- If an `A`-type row occurs and the product is supported on exactly two blocks, the weight is twice an integer.
- Otherwise the product lives on block 3 alone. It is then `f·a·a'` with `f ∈ F`, whose weight is `⟨f, aa'⟩ = 0` because `aa' ∈ Q_S`. Or it is `aa'` or `aa'a''` with `a, a', a'' ∈ A`. Such a product is the indicator of an affine subspace of `V` of codimension `c ≤ 3`, of size `2^{L-c}`, which is even because `L ≥ 4`. Each removed 4-flat meets that subspace in an affine subspace of dimension `≥ 1`, or not at all, so the weight on `S` is also even. ∎

Puncturing `W` at an independent coordinate set `J` therefore gives a pure-T factory with `k = |J|` (Bravyi–Haah; Haah–Hastings). The outputs are the rows `w_j` with `w_j|_J = e_j`, and the checks are `W_J = {w : w|_J = 0}`, both restricted to the kept coordinates. Section 3 re-derives every claimed property directly from the matrices.

**Lemma 2 (accepted faults).** Fault sets `e` on the kept coordinates with `G_0 e = 0` correspond bijectively, by projection, to codewords `ẽ ∈ W^⊥`. The fault `e` is harmful (`G_1 e ≠ 0`) iff `ẽ|_J ≠ 0`.

*Proof.* Extend `e` by `ẽ_j = ⟨w_j|_{kept}, e⟩` on `J`. ∎

Consequently, `J` is independent and `d_Z ≥ 3` iff every nonzero `ẽ ∈ W^⊥` has at least 3 nonzero coordinates outside `J`.

### 2.2 One-copy designs

A one-copy design is a point set `Z ⊆ S` together with two functions `h_1, h_2 ∈ F`. Its puncture set contains exactly one copy of every point outside `Z`:

`J = { (b(p), p) : p ∈ S \ Z }`, with `b(p) = h_1(p) + 2 h_2(p)`.

Hence `k = M − |Z|` and `n = 3M + |Z|`. When `Q_S` has full dimension `D = 1 + L + C(L,2)`, the number of checks is `r = dim W − k = |Z| − D + 2L + 2`.

Write `h = (h_1, h_2)` and `ε(b) = (b & 1, b >> 1) ∈ F_2^2`, and identify a `2 × L` binary matrix with a `2L`-bit integer. Let `K = {q ∈ Q_S : q|_Z = 0}`, and for a quadratic `q` define

`Φ(q) = Σ_{p ∈ S} q(p) h(p) p^T`  (a `2 × L` matrix; row `s` has entries `Φ(q)_{s,i} = ⟨q h_s, x_i⟩`).

Because `h_s ∈ F`, also `Σ_p q(p) h_s(p) = ⟨q, h_s⟩ = 0`. For `t ∈ F_2^Z`, the quadratics with `q|_Z = t` form a coset of `K`, possibly empty. Write `w_z` for a member of the coset with `t = [z]`, and `w_{zz'}` for a member of the coset with `t = [z] + [z']`.

**Theorem 1 (exact `d = 3` conditions).** `J` is independent and the factory has `d_Z ≥ 3` iff all of the following hold:

| | condition |
|---|---|
| (0) | `Φ` is injective on `K`. |
| (i) | `Φ(K)` contains no `γ u^T` with `γ ∈ F_2^2 \ 0` and `u = p + p'` for two distinct points `p, p'` of `S \ Z`. |
| (ii) | For every `z ∈ Z` such that `w_z` exists: `0 ∉ Φ(w_z) + Φ(K)`. |
| (iv) | For the same `z`: `γ (z + p)^T ∉ Φ(w_z) + Φ(K)` for every `γ ≠ 0` and every `p ∈ S \ Z`. |
| (iii) | For every pair `z ≠ z'` of `Z` such that `w_{zz'}` exists: `γ (z + z')^T ∉ Φ(w_{zz'}) + Φ(K)` for every `γ ∈ F_2^2`, including `γ = 0`. |

*Proof.* Take `ẽ = (e_0, e_1, e_2, e_3) ∈ (F_2^S)^4`. It lies in `W^⊥` iff three conditions hold:

- `q := e_0 + e_1 + e_2 + e_3 ∈ F^⊥ = Q_S`;
- `g_1 := e_1 + e_3 ⊥ A`;
- `g_2 := e_2 + e_3 ⊥ A`.

Write `g = (g_1, g_2)`. Then `g(p) = Σ_b e_b(p) ε(b)`, and the condition on `g` reads `Σ_p g(p) p^T = 0` and `Σ_p g(p) = 0`.

*Points outside `Z`.* For `p ∉ Z` put `d(p) = e(p) + q(p) δ_{b(p)}`, which has even weight. Then `g(p) = q(p) h(p) + δ(p)` with `δ(p) := ε(d(p))`. The off-`J` weight at `p` is:

- 0 if `d(p) = 0`;
- 3 if `d(p) = 1111`;
- otherwise 1 or 2, with `δ(p) ≠ 0`. Both values occur for each nonzero `δ(p)`: weight 1 exactly when `d(p) ∋ b(p)`.

*Points of `Z`.* For `z ∈ Z` all four copies are kept, so the off-`J` weight at `z` is `wt(e(z))`, and `g(z) = ε(e(z))`.

Since `Σ_{p ∉ Z} q h p^T = Φ(q) + Σ_{z ∈ Z} q(z) h(z) z^T`, the nonzero `ẽ ∈ W^⊥` with off-`J` weight `≤ 2` fall into the following cases:

- *Nothing at `Z`.* Then `q ∈ K`, and `δ` is nonzero on at most two points `p, p'`. Parity forces `δ(p) = δ(p') = γ`, and then `Φ(q) = γ(p + p')^T`. If `δ = 0`, then `Φ(q) = 0` with `q ≠ 0`. This gives (0) and (i).
- *One point `z ∈ Z` of weight 1*, so `e(z) = δ_c`, plus at most one point `p ∉ Z`. Then `q|_Z = [z]`, so `q = w_z + K`. Parity gives `δ(p) = γ := h(z) + ε(c)`, which can be any element of `F_2^2` as `c` varies, and `Φ(q) = γ(z + p)^T`. Without `p`, `γ = 0` and `Φ(q) = 0`. This gives (ii) and (iv).
- *Two points of `Z`, each of weight 1.* Then `q ∈ w_{zz'} + K`, and `Φ(q) = γ(z + z')^T` with `γ` arbitrary. This gives (iii).
- *One point of `Z` of weight 2.* Then `q ∈ K`, and parity forces `ε(e(z)) = 0`, which is impossible for a weight-2 vector `e(z)`.

No other configuration has off-`J` weight `≤ 2`. Apply Lemma 2. ∎

`qc_lab.msd_triorthogonal.one_copy_design_conditions` evaluates (0)–(iv) exactly. The exact one-copy design test checks it against the generic factory oracle on random designs, with and without removed flats, at `L = 4, 5, 6`. An extended run of the same check agreed on 1,000 of 1,000 non-degenerate random instances: 425 with `d ≥ 3`, 445 with `d < 3`, and 124 dependent.

**Corollary 1 (rank-metric bound).** Suppose every nonzero `u ∈ F_2^L` is a difference of two points of `S \ Z`. This holds whenever `|Z| + |V \ S| < 2^{L-1}`, because the pairs `{p, p + u}` partition `V` into `2^{L-1}` pairs. Then (0) and (i) say that `Φ(K)` is a binary rank-metric code of `2 × L` matrices of minimum rank 2, so `dim K ≤ L`: otherwise the first-row projection of `Φ(K)` has a nonzero kernel element `(0; u)`. Let `a` be the dimension of the space of `Q_S^⊥`-codewords supported in `Z`, so that `dim K = D − |Z| + a`. Every one-copy design with `d_Z ≥ 3` therefore has

`|Z| ≥ 1 + C(L,2) + a`, that is, `k ≤ M − 1 − C(L,2) − a`.

### 2.3 The `a = 1` construction

Conditions (ii)/(iv) require, for each single-point coset, the avoidance of about `3·2^L` rank-one matrices. They are the expensive ones. Put the support of one codeword `z ∈ Q_S^⊥ = F` inside `Z`. Every quadratic then sums to zero over `supp z`, so:

- no single-point coset exists for `z ∈ supp z`;
- a pair coset exists only when both points lie in `supp z` or both lie outside it.

Take `Z = supp(z) ∪ X` with `a = 1` and `|Z| = 2 + C(L,2)`, one above the bound. Then `dim K = L`, `r = L + 3`, and:

| case | `\|supp z\|` | `X` |
|---|---|---|
| `C(L,2)` even (`L = 8, 9`) | `2 + C(L,2)` | `∅` |
| `C(L,2)` odd (`L = 6, 7`) | `1 + C(L,2)` | one point |

For `X = {x}`, the `K` of `Z` is the hyperplane `{q : q(x) = 0}` of the `(L+1)`-dimensional `K_0` of `supp z`. A single draw of `(h_1, h_2)` is therefore tested against every candidate `x`. The family values are

`(n, k) = (3M + 2 + C(L,2), M − 2 − C(L,2))`, `M = 2^L − 16t`.

At `(L, t)` = `(6,1)`, `(7,2)`, `(8,1)`, `(8,2)`, `(8,4)` and `(8,5)` these parameters coincide exactly with catalogue rows: `[[161,31,3]]`, `[[311,73,3]]`, `[[750,210,3]]`, `[[702,194,3]]`, `[[606,162,3]]` and `[[558,146,3]]`. The records above are the `(L, t)` values where the catalogue stops one or two outputs short: `(6,0)`, `(7,0)`, `(7,1)`, `(8,0)`, `(8,3)` and `(9,0)`.

`scripts/search_msd_four_block.py` draws `z` (weight `|supp z|`, with no second dual codeword inside it) and `h_1, h_2` uniformly from `F`. It tests (0)–(iv) incrementally and re-checks every hit with Theorem 1 and the factory oracle. On a laptop core, hits take seconds to about a minute:

- the recorded designs came from about 10^3–10^6 draws each;
- a fresh run of the committed script, at `L = 6` and `L = 8` with seed 3, found new `[[209,47,3]]` and `[[798,226,3]]` designs in 64 s and 15 s.

## 3. Exact verification

`scripts/certify_msd_triorthogonal.py design` rebuilds each factory from its design file in `data/msd_triorthogonal/designs/`: parent, punctures `J`, then the puncture reduction. It then proves the claims below, with no floating point except the cross-check. The certificate JSON stores `G_1` and `G_0` as hex rows, the kept coordinates, the catalogue-convention `columns_sha256`, every engine's output and witness, the frontier comparison, and the SHA-256 of every source file used (`provenance.source_sha256`). The test suite re-checks those digests.

1. **Triorthogonality.** All `N + C(N,2) + C(N,3)` moment parities hold: output rows odd, every pair and triple even, every check moment even. For `[[798,226,3]]` that is 2.2 M triples.
2. **Ranks.** The checks are independent (`rank G_0 = r`) and the outputs are independent modulo the checks (`rank G = N`). Columns are distinct and nonzero.
3. **`d_Z = 3` by four engines.**
   - *Syndrome criterion*: syndromes nonzero and pairwise distinct, so `d_Z ≥ 3`. An explicit weight-3 accepted harmful set is re-checked at the definition level, and the exact `A_3` is counted.
   - *C11 enumerator* `scripts/msd_dz_enum.c`: exhaustive counts of accepted, and accepted harmful, fault sets of sizes 1, 2 and 3. Built with Apple Clang `-std=c11 -O2 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all`; checked `strtoll` parsing; no `assert`.
   - *Integer-only Brouwer–Zimmermann* information-set enumeration (`qc_lab.distance_ilp`), on the Z side (`prove_css_side_distance`).
   - *HiGHS MILP* (floating point, cross-check only). It returns objective 3 with gap 0 on every record: 6 s for `[[209,47,3]]`, 305 s for `[[798,226,3]]` and 668 s for `[[1574,474,3]]`.
4. **Design conditions.** (0)–(iv) of Theorem 1 are re-evaluated and hold.

The C11 and syndrome-criterion `A_3` agree on every record. Baseline gate: the same pipeline reproduces four catalogue matrices (`tests/fixtures/msd_baselines.json`, copied verbatim from the catalogue under Apache-2.0) with their catalogued `A_d`:

| factory | `A_d` | `γ` |
|---|---:|---:|
| `[[15,1,3]]` | 35 | |
| `[[49,1,5]]` | 1,819 | |
| `[[63,11,3]]` | 651 | 1.588585, Table 3's `n ≤ 100` record |
| `[[127,23,3]]` | 2,667 | |

The full reproduction is in `data/msd_triorthogonal/baseline_reproduction.json`.

## 4. Frontier sources

`data/msd_triorthogonal/frontier_snapshot.json` is parsed from:

- the TeX source of arXiv:2610.06535v1: Table 1 (220 pure-T rows, including the `≥ d` rows), Table 2 (11 highlighted factories) and Table 3 (per-distance `γ` records at `n ≤ 1000`);
- the catalogue files `master_catalog.json` and `master_catalog_large.json` at commit `7f73816` (1,525 pure-T rows).

The SHA-256 of every input file is recorded in the snapshot. The catalogue rows are filtered to `gate_family = T` with gate `0+1+…+(k−1)`. Every comparison in Section 1 is computed from the snapshot, and the tests assert it.

The catalogue already improves on the paper at many `d = 4, 5` cells, for example `[[119,13,4]]`, `[[208,16,5]]` and `[[127,7,5]]`. It agrees with the paper at the `d = 3` cells above, so each record beats both sources.

## 5. Dead ends and limits

- **`L = 5`, `[[108,20,3]]`: impossible in the one-copy class.** Here `|Z| = 12` forces `a = 1` by Corollary 1 (`dim K = 4 + a ≤ 5`). The unique dual codeword in `Z` is a weight-12 or a weight-8 word of `RM(2,5)`.
  - *(a) Weight 12.* By Dickson's theorem such a word is affinely equivalent to `x_0x_1 + x_2x_3`, so `Z` is invariant under translation by some `ρ ≠ 0`. The six points of `Z/⟨ρ⟩` impose independent conditions on `RM(2,4)`, because `RM(1,4)` has minimum weight 8. Hence all of `K` (dimension 5) is `ρ`-invariant, and `ρ` lies in the radical of every `B_q`, `q ∈ K`. At `L = 5`, row `s` of `Φ(q)` is the Hodge dual of `B_q ∧ H_s ∈ Λ^4 V*`, where `H_s` is the quadratic part of `h_s`. Write `H_s = H_0 + ρ* ∧ D` with `H_0 ∈ Λ²(ρ^⊥)` and `D ∈ ρ^⊥`. The `B ∈ Λ²(ρ^⊥)` with `B ∧ H_s = 0` form a subspace of dimension at least 2. It meets the 5-dimensional `B(K) ⊂ Λ²(ρ^⊥)` (dimension 6) nontrivially. That yields `q ∈ K \ 0` with a zero row in `Φ(q)`, violating (0) or (i): every `u` is a difference of points of `S \ Z`, since `12 < 16`. An exhaustive check over all `2^10` quadratic parts agrees: no `H_s` is injective on `K`.
  - *(b) Weight 8.* `Z` is then a 3-flat plus 4 points. Up to the affine stabiliser of the flat there are 6 orbits of 4-point sets (sizes 42, 168, 336, 2,016, 2,688 and 5,376, total `C(24,4) = 10,626`). In each, all `2^20` pairs of quadratic parts were tested. Only `h_s` modulo `RM(1,5)` matters, since `q x_i ∈ RM(3,5) = RM(1,5)^⊥`, and the conditions are `AGL(5,2)`-equivariant. Results:
    - one orbit has `a = 2`;
    - two orbits admit no injective `H`;
    - two admit no triple `{H_1, H_2, H_1 + H_2}` of injective quadratic parts;
    - in the last, 2,304 such triples fail (ii)–(iv).

  `scripts/exhaust_msd_four_block_l5.py` reproduces both cases (`data/msd_triorthogonal/l5_exhaustive.json`). Its fast path is validated first, in two parts:
  - on 3,000 random `(Z, H_1, H_2)` with `|Z| ∈ [11, 15]`, every violation count and every verdict equals `one_copy_design_conditions`;
  - exhaustively found positive designs at `|Z| = 14, 15` are rebuilt as factories and pass the exact `d_Z ≥ 3` oracle.

  So the class does reach `[[110,18,3]]` and `[[111,17,3]]` at `L = 5`. Both parameter sets are already in the catalogue.
- **`L = 5`, `[[107,21,3]]` (`a = 0`).** In each of 2,000 random 11-point `Z` containing no 3-flat, all `2^20` `(H_1, H_2)` pairs were tested; none works. This is sampled coverage, not a proof. The `a = 0` designs at `L = 6, 7, 8` would give `[[208,48,3]]`, `[[406,106,3]]` and `[[797,227,3]]`. They need (ii) and (iv) at every point of `Z`, which random search cannot reach; they remain open.
- **Outside the one-copy class.** Punctures with two copies of some points and none of others are not covered by Theorem 1 and were not searched. Distances 4 and 5, and CCZ/CS targets, were not searched.

## 6. Reproduction

```bash
PYTHONPATH=src python3 scripts/certify_msd_triorthogonal.py baselines --out data/msd_triorthogonal/baseline_reproduction.json
PYTHONPATH=src python3 scripts/certify_msd_triorthogonal.py design data/msd_triorthogonal/designs/fb8_798_226.json \
    --out data/msd_triorthogonal/qc-msd-798-226-3.json          # likewise for the other designs
PYTHONPATH=src python3 scripts/search_msd_four_block.py --L 8 --extra 0 --seed 3 --out design.json
PYTHONPATH=src python3 scripts/exhaust_msd_four_block_l5.py --out data/msd_triorthogonal/l5_exhaustive.json
./verify.sh
```

`fb8_798_226_alt.json` is a second, independent `[[798,226,3]]` design, found with another seed. It is rebuilt and checked by the tests.

## 7. References

- S. P. Jain, A. Wills, S. Singh, arXiv:2610.06535 (Oct 2026), Tables 1–3, and the catalogue repository `shubhamj810/magic-state-factory-repo` (Apache-2.0), commit `7f738166c013444c401f7afde04294f8627afc4e`.
- A. Wills, S. P. Jain, S. Singh, *Classification of generalised triorthogonal codes through length 54*, arXiv:2609.30860 (Sep 2026).
- A. Baldelli, O. Å. Mostad, H.-Y. Lin, E. Rosnes, M. Battaglioni, *On constructing and decoding quantum triorthogonal codes*, arXiv:2605.24519 (v3, Oct 2026).
- S. Bravyi, J. Haah, *Magic-state distillation with low overhead*, Phys. Rev. A 86, 052329 (2012).
- J. Haah, M. B. Hastings, *Codes and protocols for distilling T, controlled-S, and Toffoli gates*, Quantum 2, 71 (2018).
