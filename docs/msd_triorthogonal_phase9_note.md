INTERNAL WORKING NOTE — DO NOT DISTRIBUTE

> Kept inside the lab's private repository. Submission to the factory catalogue, arXiv or any public forum requires explicit sign-off from the project owner.

# Phase 9: the distance-8 pure-T factory `[[14055,2329,8]]` at `γ < 0.865`, by a two-stage reduction

Phase 9 certifies one pure-`T` magic-state factory, `[[14055,2329,8]]`. It comes from the quadratic `(u | u+v)` parent of Phase 8, `W = {(a, a + b) : a ∈ RM(5, 13), b ∈ RM(2, 13)}`, punctured once on each point of a set `P` of 2,329 points that is a union of orbits of the hyperplane group `C_13 ⋊ C_12`. The Phase 8 bound `d_Z ≥ min(d(B^⊥), d(D))` does not reach distance 8 here: the base code `D` on the 5,863 points outside `P` has words of weight 5. The distance is obtained in two stages (Section 2): every word of `D` of weight at most 7 is listed, and every kept-column vector of weight at most 7 that folds to one of them is tested against the checks of the factory. Every number below is produced by `scripts/render_msd_phase9_note.py` from the JSON files under `data/msd_triorthogonal/phase9/`; `tests/test_msd_phase9.py` re-renders the note and fails on any difference.

## 1. Certified factory

“Certified” means: listed in `data/msd_triorthogonal/phase9/phase9_summary.json` with a certificate file in which two separately written exact C11 engines, both compiled with `-std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all -pthread`, agree on every field that `scripts/msd_phase9_certify.py` compares (parameters, hypotheses, search totals, word and lift counts, verdicts, witnesses, moments).

| certificate | parent | symmetry of `P` | factory | checks `r_chk` | rows `N` | `γ = ln(n/k)/ln d` (9 dp, rounded outward) | `d·k − n` | mode |
|---|---|---|---|---:|---:|---|---:|---|
| `uuv_rm2_l13_r5_hyper12_c156_s0_14055_2329` → `qc-msd-14055-2329-8.json` | `(u | u+v)`, `RM(5, 13)`, `RM(2, 13)` | `C_13 ⋊ C_12` on the low 12 bits, order 156 | `[[14055,2329,8]]` | 143 | 2,472 | [0.864433636, 0.864433637] | 4,577 | `two-stage` |

**`[[14055,2329,8]]` (`L = 13`, `r = 5`, no double punctures).** `γ ∈ [0.864433636, 0.864433637]`; to 80 decimal places, rounded outward, `γ ∈ [0.86443363635227974636584360784485219326377428947562857450595756273972094779337023, 0.86443363635227974636584360784485219326377428947562857450595756273972094779337024]`. The exponent is below a fraction `p/q` exactly when `n^q < d^p · k^q`; these integer inequalities hold for `87/100` (`n^100 < d^87 * k^100`: `True`), `217/250` (`n^250 < d^217 * k^250`: `True`), `173/200` (`n^200 < d^173 * k^200`: `True`). `8 · 2,329 − 14,055 = 4,577 > 0`. Both engines rebuild `G_0` and `G_1` on all 14,055 kept columns and the base code `D` on 5,863 points with 51 checks, verify the hypotheses of the two-stage reduction (rank of `RM(5, 13)` on `P` equal to `|P| = 2,329`; 0 double punctures; `d(RM(2, 13)^⊥) = 8`), list the words of `D` of weight 1 to 7 up to the group (2, 379 and 154,021 canonical words of weight 5, 6 and 7; none of weight 1 to 4), test all 250,256,384 lifts of weight at most 7 of these words against `G_0 e = 0` (0 with zero syndrome), and check a harmful vector of weight 8 on the factory itself. Hence `d_Z = 8`. Its exponent is strictly below that of the lab's Phase 8 factory `[[14094,2290,8]]` (`32,185,950 < 32,824,926`) and of every distance-8 member of Lemma 4.1 of arXiv:2608.24000v1 with `m < 52` (Section 3).

## 2. The two-stage reduction

**Setting.** As in the Phase 8 note: `N = 2^L`, `A, B ⊆ F_2^N` are linear codes and `W = {(a, a + b) : a ∈ A, b ∈ B} ⊆ F_2^{2N}`, with coordinates `(c, x)`, copy `c ∈ {0, 1}`, point `x`. `P` is a set of points, `h(x) ∈ {0, 1}` a copy bit for each `x ∈ P`, `Π = {(h(x), x) : x ∈ P}` the punctured coordinates, `P_c = {x ∈ P : h(x) = c}`, and `K` the set of points outside `P`. A point of `K` has both copies kept; a point `x ∈ P` has one *kept copy*, the copy `1 − h(x)`. `G_0` denotes the words of `W` that vanish on `Π`, restricted to the kept coordinates, and `G_1` denotes `|P|` words of `W` whose restriction to `Π` is the identity, restricted to the kept coordinates. A vector `e` on the kept coordinates is *harmful* when `G_0 e = 0` and `G_1 e ≠ 0`; `d_Z` is the least weight of a harmful vector. `A_0 = {a ∈ A : a = 0 on P}`, and the *base code* is

`D = {y ∈ F_2^K : ⟨a, y⟩ = 0 for every a ∈ A_0}`.

`d(C)` is the least weight of a nonzero word of a code `C`. The hypotheses are those of Phase 8: (H1) `A` restricted to `P` has rank `|P|`; (H2) every point of `P` is punctured on exactly one copy.

**Notation for a vector `e` on the kept coordinates.** Extend `e` by zero to `Π` and write `e = (e_0, e_1)`. Its *fold* is `f = e_0 + e_1`, and `u` denotes the restriction of `f` to `K`. Three sets describe the rest of `e`:

- `C_1 = {x ∈ supp(u) : e_1(x) = 1}`, the points of `u` that `e` takes on copy 1 (it takes the other points of `u` on copy 0);
- `S_P = {x ∈ P : e is 1 on the kept copy of x}`;
- `S_K = {x ∈ K outside supp(u) : e_0(x) = e_1(x) = 1}`, the further base points that `e` takes on both copies.

A point of `K` carries `(e_0, e_1) = (0,0), (1,0), (0,1)` or `(1,1)`, and it lies in `supp(u)` exactly in the two middle cases. Hence `e` and the quadruple `(u, C_1, S_P, S_K)` determine each other, every quadruple with `C_1 ⊆ supp(u)`, `S_P ⊆ P` and `S_K ⊆ K` outside `supp(u)` occurs, and

`wt(e) = wt(u) + |S_P| + 2 |S_K|`.

A vector `e` whose quadruple starts with `u` is called a *lift* of `u`; `|S_P| + 2 |S_K|` is its *slack weight*. A word `u` of weight `w` has `2^w · Σ C(|P|, s_P) · C(|K| − w, s_K)` lifts of weight at most `w + s`, the sum running over `s_P + 2 s_K ≤ s`.

**Two functions on points.** Fix a basis `b_1, …, b_m` of `B` and put `β(x) = (b_1(x), …, b_m(x))` for a point `x` and `β(T) = Σ_{x ∈ T} β(x)` for a set `T` of points. Then `β(T) = 0` exactly when the indicator of `T` lies in `B^⊥`, and `β(T) + β(T′) = β(T Δ T′)`. Under (H1) every `u ∈ D` is the restriction to `K` of exactly one word `ũ` of `A^⊥`. (Existence: the vector that equals `u` on `K` and `0` on `P` is orthogonal to `A_0`, which is the intersection of `A` with the vectors vanishing on `P`; the orthogonal complement of that intersection is `A^⊥ + F_2^P`. Uniqueness: two such words differ by a word of `A^⊥` supported on `P`, which is orthogonal to `A` restricted to `P`, that is to all of `F_2^P`.) Put

`τ(u) = β(supp(ũ) ∩ P_1)`.

**Theorem (two-stage reduction).** Assume (H1) and (H2), and let `e` be a vector on the kept coordinates with quadruple `(u, C_1, S_P, S_K)`. Then

`G_0 e = 0`  if and only if  `u ∈ D` and `τ(u) = β(C_1 ∪ S_P ∪ S_K)`.

**Proof.** The vectors orthogonal to `{w ∈ W : w = 0 on Π}` are `W^⊥ + F_2^Π`, so `G_0 e = 0` exactly when `e + p ∈ W^⊥` for some `p` supported on `Π`. Since `⟨(c_0, c_1), (a, a + b)⟩ = ⟨c_0 + c_1, a⟩ + ⟨c_1, b⟩`, the words of `W^⊥` are the vectors `(z + v, v)` with `z ∈ A^⊥` and `v ∈ B^⊥`.

*Only if.* Let `c = e + p = (z + v, v)`. On the coordinates over `K` the vector `c` equals `e`, so `z = c_0 + c_1 = f = u` on `K`. For `a ∈ A_0` this gives `⟨a, u⟩ = ⟨a, z⟩ = 0`, because `a` vanishes on `P` and `z ∈ A^⊥`: `u ∈ D`, and `z = ũ` by uniqueness. Now read `v = c_1` point by point. For `x ∈ K`: `v(x) = e_1(x)`, which is 1 exactly on `C_1 ∪ S_K`. For `x ∈ P_0` (copy 1 is kept): `v(x) = e_1(x)`, which is 1 exactly on `S_P ∩ P_0`. For `x ∈ P_1` (copy 0 is kept): `c_0(x) = e_0(x)`, so `v(x) = c_0(x) + z(x) = e_0(x) + ũ(x)`, which is 1 exactly when `x` lies in one of `S_P`, `supp(ũ)` and not in the other. Hence

`supp(v) = (C_1 ∪ S_P ∪ S_K) Δ (supp(ũ) ∩ P_1)`,

and `v ∈ B^⊥` says `β(C_1 ∪ S_P ∪ S_K) + τ(u) = 0`.

*If.* Let `u ∈ D` and `τ(u) = β(C_1 ∪ S_P ∪ S_K)`. Define `v` as the indicator of `(C_1 ∪ S_P ∪ S_K) Δ (supp(ũ) ∩ P_1)`; then `β(supp(v)) = 0`, so `v ∈ B^⊥`, and `c = (ũ + v, v) ∈ W^⊥`. On every kept coordinate `c = e`: over `x ∈ K`, `c_1(x) = v(x) = e_1(x)` and `c_0(x) = ũ(x) + v(x) = u(x) + e_1(x) = e_0(x)`; over `x ∈ P_0`, `c_1(x) = v(x) = [x ∈ S_P] = e_1(x)`; over `x ∈ P_1`, `c_0(x) = ũ(x) + v(x) = [x ∈ S_P] = e_0(x)`. So `e` differs from `c` only on `Π`, and `G_0 e = 0`. ∎

**Corollary (what has to be checked).** Assume (H1) and (H2) and let `e ≠ 0` satisfy `G_0 e = 0`.

1. If `u = 0`, then `ũ = 0`, `τ(u) = 0` and `C_1` is empty, so `β(S_P ∪ S_K) = 0` with `S_P ∪ S_K` nonempty: `wt(e) ≥ |S_P| + |S_K| ≥ d(B^⊥)`.
2. If `u ≠ 0`, then `u` is a word of `D` of weight at most `wt(e)` and `e` is one of its lifts.

Hence for any `t < d(B^⊥)`: no nonzero `e` of weight at most `t` satisfies `G_0 e = 0` if and only if no lift of weight at most `t` of a nonzero word of `D` of weight at most `t` satisfies it; in that case `d_Z ≥ t + 1`. Phase 8 is the case in which `D` has no nonzero word of weight at most `t`. When `D` has such words the answer depends on the copy bits, through `τ`.

**Symmetry.** Let `g` be a permutation of the points that preserves `A`, `B`, `P` and the copy bits, acting on the coordinates by `(c, x) ↦ (c, g x)`. It preserves `W` and `Π`, hence the row space of `G_0`; it preserves `A_0` and `K`, hence `D`; and it commutes with folding. So `e` is a lift of `u` with `G_0 e = 0` exactly when `g e` is a lift of `g u` with `G_0 (g e) = 0`, and the two have the same weight: it is enough to examine the lifts of one word in each orbit of words of `D`.

**Upper bound.** As in Phase 8: if `F ⊆ P` is the support of a word of `B^⊥` of weight `d(B^⊥)`, the kept copies of the points of `F` form a harmful vector, so `d_Z ≤ d(B^⊥)`.

**Application to `[[14055,2329,8]]`.** Here `A = RM(5, 13)` (dimension 2,380), `B = RM(2, 13)` (dimension 92), `|P| = 2,329`, `|K| = 5,863`, and `D` has `2,380 − 2,329 = 51` checks. `B^⊥ = RM(10, 13)` has minimum distance `2^3 = 8`; the engines confirm the value 8 by an exhaustive search (Section 4). (H1) and (H2) hold (2,329 = 2,329; 0 double punctures). `P` is a different union of orbits from the Phase 8 puncture set (2,290 points) and does not contain it: the two sets share 1,029 points. The copy bits are constant on the 23 orbits of `P`: orbits of each half in increasing order of least element; odd index on copy 1 (1,235 points punctured on copy 1, 1,094 on copy 0). `D` has no nonzero word of weight below 5, so Phase 8 alone gives `d_Z ≥ 5`. A word of weight 5 has `2^5 · (1 + 2,329 + C(2,329, 2) + 5,858) = 87,012,608` lifts of weight at most 7 (slack weight at most 2), a word of weight 6 has `2^6 · (1 + 2,329) = 149,120` (slack weight at most 1) and a word of weight 7 has `2^7 = 128`. By the corollary with `t = 7` and the symmetry statement, `d_Z ≥ 8` follows from: no lift of weight at most 7 of a canonical word of `D` of weight 5, 6 or 7 has `G_0 e = 0`. Both engines establish this by testing each lift on the syndromes of their reconstructed `G_0`, without using `τ` or `β` (Section 4). `P` contains the affine 3-flat `[0, 1, 22, 23, 3840, 3841, 3862, 3863]`, so `d_Z ≤ 8`.

The engines rely on three facts of this section, each of which they check on the reconstructed matrices instead of taking it from the proof: the fold of a vector with `G_0 e = 0` lies in `D` (the folded base checks `(h | h)` lie in the row space of `G_0`); the declared group preserves the row spaces of `G_0`, of `[G_1; G_0]` and of the base checks; and a vector with zero fold on `K`, which consists of kept copies of points of `P` and of base points taken on both copies, has `G_0 e = 0` only if the indicator of those points lies in `B^⊥` (the syndromes of these slack columns are an injective linear image of the vectors `β(x)`, established by rank computations).

Triorthogonality does not depend on `P` or `h`: every product of at most three words of `W` has even weight because `2r + 2 = 12 < L = 13` (a monomial of degree below `L` has an even number of ones), and puncturing with `G_1 = I`, `G_0 = 0` on `Π` turns this into the kept-column conditions. Both engines also check all kept-column moments directly (Section 4).

## 3. Exact integer comparisons

*Evidence class: confirmed.* Each row compares two factories of distance 8 by integer cross-multiplication: the factory has the strictly lower exponent exactly when `n · k′ < n′ · k`. Published factories are taken from the pinned snapshot `data/msd_triorthogonal/frontier_snapshot.json`: (a) the rows of the catalogue at commit `7f738166` with `gate_family == 'T' and gate == '0+1+...+(k-1)'` (T on each of the `k` outputs and no other gate), 1,522 rows; the filter is applied to the snapshot's 1,525 rows through `data/msd_triorthogonal/uuv_d4_catalogue_gates.json`, and the 3 rows left out are `25.2.2.a`, `76.2.4.a`, `117.2.4.a`; (b) the 220 rows parsed into the snapshot from TABLE V of arXiv:2610.06535v1. “Exact distance” means the snapshot's `d_is_exact` flag for catalogue rows and the absence of the lower-bound flag for table rows. Distances of Lemma 4.1 and Example 3.8 members are the values given by the formulas of arXiv:2608.24000v1 as coded in `qc_lab.msd_uuv` and `scripts/msd_phase8_lemma41.py`, whose comparison functions this phase imports; Example 3.8 is taken in the parametrisation of `scripts/msd_phase7_lemma41.py` (`3r < m`, `1 ≤ w ≤ r`, `d = C(r+1, >w)`, `k = Σ_{i≤w} C(m, i)`, `n = 2^m − k`).

| factory | compared with | population | reference | reference `γ` (9 dp) | `n · k′` vs `n′ · k` | references at or below the factory |
|---|---|---|---|---|---|---:|
| `[[14055,2329,8]]` | catalogue | 19 rows with exact `d = 8`, any length | `[[1893,155,8]]` | [1.203444763, 1.203444764] | 2,178,525 < 4,408,797 | 0 |
| `[[14055,2329,8]]` | TABLE V | 1 row with exact `d = 8` | `[[742,36,8]]` | [1.455116791, 1.455116792] | 505,980 < 1,728,118 | 0 |
| `[[14055,2329,8]]` | lab certificate | Phase 8 | `[[14094,2290,8]]` | [0.873887205, 0.873887206] | 32,185,950 < 32,824,926 | 0 |
| `[[14055,2329,8]]` | lab certificate | Phase 7 | `[[3544,552,8]]` | [0.894212810, 0.894212811] | 7,758,360 < 8,253,976 | 0 |
| `[[14055,2329,8]]` | lab certificate | Phase 6 | `[[3589,507,8]]` | [0.941174756, 0.941174757] | 7,125,885 < 8,358,781 | 0 |
| `[[14055,2329,8]]` | Lemma 4.1, `d = 8` | every member with `m < 52`; lowest exponent at `m = 50` | `[[965973590168268,159926316674356,8]]` | [0.864858795, 0.864858796] | 2,247,764,380,858,073,580 < 2,249,752,491,501,896,172 | 0 |
| `[[14055,2329,8]]` | Example 3.8, `d = 8` | every `m`; lowest exponent at `m = 19` | `[[507624,16664,8]]` | [1.642984539, 1.642984544] | 234,212,520 < 1,182,256,296 | 0 |

- **Lemma 4.1 crossing.** Every admissible `(h, w, r)` of distance 8 was enumerated for `m = 3, …, 52` (first admissible `m = 14`). The factory has the strictly lower exponent than every member with `m < 52`. At `m = 52` the member `(h, w, r) = (22, 23, 24)`, `[[3855250900403824,648348726966672,8]]` (`n = 3,855,250,900,403,824`), `γ ∈ [0.857327615, 0.857327616]`, is at or below it (`8,978,879,347,040,506,096 ≤ 9,112,541,357,516,574,960`); its length is more than 274,297,467,122 times 14,055. Members with larger `m` were not compared. For Phase 8's `[[14094,2290,8]]` the crossing was at `m = 48`.
- **Earlier lab factories.** Phase 8 `[[14094,2290,8]]`, `γ ∈ [0.873887205, 0.873887206]`: `14,055 · 2,290 = 32,185,950 < 14,094 · 2,329 = 32,824,926`. Phase 7 `[[3544,552,8]]`, `γ ∈ [0.894212810, 0.894212811]`: `14,055 · 552 = 7,758,360 < 3,544 · 2,329 = 8,253,976`. Phase 6 `[[3589,507,8]]`, `γ ∈ [0.941174756, 0.941174757]`: `14,055 · 507 = 7,125,885 < 3,589 · 2,329 = 8,358,781`.
- **Thresholds.** `γ < 0.87` (`n^100 < d^87 * k^100`, numbers of 415 and 416 digits): `True`; `γ < 0.868` (`n^250 < d^217 * k^250`): `True`; `γ < 0.865` (`n^200 < d^173 * k^200`): `True`.
- **Larger distance at no larger ratio.** Catalogue rows with `d ≥ 8` (exact or not) and `n/k` at or below `14,055/2,329`: 0.
- **Not compared.** Factories outside the pinned snapshot and the two families above; in particular the comparison says nothing about distance-8 Lemma 4.1 members with `m > 52` beyond the fact that the member at `m = 52` already has the lower exponent.

## 4. What the two engines check

Engine 1 (`scripts/msd_phase9_verify_mitm.c`) builds the parent code from monomial evaluation rows by Gauss–Jordan elimination on the punctured coordinates and joins by sorted arrays and binary search; its second stage keeps three tables sorted by full syndrome (kept copies of `P`, unordered pairs of them, base points taken on both copies) and looks the syndrome of each copy choice up by binary search. Engine 2 (`scripts/msd_phase9_verify_hash.c`) eliminates in the reverse order, builds the base code from the evaluation vectors of the points, takes the columns in the mirrored order, splits passes on different syndrome bits, and joins with Bloom filters and an open-addressing hash table of candidates; its second stage uses no table: it runs through every slack placement in nested loops and compares syndromes one by one. Both read only the design file, and both report the same quantities, defined independently of either implementation.

*Counts.* Stage 1 counts, for weights 1 to 4, every zero-syndrome set of base columns, and from weight 5 on the *canonical* sets: the columns are ordered by orbit (decreasing size, then least column) and a set is canonical when its first column is the first column of its orbit. Every zero-syndrome set has a canonical image under the verified group. Stage 2 lifts the canonical sets of every weight. Each engine compares the number of table sets and of query sets it enumerated with the exact binomial totals, and the number of lifts it examined with the number of lifts that exist (Engine 1 from the sizes of its tables, Engine 2 by counting its comparisons), and stops on any difference. Slack weights up to 3 are implemented; an engine stops with an error if a base word of weight below 4 is found, since its lifts would need more.

### `[[14055,2329,8]]` (design SHA-256 `5f9accdc2f5bfbe0…`)

- **Matrices.** `G_1` (2,329 rows) is the identity and `G_0` (143 rows) is zero on the punctured coordinates, checked entry by entry; 14,055 kept columns.
- **Group.** Multiplication by an element of order 13 and Frobenius on `GF(2^12)` (low 12 bits of a point; bit 12 is fixed) are checked to preserve the row spaces of `G_0` and of `[G_1; G_0]` and of the base checks; the generated permutation group has order 156 on the kept columns (125 orbits, largest 156) and order 156 on the base points (51 orbits, largest 156).
- **Hypotheses.** Rank of `RM(5, 13)` on `P`: 2,329 of 2,329; double punctures: 0; all 51 folded base checks `(h | h)` lie in the row space of `G_0`.
- **Slack columns.** Over the 8,192 points, the vectors `β(x)`, the syndromes of the slack columns (kept copy of `x` for `x ∈ P`, sum of the two copies otherwise) and the two side by side have ranks 92, 92 and 92 (Engine 1) and 92, 92 and 92 (Engine 2): the slack syndromes are an injective linear image of `β`, so a set of slack columns has zero syndrome sum exactly when the indicator of its points lies in `B^⊥`.
- **`d(RM(2, 13)^⊥) = 8`.** 169 affine generators (translations and transvections) are checked to preserve `RM(2, 13)` on its 92 × 8,192 generator matrix. The computed orbit sizes [8192, 8191, 8190, 8188] show that any zero-sum set of at least three columns can be moved to contain `0, e_0, e_1`, and, unless it lies in their plane, `e_2`. The two sets inside the plane and all sets `{0, e_0, e_1, e_2}` plus at most three further columns were then enumerated (33,525,767 lookups): 0 zero-sum sets of weight at most 7. The 3-flat of the design sums to zero (weight 8).
- **Stage 1, base code `D`.** 5,863 columns, 51-bit syndromes, 51 orbit representatives. Weights 1–4 over all columns; weights 5–7 by a meet in the middle on 33,572,693,011 triples (`C(5,863, 3)`) with 119,419, 226,439,199 and 333,029,998,211 query sets for weights 5, 6 and 7. Words found, Engine 1: w1=0, w2=0, w3=0, w4=0, w5=2, w6=379, w7=154,021; Engine 2: w1=0, w2=0, w3=0, w4=0, w5=2, w6=379, w7=154,021.
- **Stage 2, lifts.** 143-bit factory syndromes; 2,329 kept copies of `P` and 5,863 base points. Canonical words lifted: w5=2, w6=379, w7=154,021. Lifts examined by weight of the base word, Engine 1: w5=174,025,216, w6=56,516,480, w7=19,714,688; Engine 2: w5=174,025,216, w6=56,516,480, w7=19,714,688; these are 2 · 87,012,608, 379 · 149,120 and 154,021 · 128, 250,256,384 in total. Lifts with `G_0 e = 0`, by weight of `e`, Engine 1: w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=0; Engine 2: w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=0. The lightest canonical word of `D` is the set of points `[63, 298, 712, 2298, 3238]` (identical in both engines: `True`).
- **Moments.** All 2,472 singles, 3,054,156 pairs and 2,514,588,440 triples (`C(2,472, 3)`) of rows of `[G_1; G_0]` on the kept columns: 0 violations (Engine 1, 45.4 s) and 0 violations (Engine 2, 31.8 s).
- **Witness.** Columns `[7098, 0, 7117, 18, 3431, 3432, 3452, 10505]`: weight 8, `G_0 e = 0`, `G_1 e` of weight 8; identical in both engines: `True`.
- **Recorded run (3 threads, `nice -n 15`).** Engine 1: 1219.5 s; Engine 2: 1093.6 s.

## 5. Regression on Phase 8 and controls

- **Phase 8 `[[14094,2290,8]]` replayed by the Phase 9 engines.** The design file is a byte copy of the Phase 8 design (SHA-256 `458bc769834665a0…`, equal to the Phase 8 certificate's: `True`). Both engines ran the full two-stage search to weight 7 (52 orbit representatives, group order 156) and reproduce the Phase 8 certificate on 77 fields per engine (parameters, group order and orbits, the 22 fields of the reduction's hypotheses, the 15 search fields, the word counts for weights 1 to 7, `d ≥ 5` to `d ≥ 9`, the witness columns and the 9 moment fields): `True`. Stage 1 finds no base word (Engine 1: w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=0; Engine 2: w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=0), so stage 2 has nothing to lift, as in Phase 8. Recorded run: Engine 1 1547.7 s, Engine 2 1840.2 s.
- **Injected faults of weight 4, one for each kind of slack (`--tamper-w4 --tamper-slack`).** The syndromes of one base point (stage 1) and of both factory columns over it (stage 2) are replaced so that a base word on the first columns of the search order, together with the chosen slack columns, has zero syndrome with every point on copy 0 and with every point on copy 1. Both engines must list the base word and report its two lifts, and they agree on every compared field in each run:
  - slack: no slack column — base word of weight 4; words by weight w1=0, w2=0, w3=0, w4=1; lifts with zero syndrome by weight w1=0, w2=0, w3=0, w4=2, all 2 of this kind; nothing but the injected fault: `True`; `d ≥ 5` rejected by both: `True`.
  - slack: the kept copy of one point of `P` — base word of weight 3; words by weight w1=0, w2=0, w3=1, w4=0; lifts with zero syndrome by weight w1=0, w2=0, w3=0, w4=2, all 2 of this kind; nothing but the injected fault: `True`; `d ≥ 5` rejected by both: `True`.
  - slack: the kept copies of two points of `P` — base word of weight 2; words by weight w1=0, w2=1, w3=0, w4=0; lifts with zero syndrome by weight w1=0, w2=0, w3=0, w4=2, all 2 of this kind; nothing but the injected fault: `True`; `d ≥ 5` rejected by both: `True`.
  - slack: both copies of one further base point — base word of weight 2; words by weight w1=0, w2=1, w3=0, w4=0; lifts with zero syndrome by weight w1=0, w2=0, w3=0, w4=2, all 2 of this kind; nothing but the injected fault: `True`; `d ≥ 5` rejected by both: `True`.
  - slack: the kept copies of three points of `P` — base word of weight 1; words by weight w1=1, w2=0, w3=0, w4=0; lifts with zero syndrome by weight w1=0, w2=0, w3=0, w4=2, all 2 of this kind; nothing but the injected fault: `True`; `d ≥ 5` rejected by both: `True`.
  - slack: the kept copy of one point of `P` and both copies of one further base point — base word of weight 1; words by weight w1=1, w2=0, w3=0, w4=0; lifts with zero syndrome by weight w1=0, w2=0, w3=0, w4=2, all 2 of this kind; nothing but the injected fault: `True`; `d ≥ 5` rejected by both: `True`.
- **Injected fault of weight 7 (`--tamper-w7`).** The same replacement on the first seven columns of the search order, without slack. Stage 1 lists the injected word among 154,026 canonical words of weight 7 (154,021 without the injection) and stage 2 reports lifts with zero syndrome by weight w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=2; both engines report `d ≥ 8` false and agree on every compared field: `True`.
- A replaced syndrome also changes the lifts of every other word through that base point, and makes new words out of the words of the untampered code that contain the other injected columns; whatever appears is counted like anything else and the engines must agree on every count. In a tamper run the raw matrices no longer describe the searched columns, so a lift with zero syndrome is not rechecked on them and is counted as harmful.
- **Control design: every puncture on copy 0 (`control_copy0_14055_2329.json`, weights up to 5).** The same `P`, hence the same base code, and no tampering: a different factory. Here `P_1` is empty and `τ = 0`, so by the theorem the lifts with `G_0 e = 0` of weight below 8 are exactly the base words taken on copy 0 without slack (`β(C_1 ∪ S_P ∪ S_K) = 0` with fewer than 8 points forces all three sets to be empty). Both engines find 2 such lifts of weight 5 for the 2 canonical words of weight 5, confirm them on the raw rows of `G_0`, and find `G_1 e ≠ 0` for all of them (harmful by weight w1=0, w2=0, w3=0, w4=0, w5=2); the least one is on columns `[43, 216, 523, 1755, 2511]`. That factory has `d_Z = 5` (nothing with `G_0 e = 0` below weight 5, and a harmful vector of weight 5): the distance depends on the copy bits.
- **Control design: only the two fixed points on copy 1 (`control_fixed_points_14055_2329.json`, weights up to 7).** Again the same `P` and no tampering. `P_1` consists of the zero vector of each half, so by the theorem every base word `u` has the lift with zero syndrome that takes every point of `u` on copy 0 and, as slack, the kept copies of those of the two fixed points that lie in `ũ` (none, one or both); its weight is `wt(u)` plus that number, and it is examined when this is at most 7. Both engines lift w5=2, w6=379, w7=154,021 canonical words and find lifts with `G_0 e = 0` by weight w5=2, w6=119, w7=39,249: 39,182 without slack, 188 with one kept copy of `P`, 0 with two, and 0 of the other kinds; every one is confirmed on the raw rows and harmful (`True`). That factory has `d_Z = 5` (nothing with `G_0 e = 0` below weight 5, and a harmful vector of weight 5). The engines agree on every compared field. Recorded run: Engine 1 1572.2 s, Engine 2 920.1 s.
- **Independent checks in the test file.** `tests/test_msd_phase9.py` rebuilds `G_0` of the factory and of both control designs by a plain elimination in Python, enumerates every lift of weight at most 7 of the lightest base word with numpy, and compares the formula `τ(u) = β(C_1 ∪ S_P ∪ S_K)` with the syndromes; on toy factories without a declared group it compares the lifts with zero syndrome, weight by weight, with a direct exhaustive search of the same factory, and on a toy with a group it checks stage 1 against an independent dynamic-programming count and the reduction to canonical words against the run without the group.
- **Thread start failure.** `tests/test_msd_phase9.py` preloads a shim that makes `pthread_create` return `EAGAIN` for a worker; both engines must exit with an error and write no result file.

## 6. Scope, limits and trust base

- The distance of `[[14055,2329,8]]` rests on the statements of Section 2 together with the engines' checks. The factory itself was not searched as a code of length 14,055 (its 143 checks exceed the 128-bit syndromes of the engines' direct mode); what was examined on the factory are the matrices, the group, the moments, the folded checks, the slack columns, every lift of every canonical base word of weight at most 7, and the weight-8 witness.
- The reduction to canonical words uses only automorphisms that the engines verified on the reconstructed matrices; the affine reduction for `RM(2, 13)^⊥` uses only generators and orbit sizes that the engines computed.
- Bloom filters and hash keys only select candidates; every reported word of `D` is confirmed on the full syndromes and on the raw check rows, and every lift is tested on full syndromes.
- The result holds for the copy bits of the design file. Section 5 shows other choices on the same `P` (the control designs) with a harmful vector of weight 5 or less; no further choice was examined in this phase.
- No claim is made that 2,329 is the largest number of punctures for which this parent has distance 8, with or without the group.
- The design generator and the search that found the design are not part of the trust base: both engines rebuild everything from the design file.

## 7. Sources and prior-art pin

- Snapshot `data/msd_triorthogonal/frontier_snapshot.json`: catalogue commit `7f738166c013444c401f7afde04294f8627afc4e`; arXiv:2610.06535v1 TABLE V; A. Wills, arXiv:2608.24000v1, Lemma 4.1 and Example 3.8.
- Pin `data/msd_triorthogonal/phase9/prior_art_pin.json`, observed `2026-12-04T11:36:49Z`:
  - catalogue `refs/heads/main` = `7f738166c013444c401f7afde04294f8627afc4e`; equal to the snapshot's commit: `True`; refs listed: 7.
  - open pull requests of the catalogue repository: 2 listed: #2 `Factory submission from @Strilanc (#1)` (created `2026-11-05T08:18:57Z`); #3 `Add punctured RM(3,10) factories [[979,45,9]] and [[1008,16,11]]` (created `2026-12-04T09:43:14Z`). Factory parameters named in the titles: `[[979,45,9]]`, `[[1008,16,11]]`; of these, with `d ≥ 8` and `n/k` at or below `14,055/2,329`: 0. The pin records titles only; the files of the pull requests were not read.
  - arXiv version tags listed: `2608.24000`: [v1]; `2610.06535`: [v1].
  - the most recent arXiv identifiers (at most ten) for each search query, compared with the lists of the Phase 8 pin (observed `2026-12-03T22:52:21Z`): `all:triorthogonal`: 10 listed, 0 absent from the Phase 8 pin; `abs:"magic state distillation"`: 10 listed, 0 absent from the Phase 8 pin; `abs:"weighted Reed-Muller"`: 6 listed, 0 absent from the Phase 8 pin. The pin records identifiers only; it does not assess the papers.

## 8. Reproduction

The replay writes into `dist/msd_phase9_replay/` and compares every deterministic field with the stored files; it does not modify `data/`. The recorded runs of all 11 steps took 184 minutes in total on 3 threads.

```bash
uv run python scripts/msd_phase9_designs.py --check
uv run python scripts/msd_phase9_certify.py --replay dist/msd_phase9_replay --only main_inject_K --only main_inject_PK --only ctrl_copy0_w5
uv run python scripts/msd_phase9_certify.py --replay dist/msd_phase9_replay
uv run python scripts/render_msd_phase9_note.py --check
uv run pytest -q tests/test_msd_phase9.py
```
