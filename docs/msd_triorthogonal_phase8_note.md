# Phase 8: a distance-8 pure-T factory below `γ = 0.88` by Base-Code Reduction, and a distance-9 factory on 976 qubits

Phase 8 certifies two pure-`T` magic-state factories. The first, `[[14094,2290,8]]`, comes from the quadratic `(u | u+v)` parent `W = {(a, a + b) : a ∈ RM(5, 13), b ∈ RM(2, 13)}` punctured once on each point of a set `P` of 2,290 points that is a union of orbits of the hyperplane group `C_13 ⋊ C_12`. Its distance is not found by searching the 14,094-column factory but through a reduction to a base code `D` on the 5,902 points outside `P` (Section 2). The second, `[[976,48,9]]`, is `RM(3, 10)` punctured on 48 points and is certified by a direct exhaustive search. Every number below is produced by `scripts/render_msd_phase8_note.py` from the JSON files under `data/msd_triorthogonal/phase8/`; `./verify.sh` re-renders the note via `--check` and fails on any difference.

## 1. Certified factories

“Certified” means: listed in `data/msd_triorthogonal/phase8/phase8_summary.json` with a certificate file in which two separately written exact C11 engines, both compiled with `-std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all -pthread`, agree on every reported field.

| certificate | parent | symmetry of `P` | factory | checks `r_chk` | rows `N` | `γ = ln(n/k)/ln d` (9 dp, rounded outward) | `d·k − n` | mode |
|---|---|---|---|---:|---:|---|---:|---|
| `uuv_rm2_l13_r5_hyper12_c156_s0_14094_2290` → `qc-msd-14094-2290-8.json` | `(u | u+v)`, `RM(5, 13)`, `RM(2, 13)` | `C_13 ⋊ C_12` on the low 12 bits, order 156 | `[[14094,2290,8]]` | 182 | 2,472 | [0.873887205, 0.873887206] | 4,226 | `base` |
| `punctured_rm3_l10_cap7_976_48` → `qc-msd-976-48-9.json` | `RM(3, 10)` | none declared | `[[976,48,9]]` | 128 | 176 | [1.370939323, 1.370939324] | -544 | `direct` |

**`[[14094,2290,8]]` (`L = 13`, `r = 5`, no double punctures).** `γ ∈ [0.873887205, 0.873887206]`, below `0.88` (exact rational upper bound below `22/25`: `True`); `8 · 2,290 − 14,094 = 4,226 > 0`. Both engines rebuild `G_0` and `G_1` on all 14,094 kept columns and the base code `D` on 5,902 points with 90 checks, verify the hypotheses of the Base-Code Reduction Lemma (rank of `RM(5, 13)` on `P` equal to `|P| = 2,290`; 0 double punctures; `d(RM(2, 13)^⊥) = 8`), prove that `D` has no nonzero word of weight 1 to 7, and check a harmful vector of weight 8 on the factory itself. Hence `d_Z = 8`. Its exponent is strictly below that of the lab's Phase 7 factory `[[3544,552,8]]` (`7,779,888 < 8,115,760`) and of every distance-8 member of Lemma 4.1 of arXiv:2608.24000v1 with `m < 48` (Section 3).

**`[[976,48,9]]` (`RM(3, 10)` punctured on 48 points).** `γ ∈ [1.370939323, 1.370939324]`. Both engines search the factory itself (976 columns, 128-bit syndromes, no symmetry used) and find no zero-syndrome set of weight 1 to 8; a harmful vector of weight 9 is checked on the raw matrices. Hence `d_Z = 9`. Among the pinned catalogue's rows with `n ≤ 1000` and exact distance 9 (13 rows) the lowest exponent is that of `[[756,32,9]]`, `γ ∈ [1.439227244, 1.439227245]`, and `976 · 32 = 31,232 < 756 · 48 = 36,288`. The claim is limited to `n ≤ 1000`: over all lengths the catalogue has 2 exact distance-9 rows with an exponent at or below this one (`[[1836,96,9]]`, `[[4158,280,9]]`).

## 2. The Base-Code Reduction Lemma

**Setting.** Let `N = 2^L`, let `A, B ⊆ F_2^N` be linear codes, and let `W = {(a, a + b) : a ∈ A, b ∈ B} ⊆ F_2^{2N}`, with coordinates `(c, x)`, copy `c ∈ {0, 1}`, point `x`. Fix a set of points `P`, a copy bit `h(x) ∈ {0, 1}` for each `x ∈ P`, the punctured coordinates `Π = {(h(x), x) : x ∈ P}`, and `K` = the points outside `P`. `G_0` denotes the words of `W` that vanish on `Π`, restricted to the kept coordinates, and `G_1` denotes `|P|` words of `W` whose restriction to `Π` is the identity, restricted to the kept coordinates (they exist when `W` restricted to `Π` has rank `|P|`). A vector `e` on the kept coordinates is *harmful* when `G_0 e = 0` and `G_1 e ≠ 0`; `d_Z` is the least weight of a harmful vector. Let `A_0 = {a ∈ A : a = 0 on P}` and let the *base code* be

`D = {y ∈ F_2^K : ⟨a, y⟩ = 0 for every a ∈ A_0}`,

the code on the points of `K` whose checks are the functions of `A` that vanish on `P`. Write `d(C)` for the least weight of a nonzero word of a code `C` (infinite if there is none).

**Lemma (Base-Code Reduction).** Assume (H1) `A` restricted to `P` has rank `|P|`, and (H2) every point of `P` is punctured on exactly one copy (no point has both copies punctured). Then every nonzero vector `e` on the kept coordinates with `G_0 e = 0` has weight at least `min(d(B^⊥), d(D))`. In particular `d_Z ≥ min(d(B^⊥), d(D))`, whatever the copy bits `h` are.

**Proof.** By (H1) the words `(a, a)`, `a ∈ A`, already restrict onto all of `F_2^Π`, so `G_1` exists. Let `e ≠ 0` satisfy `G_0 e = 0`, extend it by zero to `Π`, and write `e = (e_0, e_1)` with `e_c` the part on copy `c`. Let `f = e_0 + e_1` (the *fold* of `e`).

*Step 1: the fold satisfies the base checks.* For `a ∈ A_0` the word `(a, a) ∈ W` vanishes on `Π`, so its kept part lies in `G_0`, and `0 = ⟨(a, a), e⟩ = ⟨a, e_0 + e_1⟩ = ⟨a, f⟩`. Since `a` vanishes on `P`, this is `⟨a, f restricted to K⟩ = 0`: the restriction of `f` to `K` belongs to `D`.

*Step 2: `wt(e) ≥ wt(f restricted to K)`.* Both copies of a point `x ∈ K` are kept, and `f(x) = 1` forces `e` to be 1 on one of them.

*Case (i): `f` is nonzero on `K`.* Then `wt(e) ≥ wt(f restricted to K) ≥ d(D)`.

*Case (ii): `f` vanishes on `K`.* The vectors orthogonal to `{w ∈ W : w = 0 on Π}` are `W^⊥ + F_2^Π` (the dual of an intersection of subspaces is the sum of the duals), so there is `p` supported on `Π` with `c = e + p ∈ W^⊥`. Write `c = (u, v)`. Since `⟨(u, v), (a, a + b)⟩ = ⟨u + v, a⟩ + ⟨v, b⟩`, membership in `W^⊥` means `u + v ∈ A^⊥` and `v ∈ B^⊥`. Put `z = u + v`. On `K` the vector `c` equals `e`, so `z = f = 0` there: `z` is supported on `P`. A vector supported on `P` and orthogonal to `A` is orthogonal to all of `F_2^P` by (H1), hence `z = 0` and `u = v ∈ B^⊥`. If `v = 0` then `c = 0`, and `e = 0` because `e` and `p` have disjoint supports; so `v ≠ 0` and `wt(v) ≥ d(B^⊥)`. For `x` in the support of `v`: if `x ∈ K`, both copies of `x` are kept and `e = c = 1` on both; if `x ∈ P`, exactly one copy of `x` is kept by (H2), and `e = c = 1` there. Hence `wt(e) ≥ wt(v) ≥ d(B^⊥)`. ∎

**Upper bound.** Under (H1) and (H2), let `F ⊆ P` be the support of a word of `B^⊥` of weight `d(B^⊥)`. Then `c = (1_F, 1_F) ∈ W^⊥` (here `u + v = 0` and `v = 1_F ∈ B^⊥`), and its kept part `e` has one coordinate per point of `F`, so `wt(e) = |F|`. A word `w ∈ W` satisfies `0 = ⟨w, c⟩ = ⟨w restricted to the kept coordinates, e⟩ + ⟨w restricted to Π, c restricted to Π⟩`. For `w` vanishing on `Π` this gives `G_0 e = 0`; for the word `g_i` of `G_1` that is 1 exactly on the `i`-th punctured coordinate `π_i` it gives `⟨g_i, e⟩ = c(π_i)`, which is 1 when `π_i` lies over `F`. So `e` is harmful and `d_Z ≤ d(B^⊥)`.

**Application to `[[14094,2290,8]]`.** Here `A = RM(5, 13)` (dimension 2,380), `B = RM(2, 13)` (dimension 92), `|P| = 2,290`, `|K| = 5,902`, and `D` has `2,380 − 2,290 = 90` checks. `B^⊥ = RM(10, 13)` has minimum distance `2^3 = 8`, its minimum-weight words being the affine 3-flats; the engines confirm the value 8 by an exhaustive search (Section 4). (H1) and (H2) hold (2,290 = 2,290; 0 double punctures) and `D` has no nonzero word of weight below 8, so `d_Z ≥ 8` for every choice of copy bits. `P` contains the affine 3-flat `[119, 678, 2098, 2787, 4487, 4950, 6594, 6931]`, so `d_Z ≤ 8`. The design file fixes one choice of copy bits, constant on the orbits of `P` (1,261 points punctured on copy 1, 1,029 on copy 0); the lemma gives `d_Z = 8` for any other choice as well.

Triorthogonality does not depend on `P` or `h`: every product of at most three words of `W` has even weight because `2r + 2 = 12 < L = 13` (a monomial of degree below `L` has an even number of ones), and puncturing with `G_1 = I`, `G_0 = 0` on `Π` turns this into the kept-column conditions. Both engines also check all kept-column moments directly (Section 4).

## 3. Exact integer comparisons

*Evidence class: confirmed.* Each row compares two factories of the same stated distance by integer cross-multiplication: the factory has the strictly lower exponent exactly when `n · k′ < n′ · k`. Published factories are taken from the pinned snapshot `data/msd_triorthogonal/frontier_snapshot.json`: (a) the rows of the catalogue at commit `7f738166` with `gate_family == 'T' and gate == '0+1+...+(k-1)'` (T on each of the `k` outputs and no other gate), 1,522 rows; the filter is applied to the snapshot's 1,525 rows through `data/msd_triorthogonal/uuv_d4_catalogue_gates.json`, and the 3 rows left out are `25.2.2.a`, `76.2.4.a`, `117.2.4.a`; (b) the 220 rows parsed into the snapshot from TABLE V of arXiv:2610.06535v1. “Exact distance” means the snapshot's `d_is_exact` flag for catalogue rows and the absence of the lower-bound flag for table rows. Distances of Lemma 4.1 and Example 3.8 members are the values given by the formulas of arXiv:2608.24000v1 as coded in `qc_lab.msd_uuv` and `scripts/msd_phase8_lemma41.py`; Example 3.8 is taken in the parametrisation of `scripts/msd_phase7_lemma41.py` (`3r < m`, `1 ≤ w ≤ r`, `d = C(r+1, >w)`, `k = Σ_{i≤w} C(m, i)`, `n = 2^m − k`), which the Phase 7 note calls the Hastings–Haah family.

| factory | compared with | population | reference | reference `γ` (9 dp) | `n · k′` vs `n′ · k` | references at or below the factory |
|---|---|---|---|---|---|---:|
| `[[14094,2290,8]]` | catalogue | 19 rows with exact `d = 8`, any length | `[[1893,155,8]]` | [1.203444763, 1.203444764] | 2,184,570 < 4,334,970 | 0 |
| `[[14094,2290,8]]` | TABLE V | 1 row with exact `d = 8` | `[[742,36,8]]` | [1.455116791, 1.455116792] | 507,384 < 1,699,180 | 0 |
| `[[14094,2290,8]]` | lab certificate | Phase 7 | `[[3544,552,8]]` | [0.894212810, 0.894212811] | 7,779,888 < 8,115,760 | 0 |
| `[[14094,2290,8]]` | lab certificate | Phase 6 | `[[3589,507,8]]` | [0.941174756, 0.941174757] | 7,145,658 < 8,218,810 | 0 |
| `[[14094,2290,8]]` | Lemma 4.1, `d = 8` | every member with `m < 48`; lowest exponent at `m = 46` | `[[60666929247198,9701814930466,8]]` | [0.881527908, 0.881527909] | 136,737,379,629,987,804 < 138,927,267,976,083,420 | 0 |
| `[[14094,2290,8]]` | Example 3.8, `d = 8` | every `m`; lowest exponent at `m = 19` | `[[507624,16664,8]]` | [1.642984539, 1.642984544] | 234,862,416 < 1,162,458,960 | 0 |
| `[[976,48,9]]` | catalogue | 13 rows with exact `d = 9` and `n ≤ 1000` | `[[756,32,9]]` | [1.439227244, 1.439227245] | 31,232 < 36,288 | 0 |
| `[[976,48,9]]` | catalogue | 16 rows with exact `d = 9`, any length | `[[4158,280,9]]` | [1.227912655, 1.227912656] | 273,280 ≥ 199,584 | 2 |
| `[[976,48,9]]` | TABLE V | 1 row with exact `d = 9` and `n ≤ 1000` | `[[756,32,9]]` | [1.439227244, 1.439227245] | 31,232 < 36,288 | 0 |

- **Lemma 4.1 crossing for `[[14094,2290,8]]`.** Every admissible `(h, w, r)` of distance 8 was enumerated for `m = 3, …, 48` (first admissible `m = 14`). The factory has the strictly lower exponent than every member with `m < 48`. At `m = 48` the member `(h, w, r) = (20, 21, 22)`, `[[242063932068768,39411044641888,8]]` (`n = 242,063,932,068,768`), `γ ∈ [0.872905411, 0.872905412]`, is at or below it (`554,326,404,437,478,720 ≤ 555,459,263,182,769,472`); its length is more than 17,174,963,251 times 14,094. Members with larger `m` were not compared.
- **Larger distance at no larger ratio.** Catalogue rows with `d ≥ 8` (exact or not) and `n/k` at or below `14,094/2,290`: 0. Catalogue rows with `d ≥ 9` (exact or not), `n ≤ 1000` and `n/k` at or below `976/48`: 0.
- **Parametrised families at `n ≤ 1000`.** In both families `k ≤ 2^(m−1)`, so `n ≤ 1000` forces `m ≤ 10`; all members for `m = 3, …, 10` were enumerated. Lemma 4.1: 40 members with `n ≤ 1000`, 0 of distance 9 or more. Example 3.8: 15 members with `n ≤ 1000`, 0 of distance 9 or more. The Example 3.8 members of distance 9 start at `m = 22` (`[[4084248,110056,9]]`).
- **Not compared.** Factories outside the pinned snapshot and the two families above; in particular the comparison says nothing about distance-8 Lemma 4.1 members with `m > 48` beyond the fact that the member at `m = 48` already has the lower exponent.

## 4. What the two engines check

Engine 1 (`scripts/msd_phase8_verify_mitm.c`) builds the parent code from monomial evaluation rows by Gauss–Jordan elimination on the punctured coordinates and joins by sorted arrays and binary search. Engine 2 (`scripts/msd_phase8_verify_hash.c`) eliminates in the reverse order, builds the base code from the evaluation vectors of the points, takes the columns in the mirrored order, splits passes on different syndrome bits, and joins with Bloom filters and an open-addressing hash table of candidates. Both read only the design file.

*Counts.* For weights 1 to 4 an engine counts every zero-syndrome set of columns. From weight 5 on it counts *canonical* sets: the columns are ordered by orbit (decreasing size, then least column) and a set is canonical when its first column is the first column of its orbit. Every zero-syndrome set has a canonical image under the verified group, so a zero count excludes that weight; without a declared group every column is its own orbit and every set is canonical. A set counts as harmful when its `G_1` label is nonzero; on the base code every nonzero word counts. Each engine compares the number of table sets and of query sets it enumerated with the exact binomial totals and stops on any difference.

### `[[14094,2290,8]]` (design SHA-256 `458bc769834665a0…`)

- **Matrices.** `G_1` (2,290 rows) is the identity and `G_0` (182 rows) is zero on the punctured coordinates, checked entry by entry; 14,094 kept columns.
- **Group.** Multiplication by an element of order 13 and Frobenius on `GF(2^12)` (low 12 bits of a point; bit 12 is fixed) are checked to preserve the row spaces of `G_0` and of `[G_1; G_0]` and of the base checks; the generated permutation group has order 156 on the kept columns (126 orbits, largest 156) and order 156 on the base points (52 orbits, largest 156).
- **Hypotheses.** Rank of `RM(5, 13)` on `P`: 2,290 of 2,290; double punctures: 0; all 90 folded base checks `(h | h)` lie in the row space of `G_0`.
- **`d(RM(2, 13)^⊥) = 8`.** 169 affine generators (translations and transvections) are checked to preserve `RM(2, 13)` on its 92 × 8,192 generator matrix. The computed orbit sizes [8192, 8191, 8190, 8188] show that any zero-sum set of at least three columns can be moved to contain `0, e_0, e_1`, and, unless it lies in their plane, `e_2`. The two sets inside the plane and all sets `{0, e_0, e_1, e_2}` plus at most three further columns were then enumerated (33,525,767 lookups): 0 zero-sum sets of weight at most 7. The 3-flat of the design sums to zero (weight 8).
- **Base code `D`.** 5,902 columns, 90-bit syndromes, 52 orbit representatives. Weights 1–4 over all columns; weights 5–7 by a meet in the middle on 34,247,240,300 triples (`C(5,902, 3)`) with 121,186, 231,090,808 and 341,944,565,664 query sets for weights 5, 6 and 7. Harmful counts, Engine 1: w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=0; Engine 2: w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=0.
- **Moments.** All 2,472 singles, 3,054,156 pairs and 2,514,588,440 triples (`C(2,472, 3)`) of rows of `[G_1; G_0]` on the kept columns: 0 violations (Engine 1, 36.1 s) and 0 violations (Engine 2, 27.1 s).
- **Witness.** Columns `[107, 600, 9014, 2451, 11061, 11448, 12779, 13055]`: weight 8, `G_0 e = 0`, `G_1 e` of weight 8; identical in both engines: `True`.
- **Recorded run (3 threads, `nice -n 15`).** Engine 1: 958.5 s; Engine 2: 651.9 s.

### `[[976,48,9]]` (design SHA-256 `571a39b5b34a6ae2…`)

- **Matrices.** `G_1` (48 rows) is the identity and `G_0` (128 rows) is zero on the 48 punctured points, checked entry by entry; 976 kept columns. No group is declared.
- **Search.** 976 columns, 128-bit syndromes, every column an anchor. Weights 1–4 over all columns; weights 5–8 by a meet in the middle on 37,576,384,300 4-sets (`C(976, 4)`), with 976, 475,800 and 154,476,400 query sets for weights 5, 6 and 7 and 37,576,384,300 table sets as the lower half for weight 8. Harmful counts, Engine 1: w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=0, w8=0; Engine 2: w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=0, w8=0.
- **Moments.** All 176 singles, 15,400 pairs and 893,200 triples (`C(176, 3)`) of rows of `[G_1; G_0]` on the kept columns: 0 violations (Engine 1, 0.0 s) and 0 violations (Engine 2, 0.0 s).
- **Witness.** Columns `[90, 119, 428, 432, 498, 530, 605, 909, 919]`: weight 9, `G_0 e = 0`, `G_1 e` of weight 7; identical in both engines: `True`.
- **Recorded run (3 threads, `nice -n 15`).** Engine 1: 314.0 s; Engine 2: 514.6 s.

## 5. Regression on Phase 7 and negative controls

- **Phase 7 `[[3544,552,8]]` replayed by the Phase 8 engines.** The design file is a byte copy of the Phase 7 design (SHA-256 `64ce2149e55829fe…`, equal to the Phase 7 certificate's: `True`). Both engines ran the full direct search to weight 7 (51 orbit representatives, group order 110) and reproduce the Phase 7 certificate on 33 fields per engine (parameters, group order and orbits, the 14 counts for weights 1–7, `d ≥ 5` to `d ≥ 8`, the witness columns) and on the 8 moment fields: `True`. Recorded run: Engine 1 137.8 s, Engine 2 98.4 s.
- **Injected weight-4 set on `[[14094,2290,8]]` (`--tamper-w4`).** The syndrome of the base code column at position 3 of the search order is replaced by the sum of the syndromes at positions 0 to 2. Both engines report `d ≥ 5` false and the same counts (weight 4: 1 set, 1 harmful); they agree on every compared field: `True`.
- **Injected weight-7 set on `[[14094,2290,8]]` (`--tamper-w7`).** The syndrome of the base code column at position 6 of the search order is replaced by the sum of the syndromes at positions 0 to 5. Both engines report `d ≥ 8` false and the same counts (weight 7: 1 set, 1 harmful); they agree on every compared field: `True`.
- **Injected weight-4 set on `[[976,48,9]]` (`--tamper-w4`).** The syndrome of the factory column at position 3 of the search order is replaced by the sum of the syndromes at positions 0 to 2. Both engines report `d ≥ 5` false and the same counts (weight 4: 1 set, 1 harmful); they agree on every compared field: `True`.
- **Injected weight-8 set on `[[976,48,9]]` (`--tamper-w8`).** The syndrome of the factory column at position 7 of the search order is replaced by the sum of the syndromes at positions 0 to 6. Both engines report `d ≥ 9` false and the same counts (weight 7: 5 sets, 5 harmful; weight 8: 38 sets, 38 harmful); they agree on every compared field: `True`.
- A replaced syndrome also turns every codeword of the untampered code that contains the other injected columns into a zero-syndrome set, so sets other than the injected one, including lighter ones, can appear; they are counted like any other and the engines must agree on every count. The runs of the weight-7 and weight-8 injections use `--count-all`, so the search at the injected weight is carried out whatever is found below it.
- **Thread start failure.** `./verify.sh` (`verify.py`) preloads a shim that makes `pthread_create` return `EAGAIN` for a worker; both engines must exit with an error and write no result file.

## 6. Scope, limits and trust base

- The distance of `[[14094,2290,8]]` rests on the lemma of Section 2 together with the engines' checks of its hypotheses and of the base code. The factory itself was not searched (its 182 checks exceed the engines' 128-bit syndromes); what was checked on the factory are the matrices, the group, the moments, the folded checks and the weight-8 witness.
- The reduction to orbit representatives uses only automorphisms that the engines verified on the reconstructed matrices; the affine reduction for `RM(2, 13)^⊥` uses only generators and orbit sizes that the engines computed.
- Bloom filters and hash keys only select candidates; every reported zero-syndrome set is confirmed on the full syndromes and, outside the tamper runs, on the raw check rows.
- The copy bits of `[[14094,2290,8]]` are one fixed choice. The second-stage question of whether a suitable choice of copy bits rescues a design whose base code has words of weight 6 or 7 (for example a design with one more orbit in `P`) was not examined in this phase.
- `[[976,48,9]]` uses a puncture set found by a randomised search; no claim is made that 48 is the largest number of punctures compatible with distance 9.
- The design generator and the search that found the designs are not part of the trust base: both engines rebuild everything from the design file.

## 7. Sources and prior-art pin

- Snapshot `data/msd_triorthogonal/frontier_snapshot.json`: catalogue commit `7f738166c013444c401f7afde04294f8627afc4e`; arXiv:2610.06535v1 TABLE V; A. Wills, arXiv:2608.24000v1, Lemma 4.1 and Example 3.8.
- Pin `data/msd_triorthogonal/phase8/prior_art_pin.json` (SHA-256 `c0230b9633c17fe1…`), observed `2026-12-03T22:52:21Z`:
  - catalogue `refs/heads/main` = `7f738166c013444c401f7afde04294f8627afc4e`; equal to the snapshot's commit: `True`; refs listed: 5.
  - arXiv version tags listed: `2608.24000`: [v1]; `2610.06535`: [v1].
  - the most recent arXiv identifiers (at most ten) for each search query, compared with the lists of the Phase 7 pin (observed `2026-12-02T22:16:58Z`): `all:triorthogonal`: 10 listed, 0 absent from the Phase 7 pin; `abs:"magic state distillation"`: 10 listed, 1 absent from the Phase 7 pin (`2611.41046v2`); `abs:"weighted Reed-Muller"`: 6 listed, 0 absent from the Phase 7 pin. The pin records identifiers only; it does not assess the papers.

## 8. Reproduction

The replay writes into `dist/msd_phase8_replay/` and compares every deterministic field with the stored files; it does not modify `data/`. The recorded runs of all 7 steps took 84 minutes in total on 3 threads.

```bash
PYTHONPATH=src python3 scripts/msd_phase8_designs.py --check
PYTHONPATH=src python3 scripts/msd_phase8_certify.py --replay dist/msd_phase8_replay --only l13_tamper_w4 --only cap7_tamper_w4
PYTHONPATH=src python3 scripts/msd_phase8_certify.py --replay dist/msd_phase8_replay
PYTHONPATH=src python3 scripts/render_msd_phase8_note.py --check
./verify.sh
```
