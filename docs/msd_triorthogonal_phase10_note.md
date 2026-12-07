INTERNAL WORKING NOTE — DO NOT DISTRIBUTE

> Kept inside the lab's private repository. Submission to the factory catalogue, arXiv or any public forum requires explicit sign-off from the project owner.

# Phase 10: hardware-scale `n ≤ 1000` pure-T frontier at distances 8, 9 and 10 on punctured `RM(3, 10)`, and an exact `d ≥ 11` no-go bound

Phase 10 certifies three hardware-scale (`n ≤ 1000`) pure-`T` magic-state factories from punctured `RM(3, 10)` (`N = 1024`, `dim = 176`, `3r = 9 < 10`): `[[948,76,8]]` (`γ ∈ [1.213605245, 1.213605246]`), `[[969,55,9]]` (`γ ∈ [1.305706961, 1.305706962]`), and `[[990,34,10]]` (`γ ∈ [1.464156277, 1.464156278]`), each certified directly by two independently written strict-UBSan C11 engines. At `d = 8` and `d = 9` these set new `n ≤ 1000` records over the pinned public catalogue (commit `7f738166`), open catalogue PR #3 (Dec 4, 2026 pin `823ccd6b`), arXiv:2610.06535v1 TABLE V, and Phase 8's `[[976,48,9]]`. At `d = 10`, `[[990,34,10]]` is certified exact to weight 9 via the Separated Anchor-Annihilator Self-Join (Section 2) and is honestly scoped behind the catalogue's San-José GRS `[[770,28,10]]`. At `d ≥ 11`, an exact 5-line pigeonhole proof (Section 3) establishes that no punctured `RM(3, 10)` factory can simultaneously achieve `d_Z ≥ 11` and `n ≤ 1000` (`k ≤ 19`, `n ≥ 1005`). Every number below is produced by `scripts/render_msd_phase10_note.py` from the JSON files under `data/msd_triorthogonal/phase10/`; `tests/test_msd_phase10.py` re-renders the note and fails on any difference.

## 1. Certified factories

“Certified” means: listed in `data/msd_triorthogonal/phase10/phase10_summary.json` with a certificate file in which two separately written exact C11 engines, both compiled with `-std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all -pthread`, agree on every reported field.

| certificate | symmetry of `P` | group order | kept orbits | factory | checks `r_chk` | rows `N` | `γ = ln(n/k)/ln d` (9 dp, rounded outward) |
|---|---|---:|---:|---|---:|---:|---|
| `punctured_rm3_l10_c15c4_948_76_d8` → `qc-msd-948-76-8.json` | `C15_semidirect_C4_on_GF16xGF16xGF4` | 60 | 25 | `[[948,76,8]]` | 100 | 176 | [1.213605245, 1.213605246] |
| `punctured_rm3_l10_c17c2_969_55_d9` → `qc-msd-969-55-9.json` | `C17_semidirect_C2_on_GF256xF2sq` | 34 | 57 | `[[969,55,9]]` | 121 | 176 | [1.305706961, 1.305706962] |
| `punctured_rm3_l10_c11c2_990_34_d10` → `qc-msd-990-34-10.json` | `C11_semidirect_C2_on_GF1024` | 22 | 59 | `[[990,34,10]]` | 142 | 176 | [1.464156277, 1.464156278] |

**Exact 80-digit integer-bracketed `γ` enclosures (exact `Fraction` arithmetic, 1500-term series):**

- `[[948,76,8]]`: `γ ∈ [1.21360524515155787069583528766071185386481569530595752565575729151999968038120803, 1.21360524515155787069583528766071185386481569530595752565575729151999968038120804]`
- `[[969,55,9]]`: `γ ∈ [1.30570696152343799506046002122440172754850162278340298102023988024580682435248627, 1.30570696152343799506046002122440172754850162278340298102023988024580682435248628]`
- `[[990,34,10]]`: `γ ∈ [1.46415627755529479158634698870042480333120265896068988556547435581840908626902889, 1.46415627755529479158634698870042480333120265896068988556547435581840908626902890]`

**`[[948,76,8]]` (`C_15 : C_4`, `d = 8`).** `γ ∈ [1.213605245, 1.213605246]`. Both engines verify the order-60 automorphism group (25 kept orbits), prove zero zero-syndrome sets of weight 1 to 7, check all 893,200 row triples, and verify an explicit weight-8 harmful witness (`|F ∩ P| = 8`). Among all pinned catalogue rows with `n ≤ 1000` and exact `d = 8` (16 rows), the best is `[[954,70,8]]`, `γ ∈ [1.256187479, 1.256187480]`, and `948 · 70 = 66,360 < 954 · 76 = 72,504` (zero `n ≤ 1000` catalogue rows at or below this exponent).

**`[[969,55,9]]` (`C_17 : C_2`, `d = 9`).** `γ ∈ [1.305706961, 1.305706962]`. Both engines verify the order-34 automorphism group (57 kept orbits), prove zero zero-syndrome sets of weight 1 to 8, check all 893,200 row triples, and verify an explicit weight-9 harmful witness (`|F ∩ P| = 7`). It strictly beats the pinned `n ≤ 1000` catalogue best `[[756,32,9]]` (`31,008 < 41,580`), open catalogue PR #3 (Dec 4, 2026 pin `823ccd6b`) `[[979,45,9]]` (`43,605 < 53,845`), and Phase 8's `[[976,48,9]]` (`46,512 < 53,680`).

**`[[990,34,10]]` (`C_11 : C_2`, `d = 10`).** `γ ∈ [1.464156277, 1.464156278]`. Both engines verify the order-22 automorphism group (59 kept orbits), prove zero zero-syndrome sets of weight 1 to 9 via the Separated Anchor-Annihilator Self-Join (Section 2), check all 893,200 row triples, and verify an explicit weight-10 harmful witness (`|F ∩ P| = 6`). In the pinned `n ≤ 1000` catalogue (8 exact `d = 10` rows), it is honestly scoped behind the San-José GRS code `[[770,28,10]]` (`γ ∈ [1.439332693, 1.439332694]`, `27,720 ≥ 26,180`), while outperforming the second-best `n ≤ 1000` catalogue row `[[728,24,10]]` and every `d = 10` punctured `RM(3, 10)` construction found in our symmetric search.

## 2. Separated Anchor-Annihilator Self-Join (exact `w ≤ 9`)

**Setting.** Let `H ∈ F_2^{r_chk × n}` be the parity-check matrix `G_0` of a punctured Reed–Muller factory with verified linear automorphism group `G` partitioning the `n` kept columns into `O` orbits. Pick one orbit representative (*anchor*) from each orbit, forming `P_anch` (`|P_anch| = O`), and put `P_rest = {1, …, n} \ P_anch` (`|P_rest| = R = n − O`). Every nonempty subset `S ⊆ {1, …, n}` has an image under `G` that intersects `P_anch` (because `P_anch` meets every orbit), so a set `S` is *canonical* whenever `|S ∩ P_anch| ≥ 1`, and zero canonical zero-syndrome sets of weight `w` imply zero zero-syndrome sets of weight `w` overall.

**Lemma (Separated Anchor-Annihilator Self-Join).** Let `V = span_{F_2}{h_a : a ∈ P_anch} ⊆ F_2^{r_chk}` be the column span of the anchor syndromes, of dimension `ρ = dim(V) ≤ O`, and let `U = V^⊥ ⊆ F_2^{r_chk}` be its orthogonal complement of dimension `ν = r_chk − ρ`. Fix a linear map `Π : F_2^{r_chk} → F_2^ν` whose rows form a basis of `U` (so `Π(h_a) = 0` for every `a ∈ P_anch`). Then for every canonical subset `S = A ⊔ B` with `A = S ∩ P_anch ≠ ∅`, `B = S ∩ P_rest`, and `H(S) = 0`:

1. `Π(H(B)) = Π(H(A)) + Π(H(B)) = Π(H(S)) = 0`.
2. In particular, for `|S| = 9` with `|A| = 1` and `|B| = 8`, writing `B = B_1 ⊔ B_2` with `|B_1| = |B_2| = 4` (ordered by `max(B_1) < min(B_2)` in `P_rest`), we have `Π(H(B_1)) = Π(H(B_2))`, so every `(1, 8)` solution is found by a single 4-set self-join over `P_rest` alone using `Π(H(·))` as pass/key bits, testing `H(B_1) ⊕ H(B_2)` against the size-1 anchor table `AnchTable[1]`.
3. Every canonical weight-`w` (`w ∈ {8, 9}`) set with `|A| ≥ 2` has `|B| ≤ 7`. Only anchor subset sizes 1–4 are materialized (`AnchTable[1..4]`); anchor sizes 5–8 are matched by ordered joins of `AnchTable[r − 4]` with `AnchTable[4]` (for `|B| ∈ {0, …, 4}`), and the all-anchor case `|A| = 9, |B| = 0` uses an ordered join of a singleton anchor with two `AnchTable[4]` entries. Splitting `B` into a 4-set from the same `P_rest` pass plus a `1..3`-set (for `|B| ∈ {5, 6, 7}`) or querying `B` directly when `Π(H(B)) = 0` (for `|B| ∈ {0, …, 4}`) covers every partition `(r, w − r)` with `1 ≤ r ≤ w` with zero anchor-anchor collisions in the 4-set table.

**Proof.** Linearity of `Π` gives `Π(H(A)) = ∑_{a ∈ A} Π(h_a) = 0`, so `H(A) ⊕ H(B) = 0` implies `Π(H(B)) = 0`. Because `P_anch` and `P_rest` are disjoint, no anchor ever enters the `P_rest` 4-set table; hence the `C(R, 4)` table entries suffer no `O(O^2)` zero-key blowup. For `ν = 86` (`[[990, 34, 10]]`, `r_chk = 142`, `O = 59`, `ρ = 56`), a 13-bit pass prefix and 64-bit annihilator key give a `2^{−77}` heuristic collision rate for random projected sums; structured collisions (including differences in the anchor span `V`) are caught by the full-syndrome check performed by both engines. Engine 1 orders `(P_anch, P_rest)` with sorted arrays and binary search; Engine 2 mirrors the order `(P_rest, P_anch)` with reversed annihilator basis, blocked Bloom filters, and chained/open-addressing hash tables. ∎

**Application to `[[990,34,10]]`.** Here `n = 990`, `r_chk = 142`, `O = 59` anchors, `R = 931` non-anchor columns, and `ν = 86` independent annihilator rows (`64` key bits plus `13` pass bits). The 4-set pass enumerates all `C(931, 4) = 31,101,768,040` non-anchor 4-sets and queries all `C(931, 1) = 931`, `C(931, 2) = 432,915`, and `C(931, 3) = 134,059,345` smaller non-anchor sets against `AnchTable[1..4]`. Both engines confirm zero zero-syndrome sets at weights 1 through 9.

## 3. Exact Pigeonhole No-Go Bound for punctured `RM(3, 10)` at `d ≥ 11`

**Theorem (Exact Pigeonhole Obstruction for Punctured `RM(3, 10)` at `d_Z ≥ 11`).** Every punctured `RM(3, 10)` triorthogonal code (`L = 10`, `r = 3`, `N = 2^{10} = 1024`) with `Z`-distance `d_Z ≥ 11` satisfies `k ≤ 19` and `n = 1024 − k ≥ 1005 > 1000`.

**Proof.** Let `P ⊆ F_2^{10}` be any puncture set of size `k = |P| ≥ 20`. Because `C(k, 3) ≥ C(20, 3) = 1140 > 1024 = |F_2^{10}|`, the pigeonhole principle yields two distinct 3-subsets `T_1, T_2 ⊆ P` with equal coordinatewise XOR: `∑_{x ∈ T_1} x = ∑_{y ∈ T_2} y`. Let `U = T_1 Δ T_2` be their symmetric difference (`U ⊆ P`, `∑_{u ∈ U} u = 0`). Since `|T_1| = |T_2| = 3` and `T_1 ≠ T_2`, either:

- `|T_1 ∩ T_2| = 1`, so `|U| = 4` and the four points of `U` form an affine 2-flat `F_2 ⊆ F_2^{10}`. Picking any two additional points `p_1, p_2 ∈ P \ F_2` (which exist since `k ≥ 20 > 4`), the affine span `aff(F_2 ∪ {p_1, p_2})` has dimension at most `4`, so it is contained in an affine 4-flat `F ⊆ F_2^{10}` with `|F ∩ P| ≥ 6`.
- `|T_1 ∩ T_2| = 0`, so `|U| = 6` and the relation `∑_{u ∈ U} u = 0` forces `dim(aff(U)) ≤ 4`; thus `U` lies in an affine 4-flat `F ⊆ F_2^{10}` with `|F ∩ P| ≥ 6`.
(Note `|T_1 ∩ T_2| = 2` is impossible because `T_1 Δ T_2` would be two distinct points summing to `0`.)

In either case there is an affine 4-flat `F` with `|F| = 16` and `|F ∩ P| ≥ 6`. The indicator vector `1_F` belongs to `RM(6, 10) = RM(3, 10)^⊥`. Restricting `1_F` to the kept coordinates `Q = F_2^{10} \ P` gives a vector `e` of weight `|F \ P| = 16 − |F ∩ P| ≤ 10` satisfying `G_0 e = 0` and `(G_1 e)_p = 1_F(p)` for each `p ∈ P` (so `wt(G_1 e) = |F ∩ P| ≥ 6 > 0`). Hence `e` is harmful and `d_Z ≤ 10`. Therefore `d_Z ≥ 11` forces `k ≤ 19` and `n = 1024 − k ≥ 1005 > 1000`. ∎

**Numerical verification.** `C(20, 3) = 1,140 > 1,024 = 2^{10}`, so `k ≤ 19` and `n = 1024 − k ≥ 1,005 > 1000`. The Dec 4, 2026 pinned description of open catalogue PR #3 (`823ccd6b`) already remarks the stronger `k ≤ 16, n ≥ 1008` obstruction (from nonexistence of a binary `[17, ≥6, ≥8]` code) alongside its distance-11 factory `[[1008,16,11]]`; Phase 10 provides an elementary 5-line pigeonhole proof of the `n > 1000` hardware-cap consequence, confirming that any `n ≤ 1000, d ≥ 11` pure-`T` factory must come from outside the punctured `RM(3, 10)` family (for example San-José GRS codes).

## 4. Exact integer comparisons

*Evidence class: confirmed.* Each row compares two factories of the same distance by integer cross-multiplication: the factory has the strictly lower exponent exactly when `n · k′ < n′ · k`. Published factories are taken from `data/msd_triorthogonal/frontier_snapshot.json` (catalogue commit `7f738166`, pure-`T` filter `gate_family == 'T' and gate == '0+1+...+(k-1)'`, 1,522 of 1,525 rows; arXiv:2610.06535v1 TABLE V, 220 rows) and from open PR #3 (Dec 4, 2026 pin `823ccd6b`).

| factory | compared with | population | reference | reference `γ` (9 dp) | `n · k′` vs `n′ · k` | references at or below |
|---|---|---|---|---|---|---:|
| `[[948,76,8]]` | catalogue | 16 rows with exact `d = 8`, `n ≤ 1000` | `[[954,70,8]]` | [1.256187479, 1.256187480] | 66,360 < 72,504 | 0 |
| `[[948,76,8]]` | catalogue | 19 rows with exact `d = 8`, any length | `[[1893,155,8]]` | [1.203444763, 1.203444764] | 146,940 ≥ 143,868 | 2 |
| `[[948,76,8]]` | TABLE V | 1 row with exact `d = 8`, `n ≤ 1000` | `[[742,36,8]]` | [1.455116791, 1.455116792] | 34,128 < 56,392 | 0 |
| `[[969,55,9]]` | catalogue | 13 rows with exact `d = 9`, `n ≤ 1000` | `[[756,32,9]]` | [1.439227244, 1.439227245] | 31,008 < 41,580 | 0 |
| `[[969,55,9]]` | catalogue | 16 rows with exact `d = 9`, any length | `[[4158,280,9]]` | [1.227912655, 1.227912656] | 271,320 ≥ 228,690 | 1 |
| `[[969,55,9]]` | TABLE V | 1 row with exact `d = 9`, `n ≤ 1000` | `[[756,32,9]]` | [1.439227244, 1.439227245] | 31,008 < 41,580 | 0 |
| `[[969,55,9]]` | open PR #3 (Dec 4, 2026, `823ccd6b`) | pinned PR #3 title (`n ≤ 1000`) | `[[979,45,9]]` | [1.401708857, 1.401708858] | 43,605 < 53,845 | 0 |
| `[[969,55,9]]` | lab certificate | Phase 8 `n ≤ 1000` | `[[976,48,9]]` | [1.370939323, 1.370939324] | 46,512 < 53,680 | 0 |
| `[[990,34,10]]` | catalogue | 8 rows with exact `d = 10`, `n ≤ 1000` | `[[770,28,10]]` | [1.439332693, 1.439332694] | 27,720 ≥ 26,180 | 1 |
| `[[990,34,10]]` | catalogue | 11 rows with exact `d = 10`, any length | `[[4179,275,10]]` | [1.181739677, 1.181739678] | 272,250 ≥ 142,086 | 4 |

- **`[[948,76,8]]` (`n ≤ 1000` scope).** Catalogue rows with `d ≥ 8` (exact or not), `n ≤ 1000`, and `n/k ≤ 948/76`: 0. Wills Lemma 4.1 (`m ≤ 10`): 0 members with `d ≥ 8` and `n ≤ 1000` (0 at or below); Example 3.8: 0 members with `d ≥ 8` and `n ≤ 1000`.
- **`[[969,55,9]]` (`n ≤ 1000` scope).** Catalogue rows with `d ≥ 9` (exact or not), `n ≤ 1000`, and `n/k ≤ 969/55`: 0. Wills Lemma 4.1 (`m ≤ 10`): 0 members with `d ≥ 9` and `n ≤ 1000` (0 at or below); Example 3.8: 0 members with `d ≥ 9` and `n ≤ 1000`.
- **`[[990,34,10]]` (`n ≤ 1000` scope).** Catalogue rows with `d ≥ 10` (exact or not), `n ≤ 1000`, and `n/k ≤ 990/34`: 1. Wills Lemma 4.1 (`m ≤ 10`): 0 members with `d ≥ 10` and `n ≤ 1000` (0 at or below); Example 3.8: 0 members with `d ≥ 10` and `n ≤ 1000`.

## 5. What the two engines check

Engine 1 (`scripts/msd_phase10_verify_mitm.c`) builds `RM(r, L)` from monomial evaluations by row Gauss–Jordan elimination on the punctured coordinates, orders columns `(P_anch, P_rest)` for the separated annihilator stage, and joins by sorted prefix-bucket arrays and binary search. Engine 2 (`scripts/msd_phase10_verify_hash.c`) eliminates in reverse column order, splits passes on different syndrome bits, mirrors the annihilator ordering `(P_rest, P_anch)` with reversed annihilator basis, and joins using blocked Bloom filters, open-addressing hash tables, and chained anchor hash tables. Both engines support 192-bit syndromes (`r_chk ≤ 192`) and read only the design file.

### `[[948,76,8]]` (design SHA-256 `af360ba0543d397b…`)

- **Matrices & Group.** `G_1` (76 rows) = `I` and `G_0` (100 rows) = `0` on `P`; 948 kept columns. 2 linear generators verified on `[G_1; G_0]` and `G_0`: group order 60, 25 kept orbits (largest 60).
- **Search.** 948 columns, 100-bit syndromes, 25 orbit anchors. Weights 1–4 over all columns; anchored table `C(948, 3) = 141,546,196` items. Harmful counts, Engine 1: w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=0; Engine 2: w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=0.
- **Moments.** All 176 singles, 15,400 pairs and 893,200 triples (`C(176, 3)`) of `[G_1; G_0]` on kept columns: 0 violations (Engine 1, 0.005 s) and 0 violations (Engine 2, 0.005 s).
- **Witness.** Columns `[280, 314, 360, 369, 745, 756, 783, 824]`: weight 8, `G_0 e = 0`, `G_1 e` of weight 8; identical in both engines: `True`.
- **Recorded run (3 threads, `nice -n 15`).** Engine 1: 2.9 s; Engine 2: 4.9 s.

### `[[969,55,9]]` (design SHA-256 `723e1c3e87c61442…`)

- **Matrices & Group.** `G_1` (55 rows) = `I` and `G_0` (121 rows) = `0` on `P`; 969 kept columns. 2 linear generators verified on `[G_1; G_0]` and `G_0`: group order 34, 57 kept orbits (largest 17).
- **Search.** 969 columns, 121-bit syndromes, 57 orbit anchors. Weights 1–4 over all columns; anchored table `C(969, 4) = 36,508,290,126` items. Harmful counts, Engine 1: w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=0, w8=0; Engine 2: w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=0, w8=0.
- **Moments.** All 176 singles, 15,400 pairs and 893,200 triples (`C(176, 3)`) of `[G_1; G_0]` on kept columns: 0 violations (Engine 1, 0.005 s) and 0 violations (Engine 2, 0.005 s).
- **Witness.** Columns `[79, 82, 250, 319, 488, 562, 565, 743, 811]`: weight 9, `G_0 e = 0`, `G_1 e` of weight 7; identical in both engines: `True`.
- **Recorded run (3 threads, `nice -n 15`).** Engine 1: 265.7 s; Engine 2: 415.4 s.

### `[[990,34,10]]` (design SHA-256 `27231d00c90e77fb…`)

- **Matrices & Group.** `G_1` (34 rows) = `I` and `G_0` (142 rows) = `0` on `P`; 990 kept columns. 2 linear generators verified on `[G_1; G_0]` and `G_0`: group order 22, 59 kept orbits (largest 22).
- **Search.** 990 columns, 142-bit syndromes, 59 orbit anchors. Weights 1–4 over all columns; anchored table `C(990, 3) = 161,226,780` items; separated annihilator stage on 931 non-anchor columns (`ν = 86`, `C(931, 4) = 31,101,768,040` 4-sets, rest queries `[931, 432915, 134059345]`). Harmful counts, Engine 1: w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=0, w8=0, w9=0; Engine 2: w1=0, w2=0, w3=0, w4=0, w5=0, w6=0, w7=0, w8=0, w9=0.
- **Moments.** All 176 singles, 15,400 pairs and 893,200 triples (`C(176, 3)`) of `[G_1; G_0]` on kept columns: 0 violations (Engine 1, 0.005 s) and 0 violations (Engine 2, 0.005 s).
- **Witness.** Columns `[16, 35, 46, 48, 68, 74, 87, 102, 113, 115]`: weight 10, `G_0 e = 0`, `G_1 e` of weight 6; identical in both engines: `True`.
- **Recorded run (3 threads, `nice -n 15`).** Engine 1: 268.5 s; Engine 2: 408.1 s.

## 6. Regression on Phase 8 and negative controls

- **Phase 8 `[[976,48,9]]` replayed by the Phase 10 engines.** The design file is a byte copy of the Phase 8 design (SHA-256 `571a39b5b34a6ae2…`, equal to the reference certificate's: `True`). Both engines ran the full unreduced search to weight 8 (976 columns, 128-bit syndromes) and reproduce the Phase 8 certificate on 36 fields per engine and 9 moment fields: `True`. Recorded run: Engine 1 279.1 s, Engine 2 459.0 s.
- **Injected weight-4 set on `[[948,76,8]]` (`--tamper-w4`).** Both engines report `d ≥ 5` false and identical counts (weight 4: 1 set, 1 harmful); dual-engine agreement: `True`.
- **Injected weight-7 set on `[[948,76,8]]` (`--tamper-w7`).** Both engines report `d ≥ 8` false and identical counts (weight 7: 1 set, 1 harmful); dual-engine agreement: `True`.
- **Injected weight-4 set on `[[969,55,9]]` (`--tamper-w4`).** Both engines report `d ≥ 5` false and identical counts (weight 4: 1 set, 1 harmful); dual-engine agreement: `True`.
- **Injected weight-8 set on `[[969,55,9]]` (`--tamper-w8`).** Both engines report `d ≥ 9` false and identical counts (weight 8: 1 set, 1 harmful); dual-engine agreement: `True`.
- **Injected weight-4 set on `[[990,34,10]]` (`--tamper-w4`).** Both engines report `d ≥ 5` false and identical counts (weight 4: 1 set, 1 harmful); dual-engine agreement: `True`.
- **Injected weight-9 set on `[[990,34,10]]` (`--tamper-w9`).** Both engines report `d ≥ 10` false and identical counts (weight 9: 1 set, 1 harmful); dual-engine agreement: `True`.
- **3-way DP & thread failure tests.** `tests/test_msd_phase10.py` verifies exact 3-way count equality (`Engine 1 == Engine 2 == Python DP`) up to weight 9 on `RM(1, 5)` (`C_31`), exact dual-engine agreement up to weight 9 with `O = 11` anchors on `RM(2, 7)` (`C_7 : C_3`), rejection of malformed/rank-deficient/invalid-symmetry inputs, and fail-closed exit under `LD_PRELOAD` `EAGAIN` on `pthread_create` for all four worker entry points.

## 7. Scope, limits and prior-art pin

- All three factories are scoped to `n ≤ 1000`. Over all lengths, larger factories (such as Phase 9 `[[14055,2329,8]]` at `d = 8` and catalogue `[[4158,280,9]]` at `d = 9`) achieve lower `γ`.
- At `d = 10` (`n ≤ 1000`), `[[990,34,10]]` does not beat the pinned catalogue's San-José GRS code `[[770,28,10]]` (`γ ∈ [1.439332693, 1.439332694]`); it represents the best symmetric punctured `RM(3, 10)` distance-10 factory found in our search and is certified with exact dual-engine `w ≤ 9` proof.
- The design generator and symmetry search are outside the trust base: both C11 engines rebuild `RM(3, 10)`, `G_0`, `G_1`, the automorphism group, all moments, and all distance counts directly from the design JSON.
- Pin `data/msd_triorthogonal/phase10/prior_art_pin.json` (SHA-256 `042365d1bcd9240f…`), observed `2026-12-04T18:57:12Z`:
  - catalogue `refs/heads/main` = `7f738166c013444c401f7afde04294f8627afc4e`; equal to snapshot commit: `True`; refs listed: 7.
  - open pull requests: #2 (`d6889c13`, `2026-11-05T08:18:57Z`): Factory submission from @Strilanc (#1); #3 (`823ccd6b`, `2026-12-04T09:43:14Z`): Add punctured RM(3,10) factories [[979,45,9]] and [[1008,16,11]].
  - arXiv versions: `2608.24000`: [v1]; `2610.06535`: [v1].

## 8. Reproduction

The replay writes into `dist/msd_phase10_replay/` and compares every deterministic field with the stored files; it does not modify `data/`. The recorded runs of all 10 steps took 61 minutes in total on 3 threads.

```bash
uv run python scripts/msd_phase10_designs.py --check
uv run python scripts/msd_phase10_certify.py --replay dist/msd_phase10_replay --only d8_tamper_w4 --only d9_tamper_w4 --only d10_tamper_w4
uv run python scripts/msd_phase10_certify.py --replay dist/msd_phase10_replay
uv run python scripts/render_msd_phase10_note.py --check
uv run pytest -q tests/test_msd_phase10.py
```
