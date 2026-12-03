# Phase 6: Sub-linear distance-7 and distance-8 pure-T magic-state factories from quadratic `(u | u+v)` weighted Reed–Muller designs

Phase 6 completes the `d = 3..8` pure-`T` magic-state distillation sweep using the quadratic `(u | u+v)` weighted Reed–Muller parent code `W = {(a, a + b) : a ∈ RM(r, L), b ∈ RM(2, L)}` (`2r + 2 < L`, `L = 11, r = 4`) with `s ∈ {0, 1}` double-punctures `Q ⊂ F ⊂ P` inside an 8-point 3-flat `F ⊂ F_2^{11}`. Every numerical entry in this note is generated deterministically by `scripts/render_msd_phase6_note.py` from committed JSON certificates under `data/msd_triorthogonal/phase6/`; `./verify.sh` re-renders this note via `--check` and fails on any mismatch.

## 1. Certified Phase 6 frontier factories

“Certified” refers strictly to the four certificates `data/msd_triorthogonal/phase6/qc-msd-*.json`, each independently verified by two algorithmically distinct C11 exact engines compiled with `-std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all`.

| certificate | `(L, r, s)` | symmetry | factory | checks `r_chk` | rows `N` | `γ = ln(n/k)/ln d` enclosure (9dp, outward) | `γ < 1` (`n < d·k`) | Wills Lemma 4.1 | role |
|---|---|---|---|---:|---:|---|---|---|---|
| `qc-msd-3533-563-7.json` | (11, 4, 1) | none (unreduced) | `[[3533,563,7]]` | 66 | 629 | [0.943837525, 0.943837526] | True (`7k − n = 408`) | all `m ≥ 3` | `flagship_d7_sublinear_global_frontier` |
| `qc-msd-3589-507-8.json` | (11, 4, 0) | `C_23 ⋊ C_11` (`|G|=253`) | `[[3589,507,8]]` | 122 | 629 | [0.941174756, 0.941174757] | True (`8k − n = 467`) | all `m < 36` (crosses `m = 36`) | `flagship_d8_sublinear_global_frontier` |
| `qc-msd-3590-506-8.json` | (11, 4, 0) | `C_23 ⋊ C_11` (`|G|=253`) | `[[3590,506,8]]` | 123 | 629 | [0.942258184, 0.942258185] | True (`8k − n = 458`) | all `m < 36` (crosses `m = 36`) | `pure_orbit_d8_sublinear_global_frontier` |
| `qc-msd-3588-508-7.json` | (11, 4, 1) | `C_23 ⋊ C_11` (`|G|=253`) | `[[3588,508,7]]` | 121 | 629 | [1.004603823, 1.004603824] | False (`n − 7k = 32`) | all `m ≥ 3` | `symmetric_d7_and_d8_algebraic_control` |

**Headline sub-linear `d = 7` frontier (`L = 11, r = 4, s = 1`).** `[[3533,563,7]]` satisfies the exact integer sub-linearity inequality `7 · 563 − 3,533 = 408 > 0`, achieving `γ ∈ [0.943837525, 0.943837526] < 1.0000`, strictly below the global catalogue `d = 7` minimum `[[1842,206,7]]` (`γ ∈ [1.125813054, 1.125813055]`) by `−0.1820` (`−16.2%`), with 100% unreduced exhaustive `w_1 = … = w_6 = 0` across all `C(3533, 3) = 7,343,630,206` triples and 100% exhaustive `C(629, 3) = 41,278,754` kept-column triple moments.

**Headline sub-linear `d = 8` frontier (`L = 11, r = 4, s = 0, C_23 ⋊ C_11`).** `[[3589,507,8]]` satisfies `8 · 507 − 3,589 = 467 > 0` with `γ ∈ [0.941174756, 0.941174757] < 1.0000` (and pure-orbit `[[3590,506,8]]` achieves `γ ∈ [0.942258184, 0.942258185] < 1.0000`), strictly below the global catalogue `d = 8` minimum `[[1893,155,8]]` (`γ ∈ [1.203444763, 1.203444764]`) by `−0.2623` (`−21.8%`). Both independent C11 engines directly verify the order-253 `C_23 ⋊ C_11` automorphism group on the reconstructed `G_0` and `[G_1; G_0]` row spaces, exhaustively prove `w_1 = … = w_7 = 0` across all 17 (resp. 18) kept orbits, verify 100% of all `C(629, 3) = 41,278,754` kept-column triple moments, and verify an explicit weight-8 harmful witness. Wills Lemma 4.1 (`arXiv:2608.24000v1`) does not cross `[[3589,507,8]]` until `m = 36` (`n = 60,137,104,152` qubits, over 16.7 million times larger).

## 2. Exact integer comparison with the pinned frontier and Wills (arXiv:2608.24000v1)

*Evidence class: confirmed.* Every comparison below is an exact integer cross-multiplication `n · k′ < n′ · k` against the pinned populations (`magic-state-factory-repo` commit `7f738166`, `arXiv:2610.06535v1` Table V, and `arXiv:2608.24000v1` Lemma 4.1 & Example 3.8).

| factory | `d` | population / baseline | reference | reference `γ` (9dp) | exact integer test `n·k′ < n′·k` | rows at or below |
|---|---:|---|---|---|---|---:|
| `[[3533,563,7]]` | 7 | (a) catalogue (44 exact d=7) | `[[1842,206,7]]` | [1.125813054, 1.125813055] | 727,798 < 1,037,046: True | 0 |
| `[[3533,563,7]]` | 7 | (b) arXiv:2610.06535v1 TABLE V (1 exact d=7) | `[[127,1,7]]` | [2.488856339, 2.489514760] | 3,533 < 71,501: True | 0 |
| `[[3533,563,7]]` | 7 | Wills Lemma 4.1 (all `m ≥ 3`, global min `m = 14`) | `[[15291,1093,7]]` | [1.355837633, 1.355837634] | 3,861,569 < 8,608,833: True | 0 |
| `[[3533,563,7]]` | 7 | Hastings–Haah Example 3.8 (all `m ≥ 3`, global min `m = 16`) | `[[63019,2517,7]]` | [1.654942060, 1.654942061] | 8,892,561 < 35,479,697: True | 0 |
| `[[3589,507,8]]` | 8 | (a) catalogue (19 exact d=8) | `[[1893,155,8]]` | [1.203444763, 1.203444764] | 556,295 < 959,751: True | 0 |
| `[[3589,507,8]]` | 8 | (b) arXiv:2610.06535v1 TABLE V (1 exact d=8) | `[[742,36,8]]` | [1.455116791, 1.455116792] | 129,204 < 376,194: True | 0 |
| `[[3589,507,8]]` | 8 | Wills Lemma 4.1 (best for `m < 36`, `m = 34`) | `[[15,088,863,318, 2,091,005,866, 8]]` | [0.950405037, 0.950405038] | 7,504,620,053,074 < 7,650,053,702,226: True | 0 (`m < 36`) |
| `[[3589,507,8]]` | 8 | Wills Lemma 4.1 (first crossing `m = 36`) | `[[60,137,104,152, 8,582,372,584, 8]]` | [0.936268986, 0.936268987] | 30,489,511,805,064 ≤ 30,802,135,203,976: True (Wills crosses) | — |
| `[[3589,507,8]]` | 8 | Hastings–Haah Example 3.8 (all `m ≥ 3`, global min `m = 19`) | `[[507624,16664,8]]` | [1.642984539, 1.642984544] | 59,807,096 < 257,365,368: True | 0 |
| `[[3590,506,8]]` | 8 | (a) catalogue (19 exact d=8) | `[[1893,155,8]]` | [1.203444763, 1.203444764] | 556,450 < 957,858: True | 0 |
| `[[3590,506,8]]` | 8 | (b) arXiv:2610.06535v1 TABLE V (1 exact d=8) | `[[742,36,8]]` | [1.455116791, 1.455116792] | 129,240 < 375,452: True | 0 |
| `[[3590,506,8]]` | 8 | Wills Lemma 4.1 (best for `m < 36`, `m = 34`) | `[[15,088,863,318, 2,091,005,866, 8]]` | [0.950405037, 0.950405038] | 7,506,711,058,940 < 7,634,964,838,908: True | 0 (`m < 36`) |
| `[[3590,506,8]]` | 8 | Wills Lemma 4.1 (first crossing `m = 36`) | `[[60,137,104,152, 8,582,372,584, 8]]` | [0.936268986, 0.936268987] | 30,429,374,700,912 ≤ 30,810,717,576,560: True (Wills crosses) | — |
| `[[3590,506,8]]` | 8 | Hastings–Haah Example 3.8 (all `m ≥ 3`, global min `m = 19`) | `[[507624,16664,8]]` | [1.642984539, 1.642984544] | 59,823,760 < 256,857,744: True | 0 |
| `[[3588,508,7]]` | 7 | (a) catalogue (44 exact d=7) | `[[1842,206,7]]` | [1.125813054, 1.125813055] | 739,128 < 935,736: True | 0 |
| `[[3588,508,7]]` | 7 | (b) arXiv:2610.06535v1 TABLE V (1 exact d=7) | `[[127,1,7]]` | [2.488856339, 2.489514760] | 3,588 < 64,516: True | 0 |
| `[[3588,508,7]]` | 7 | Wills Lemma 4.1 (all `m ≥ 3`, global min `m = 14`) | `[[15291,1093,7]]` | [1.355837633, 1.355837634] | 3,921,684 < 7,767,828: True | 0 |
| `[[3588,508,7]]` | 7 | Hastings–Haah Example 3.8 (all `m ≥ 3`, global min `m = 16`) | `[[63019,2517,7]]` | [1.654942060, 1.654942061] | 9,030,996 < 32,013,652: True | 0 |

### 2.1 Exact Wills Lemma 4.1 dichotomy at `d = 7` vs `d = 8`

In Wills (`arXiv:2608.24000v1`, Lemma 4.1), `d = min{ C(r+1, >w), 2^{r-h+1} + C(r-h+1, >w) }` with `1 ≤ w, h ≤ r`, `3r < m - 1 + h`, `2r < m - 1`, `r < m - 2`, and `k = ∑_{i=0}^{w} C(m-1, i)`:
- **`d = 7` (no finite crossing):** `2^{r-h+1} + C(r-h+1, >w)` never equals `7` for `w ≥ 1`, so `C(r+1, >w) = 7` forces `(r, w) = (5, 4)` with `h ∈ {1, 2, 3}`, `m ≥ 14`. Because `w = 4` is fixed (`k = O(m^4)`), `n(m)/k(m)` is strictly increasing in `m` and attains its exact global minimum over ALL `m ≥ 3` at `m = 14` (`[[15291,1093,7]]`, `γ ∈ [1.355837633, 1.355837634]`). Every certified Phase 6 `d = 7` factory beats every Wills Lemma 4.1 and Example 3.8 `d = 7` member across all `m ≥ 3`.
- **`d = 8` (exact finite crossing at `m = 36`, `60.137` billion qubits):** Setting `t = r - h + 1 = 3` (`h = r - 2`) and `w = r - 1` (`r = ⌊(m - 4)/2⌋ ≥ 6`) yields an infinite `d = 8` branch whose rate grows linearly (`w ~ m/2 - 3`), driving `n(m)/k(m) → 3` (`γ → ln(3)/ln(8) ≈ 0.52832`) as `m → ∞`. Exact integer comparison confirms that both `[[3589,507,8]]` and `[[3590,506,8]]` strictly beat EVERY admissible Wills Lemma 4.1 `d = 8` member for all `m ≤ 35` (up to `n = 30,996,535,836` physical qubits), with the exact first crossing at `m = 36` (`[[60,137,104,152, 8,582,372,584, 8]]`, `γ ∈ [0.936268986, 0.936268987]`). For Hastings–Haah Example 3.8 (`3r < m, d = C(r+1, >w)`), `(r, w) = (6, 5)` is unique for `d = 8`, so every Phase 6 `d = 8` factory beats all Example 3.8 members for all `m ≥ 3` with no finite crossing.

## 3. Construction, `L = 9` dual obstruction, and dual-engine exact verification

At `L = 9, r = 3`, the quadratic parent `W = {(a, a + b) : a ∈ RM(3, 9), b ∈ RM(2, 9)}` coincides with the Plotkin expansion of `RM(3, 10)`, whose `A`-dual `RM(3, 9)^⊥ = RM(5, 9)` has minimum distance only `2^{r+1} = 16` (4-flats in `F_2^9`). At our tested `L = 9, r = 3` controls (`|P| = 130`), affine 4-flats `H` with `|H ∩ P| ∈ {12, 13}` whose `h`-bits match an 8-point 3-flat `F′ ⊂ H` create immediate weight-3 and weight-4 Case-B faults (verified below on both `s = 1` and `s = 0`), and `C(894, 7)/2^{46} ≈ 1,257 ≫ 1`. Moving up one odd level to `L = 11, r = 4` (`2r + 2 = 10 < 11`) doubles the `A`-dual minimum distance to `2^{r+1} = 32` (5-flats in `F_2^{11}`), removing 4-flat obstructions and providing enough ambient freedom to find `d = 7, 8` designs. Dual distance `32` alone does not preclude low-weight Case-B faults for arbitrary information sets `P` (for example, extending 31 points of a coordinate 5-flat `H` to an information set `P` and puncturing those 31 points on copy 0 restricts the dual word `(1_H, 0)` to a weight-1 harmful fault), so the exhaustive distance searches below remain indispensable for every `L = 11` design:
- **Unreduced `d = 7` (`[[3533,563,7]]`):** Standard full-rank `|P| = 562 = dim RM(4, 11)`, `s = 1` double puncture inside an 8-point 3-flat `F ⊂ P`, giving `r_chk = 66` (`C(3533, 6)/2^{66} ≈ 0.036 ≪ 1`), exact `w_1 = … = w_6 = 0` without any symmetry reduction, and explicit weight-7 harmful witness `F \ Q`.
- **Automorphism-symmetric `d = 8` (`[[3589,507,8]]`, `[[3590,506,8]]`) and `d = 7` control (`[[3588,508,7]]`):** Identify `F_2^{11} ≅ GF(2^{11}) = F_2[x]/(x^{11} + x^2 + 1)`. The semidirect Frobenius subgroup `G = C_23 ⋊ C_11` of order `253` (generated by `x ↦ g_{23} · x` with `g_{23} = α^{89}` and Frobenius `x ↦ x^2`) partitions `F_2^{11}` into `8` orbits of size `253`, `1` orbit of size `23`, and `{0}`. Puncturing one 253-orbit on copy 0 and a second 253-orbit on copy 1 (plus 0, 1, or 2 copies of `0`) yields `G`-invariant full-rank designs with `r_chk ∈ {121, 122, 123}` and only `16–18` kept orbits, making exact `w_1 = … = w_7 = 0` verification via matrix-verified orbit reduction tractable in ~3–5 minutes on 3 CPU threads.

### 3.1 Per-factory dual-engine verification log

- `[[3533,563,7]]` (`qc-msd-3533-563-7.json`, design SHA-256 `567f81e718d483c9…`, `(L, r, s) = (11, 4, 1)`, unreduced (no symmetry)): Lemma 1 exact (`2r + 2 = 10 < L = 11`); direct kept-column moments: 0 single violations (629 rows), 0 pair violations (197,506 pairs), 0 triple violations (41,278,754 triples, 100% exhaustive=True, 1.342s); Engine 1 (`msd_phase6_verify_mitm`): `w1=…=w6=0`, raw-verified weight-7 witness `[1793, 1904, 2094, 442, 3166, 1608, 3456]` (label weight 9), total 127.798s; Engine 2 (`msd_phase6_verify_hash`): `w1=…=w6=0`, identical raw-verified weight-7 witness `[1793, 1904, 2094, 442, 3166, 1608, 3456]` (label weight 9), total 151.936s.
- `[[3589,507,8]]` (`qc-msd-3589-507-8.json`, design SHA-256 `31e05b26bd8a19f6…`, `(L, r, s) = (11, 4, 0)`, matrix-verified `C_23 ⋊ C_11` (`|G|=253`, max kept orbit `253`, 17 kept orbits)): Lemma 1 exact (`2r + 2 = 10 < L = 11`); direct kept-column moments: 0 single violations (629 rows), 0 pair violations (197,506 pairs), 0 triple violations (41,278,754 triples, 100% exhaustive=True, 0.981s); Engine 1 (`msd_phase6_verify_mitm`): `w1=…=w7=0`, raw-verified weight-8 witness `[0, 1796, 1918, 1920, 2986, 2988, 1310, 3101]` (label weight 8), total 481.981s; Engine 2 (`msd_phase6_verify_hash`): `w1=…=w7=0`, identical raw-verified weight-8 witness `[0, 1796, 1918, 1920, 2986, 2988, 1310, 3101]` (label weight 8), total 346.847s.
- `[[3590,506,8]]` (`qc-msd-3590-506-8.json`, design SHA-256 `05f9faefa6801163…`, `(L, r, s) = (11, 4, 0)`, matrix-verified `C_23 ⋊ C_11` (`|G|=253`, max kept orbit `253`, 18 kept orbits)): Lemma 1 exact (`2r + 2 = 10 < L = 11`); direct kept-column moments: 0 single violations (629 rows), 0 pair violations (197,506 pairs), 0 triple violations (41,278,754 triples, 100% exhaustive=True, 1.466s); Engine 1 (`msd_phase6_verify_mitm`): `w1=…=w7=0`, raw-verified weight-8 witness `[1797, 2, 1798, 3, 1808, 14, 19, 1813]` (label weight 8), total 510.874s; Engine 2 (`msd_phase6_verify_hash`): `w1=…=w7=0`, identical raw-verified weight-8 witness `[1797, 2, 1798, 3, 1808, 14, 19, 1813]` (label weight 8), total 367.235s.
- `[[3588,508,7]]` (`qc-msd-3588-508-7.json`, design SHA-256 `08c3cafcefffe6f1…`, `(L, r, s) = (11, 4, 1)`, matrix-verified `C_23 ⋊ C_11` (`|G|=253`, max kept orbit `253`, 16 kept orbits)): Lemma 1 exact (`2r + 2 = 10 < L = 11`); direct kept-column moments: 0 single violations (629 rows), 0 pair violations (197,506 pairs), 0 triple violations (41,278,754 triples, 100% exhaustive=True, 0.976s); Engine 1 (`msd_phase6_verify_mitm`): `w1=…=w6=0`, `w7_harmful>0` caught, raw-verified weight-7 witness `[1795, 1917, 1919, 2985, 2987, 1309, 3100]` (label weight 9), total 502.725s; Engine 2 (`msd_phase6_verify_hash`): `w1=…=w6=0`, `w7_harmful>0` caught, identical raw-verified weight-7 witness `[1795, 1917, 1919, 2985, 2987, 1309, 3100]` (label weight 9), total 367.240s.

## 4. Cross-phase regressions and negative controls

- **Phase 5 `[[3531,565,5]]` regression (design SHA-256 `e967afe0f5f85d40…`):** Engine 1 (`6.819s`) and Engine 2 (`7.555s`) both confirmed `w1=…=w4=0`, exact `w5_harmful = 3`, and identical weight-5 witness.
- **Phase 5 `[[3532,564,6]]` regression & algebraic `s = 2` rejection of `d_Z ≥ 7` (design SHA-256 `90672880373023a2…`):** Engine 1 (`117.276s`) and Engine 2 (`156.079s`) both confirmed `w1=…=w5=0`, rejected `d_Z ≥ 7` with exact `w6_harmful = 61`, and verified identical weight-6 witness.
- **Algebraic `s = 1` rejection of `d_Z ≥ 8` (`[[3588,508,7]]`, design SHA-256 `08c3cafcefffe6f1…`):** Doubly-puncturing `Q = {0}` preserves `w1=…=w6=0` (`d_Z = 7`) while creating weight-7 faults `F_0 \ {0}`; both engines rejected `d_Z ≥ 8` (Engine 1 `w7_harmful = 1,820`, Engine 2 `w7_harmful = 1,820`).
- **Algebraic `L = 9, r = 3` 4-flat dual obstruction controls (`[[893,131]]` SHA `934888a83146dff2…`, `[[894,130]]` SHA `89dd4bb66a3e0f95…`):** Both engines caught exact Case-B affine 4-flat faults (`s=1`: `w3=3`, `w4=44`; `s=0`: `w3=3`, `w4=43`).
- **Injected syndrome tamper `--tamper-w6` on `[[3533,563,7]]`:** Both engines rejected `d_Z ≥ 7` (Engine 1 `w6_harmful = 1`, Engine 2 `w6_harmful = 1`).
- **Injected syndrome tamper `--tamper-w7` on `[[3589,507,8]]`:** Both engines rejected `d_Z ≥ 8` (Engine 1 `w7_harmful = 20`, Engine 2 `w7_harmful = 20`).

## 5. Limits & trust base

- For all four certified Phase 6 factories, `d_Z` is **100% exact**: exhaustive exclusion of all fault sets of weight `≤ d_Z - 1` by two algorithmically independent C11 engines (compiled with UBSan `-fsanitize=undefined -fno-sanitize-recover=all`), paired with an explicit raw-matrix-verified harmful witness of exact weight `d_Z` (`G_0 e = 0` and `G_1 e ≠ 0`).
- Triorthogonality is verified **100% exhaustively on kept columns** across all `629` single moments, all `197,506` pair moments, and **all `C(629, 3) = 41,278,754` triple moments** (`0` violations, zero sampling) for every certified Phase 6 factory, in addition to the exact algebraic Lemma 1 proof (`2r + 2 = 10 < 11`).
- For the `C_23 ⋊ C_11`-symmetric `d = 8` factories, the orbit reduction for `w_6` and `w_7` does NOT trust design metadata: both engines independently verify directly on the reconstructed GF(2) matrices `G_0_kept` and `[G_1_kept; G_0_kept]` that both group generators preserve both row spaces identically.
- The generator (`scripts/msd_phase6_gen.c`) is not in the verification trust base; both verifiers reconstruct the full factory from scratch solely from the compact design JSON.

## 6. Sources & fresh prior-art pin

- Fresh prior-art pin (`data/msd_triorthogonal/phase6/prior_art_pin.json`, SHA-256 `5715597edddd58f5…`, observed `2026-12-02T17:43:03Z`):
  - `magic-state-factory-repo`: `main` at `7f738166c013444c401f7afde04294f8627afc4e` (matches Phase 2 commit `7f738166…`: `True`).
  - `arXiv:2608.24000` versions: `[v1]`; `arXiv:2610.06535` versions: `[v1]`.
  - INSPIRE forward citations of `arXiv:2608.24000` (recid 3195568): 9 records; pinned `data/msd_triorthogonal/frontier_snapshot.json` SHA-256 `452038ce2438c2591881afed68c1dcadcb2e76a36fd5c64c22b7d4246140d43c`.
  - No post-2026-10-05 public qubit pure-T factory improves on catalogue d=7 [[1842,206,7]] (gamma=1.125813) or d=8 [[1893,155,8]] (gamma=1.203445).

## 7. Reproduction

```bash
PYTHONPATH=src python3 scripts/msd_phase6_certify.py --threads 3
PYTHONPATH=src python3 scripts/render_msd_phase6_note.py --check
./verify.sh
```
