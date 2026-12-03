# Phase 7: Sub-0.90 distance-8 pure-T magic-state factory via hyperplane `C_11 ⋊ C_10` quadratic `(u | u+v)` designs

Phase 7 pushes the certified pure-`T` distance-8 magic-state distillation frontier strictly below `γ = 0.90` using the quadratic `(u | u+v)` weighted Reed–Muller parent code `W = {(a, a + b) : a ∈ RM(4, 11), b ∈ RM(2, 11)}` (`2r + 2 = 10 < L = 11`) with a low-overlap balanced puncture set `P = (P_0 × {0}) ∪ (P_1 × {1}) ⊂ F_2^{11}` invariant under the order-110 hyperplane group `C_11 ⋊ C_10 ≤ GL(10, 2)` acting on `GF(2^{10}) mod (x^{10} + x^3 + 1)`. Every numerical entry in this note is generated deterministically by `scripts/render_msd_phase7_note.py` from committed JSON certificates under `data/msd_triorthogonal/phase7/`; `./verify.sh` re-renders this note via `--check` and fails on any mismatch.

## 1. Certified Phase 7 factories

“Certified” refers strictly to the committed certificates `data/msd_triorthogonal/phase7/qc-msd-*.json`, each independently verified by two algorithmically distinct C11 exact engines compiled with `-std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all`.

| certificate | `(L, r, s)` | symmetry | factory | checks `r_chk` | rows `N` | `γ = ln(n/k)/ln d` enclosure (9dp, outward) | `γ < 0.90` / `γ < 1` | Wills Lemma 4.1 | role |
|---|---|---|---|---:|---:|---|---|---|---|
| `qc-msd-3544-552-8.json` | (11, 4, 0) | `C_11 ⋊ C_10` on `F_2^{10}` (`|G|=110`) | `[[3544,552,8]]` | 77 | 629 | [0.894212810, 0.894212811] | sub-0.90=`True`, `8k − n = 872` | all `m < 44` (crosses `m = 44`) | `flagship_d8_sub090_global_frontier` |
| `qc-msd-3543-553-7.json` | (11, 4, 1) | `C_11 ⋊ C_10` on `F_2^{10}` (`|G|=110`) | `[[3543,553,7]]` | 76 | 629 | [0.954499931, 0.954499932] | sub-0.90=`False`, `7k − n = 328` | all `m ≥ 3` | `symmetric_d7_sublinear_and_d8_algebraic_control` |

**Headline sub-0.90 `d = 8` frontier (`L = 11, r = 4, s = 0`, hyperplane `C_11 ⋊ C_10`).** `[[3544,552,8]]` achieves `γ ∈ [0.894212810, 0.894212811] < 0.9000` (exact integer margin `8 · 552 − 3,544 = 872 > 0`), improving strictly on: (i) Phase 6 `[[3589,507,8]]` (`γ ∈ [0.941174756, 0.941174757]`) with 45 fewer physical qubits and 45 more output magic states; (ii) the global `magic-state-factory-repo` (`7f738166`) `d = 8` minimum `[[1893,155,8]]` (`γ ∈ [1.203444763, 1.203444764]`) by `−0.3092` (`−25.7%`); and (iii) every admissible `d = 8` Wills Lemma 4.1 (`arXiv:2608.24000v1`) factory for all `m < 44` (first crossing at `m = 44`, `n = 15,206,755,933,392` qubits, over `4.29e+09×` larger). Both independent C11 engines directly verify the order-110 hyperplane `C_11 ⋊ C_10` automorphism (generated group order `|G| = 110`, max kept orbit `110`) on the reconstructed `G_0_kept` and `[G_1_kept; G_0_kept]` row spaces, exhaustively prove `w_1 = … = w_7 = 0` across all 51 kept orbits, exhaustively verify all `C(629, 3) = 41,278,754` kept-column triple moments (`0` violations), and verify an identical explicit weight-8 harmful witness.

**Algebraic `s = 1` lower-distance control (`[[3543,553,7]]`).** Doubly-puncturing the fixed point `Q = {0}` of the same hyperplane design preserves the matrix-verified `C_11 ⋊ C_10` symmetry and `w_1 = … = w_6 = 0` (`d_Z = 7`, `γ ∈ [0.954499931, 0.954499932] < 1.0000`) while algebraically dropping distance `8 → 7` (`w7_harmful = 1,774` caught identically by both engines).

## 2. Exact integer comparison with the pinned frontier and Wills (arXiv:2608.24000v1)

*Evidence class: confirmed.* Every comparison below uses exact integer cross-multiplication `n · k′ < n′ · k` against `magic-state-factory-repo` (`7f738166`), `arXiv:2610.06535v1` Table V, Phase 6 `[[3589,507,8]]`, and `arXiv:2608.24000v1` Lemma 4.1 & Example 3.8.

| factory | `d` | population / baseline | reference | reference `γ` (9dp) | exact integer test `n·k′ < n′·k` | rows at or below |
|---|---:|---|---|---|---|---:|
| `[[3544,552,8]]` | 8 | (a) catalogue (19 exact d=8) | `[[1893,155,8]]` | [1.203444763, 1.203444764] | 549,320 < 1,044,936: True | 0 |
| `[[3544,552,8]]` | 8 | (b) arXiv:2610.06535v1 TABLE V (1 exact d=8) | `[[742,36,8]]` | [1.455116791, 1.455116792] | 127,584 < 409,584: True | 0 |
| `[[3544,552,8]]` | 8 | Phase 6 sub-linear `d = 8` frontier | `[[3589,507,8]]` | [0.941174756, 0.941174757] | 1,796,808 < 1,981,128: True | 0 |
| `[[3544,552,8]]` | 8 | Wills Lemma 4.1 best beaten (`m < 44`, `m = 42`) | `[[3,812,326,490,748,585,720,020,356,8]]` | [0.900796188, 0.900796189] | 2,075,791,752,141,664 < 2,104,404,222,892,896: True | 0 |
| `[[3544,552,8]]` | 8 | Wills Lemma 4.1 first crossing (`m = 44`) | `[[15,206,755,933,392,2,385,430,111,024,8]]` | [0.890797030, 0.890797031] | Wills ≤ factory: True | — |
| `[[3544,552,8]]` | 8 | Hastings–Haah Example 3.8 (all `m ≥ 3`, min `m = 19`) | `[[507,624,16,664,8]]` | [1.642984539, 1.642984544] | 59,057,216 < 280,208,448: True | 0 |
| `[[3543,553,7]]` | 7 | (a) catalogue (44 exact d=7) | `[[1842,206,7]]` | [1.125813054, 1.125813055] | 729,858 < 1,018,626: True | 0 |
| `[[3543,553,7]]` | 7 | (b) arXiv:2610.06535v1 TABLE V (1 exact d=7) | `[[127,1,7]]` | [2.486880257, 2.489971586] | 3,543 < 70,231: True | 0 |
| `[[3543,553,7]]` | 7 | Wills Lemma 4.1 (all `m ≥ 3`, global min `m = 14`) | `[[15,291,1,093,7]]` | [1.355837633, 1.355837634] | 3,872,499 < 8,455,923: True | 0 |
| `[[3543,553,7]]` | 7 | Hastings–Haah Example 3.8 (all `m ≥ 3`, min `m = 16`) | `[[63,019,2,517,7]]` | [1.654942060, 1.654942061] | 8,917,731 < 34,849,507: True | 0 |

## 3. Independent dual-engine exact verification details

- `[[3544,552,8]]` (`qc-msd-3544-552-8.json`, design SHA-256 `64ce2149e55829fe…`, `(L, r, s) = (11, 4, 0)`, `p0_orbs = [0, 9, 11, 14]`, `p1_orbs = [0, 5, 6, 11, 12]`, `h0_mask = 12`, `h1_mask = 10`, matrix-verified hyperplane `C_11 ⋊ C_10` `|G| = 110`, max kept orbit `110`, `51` kept orbits): Lemma 1 exact (`2r + 2 = 10 < L = 11`); direct kept-column moments: `0` single violations (629 rows), `0` pair violations (197,506 pairs), `0` triple violations (41,278,754 triples, 100% exhaustive=`True`, `1.221s`); Engine 1 (`msd_phase7_verify_mitm`): `w1=…=w6=0`, `w7_harmful=0`, raw-verified weight-8 witness `[1771, 1783, 1882, 1886, 2122, 353, 2223, 2227]` (label weight `8`), total `538.624s`; Engine 2 (`msd_phase7_verify_hash`): `w1=…=w6=0`, `w7_harmful=0`, identical raw-verified weight-8 witness `[1771, 1783, 1882, 1886, 2122, 353, 2223, 2227]` (label weight `8`), total `563.633s`.
- `[[3543,553,7]]` (`qc-msd-3543-553-7.json`, design SHA-256 `c96c8f81e38bd2db…`, `(L, r, s) = (11, 4, 1)`, `p0_orbs = [0, 9, 11, 14]`, `p1_orbs = [0, 5, 6, 11, 12]`, `h0_mask = 12`, `h1_mask = 10`, matrix-verified hyperplane `C_11 ⋊ C_10` `|G| = 110`, max kept orbit `110`, `50` kept orbits): Lemma 1 exact (`2r + 2 = 10 < L = 11`); direct kept-column moments: `0` single violations (629 rows), `0` pair violations (197,506 pairs), `0` triple violations (41,278,754 triples, 100% exhaustive=`True`, `1.221s`); Engine 1 (`msd_phase7_verify_mitm`): `w1=…=w6=0`, `w7_harmful=1,774`, raw-verified weight-7 witness `[1782, 1881, 1885, 2121, 353, 2222, 2226]` (label weight `9`), total `533.965s`; Engine 2 (`msd_phase7_verify_hash`): `w1=…=w6=0`, `w7_harmful=1,774`, identical raw-verified weight-7 witness `[1782, 1881, 1885, 2121, 353, 2222, 2226]` (label weight `9`), total `574.154s`.

## 4. Cross-phase regression and negative controls

- **Phase 6 `[[3589,507,8]]` full exact regression (design SHA-256 `31e05b26bd8a19f6…`, matches Phase 6 branch pin `True`):** Both Phase 7 engines independently matrix-verified `C_23 ⋊ C_11` (`aut_field_bits=11`, `|G|=253`, max kept orbit `253`, `17` kept orbits), confirmed `w1=…=w7=0`, 100% exhaustive `C(629,3)=41,278,754` moments, and identical weight-8 witness (Engine 1 `355.573s`, Engine 2 `291.256s`).
- **Algebraic `s = 1` rejection of `d_Z ≥ 8` (`[[3543,553,7]]`, design SHA-256 `c96c8f81e38bd2db…`):** Doubly-puncturing `Q = {0}` preserves `w1=…=w6=0` (`d_Z = 7`) while creating weight-7 faults `F \ {0}`; both engines rejected `d_Z ≥ 8` with identical `w7_harmful = 1,774`.
- **Injected syndrome tamper `--tamper-w4` on `[[3544,552,8]]`:** Both engines rejected `d_Z ≥ 5` (Engine 1 `w4_harmful = 1`, Engine 2 `w4_harmful = 1`).
- **Injected syndrome tamper `--tamper-w7` on `[[3544,552,8]]`:** Both engines rejected `d_Z ≥ 8` (Engine 1 `w7_harmful = 20`, Engine 2 `w7_harmful = 20`).

## 5. Structural findings, obstructions, and Track 2 (`d = 9..16`) baselines

- **Hyperplane check-rank obstruction (solved in Phase 7):** At L=11, r=4 with hyperplane C_11 : C_10 symmetry (|G|=110), B = RM(2, 11) restricts to RM(2, 10) of dimension 56 on each hyperplane x_10 in {0, 1}. Filling either hyperplane to full RM(4, 10) rank 386 leaves 0 extra A_0 checks on that hyperplane (C(1662, 7) / 2^56 ~ 97 expected w7 faults), whereas low-overlap balanced splits (|P_0|=221, |P_1|=331, overlap=56, both spanning RM(3, 10) of dim 176) keep all 11+ A_0 checks active on both hyperplanes (hyper_chk = 66 >= log2 C(1827, 7) = 63.6), achieving exact d_Z = 8 at [[3544, 552, 8]] (gamma = 0.8942 < 0.90).
- **`C_89` representation obstruction on `GF(2^11)*`:** Over GF(2^11)*, C_89 (order 89, 23 orbits of size 89 plus {0}) has GF(2)[C_89] = 1 (+) 8*(11-dim), forcing rank deficiency whenever >= 2 orbits of size 89 are combined in RM(4, 11).
- **Track 1 `L = 13, r = 5` exact verification complexity:** At L=13, r=5, B=RM(2,13) (dim A=2380, N_parent=16384, n~14004, target gamma(d=8)~0.852), exact w7 MITM requires enumerating C(14004, 3) = 4.58e11 triples (~60x larger than L=11), exceeding single-machine 4-thread exact certification budgets.
- **Track 2 (`d ≥ 9`) feasibility & obstruction findings:** Two Track 2 families were evaluated: (i) punctured single RM(3, 10) (N=1024, dim=176, 3*3<10) under C_11 : C_10 orbits of size >= 55 always hits an affine 4-flat in >= 8 points, capping d_Z <= 16-8 = 8; (ii) cubic (u|u+v) at L=12, r=4, B=RM(3,12) (N_parent=8192, dim A=794, d(B^perp)=16) admits full-rank GF(2^12)* : C_12 orbit designs (e.g. C_65 : C_12 giving k=651, n=7541, n_base=3445; C_39 : C_12 giving k=703, n=7489, n_base=3393) and an exact two-stage A_0|_{K_base} reduction d_Z >= min(16 - s, d^perp(A_0|_{K_base})), but exact w8 = 0 (d_Z >= 9) MITM still requires C(3393, 4) = 5.51e12 4-tuples per engine.

Pinned `magic-state-factory-repo` (`7f738166`) baselines for `d = 9..16`:

| `d` | catalogue rows (exact / total) | best factory | `d` exact? | `γ` enclosure (9dp) |
|---:|---:|---|---|---|
| 9 | 16 / 16 | `[[4158,280,9]]` (`4158.280.9.a`) | `True` | [1.227912655, 1.227912656] |
| 10 | 11 / 11 | `[[4179,275,10]]` (`4179.275.10.a`) | `True` | [1.181739677, 1.181739678] |
| 11 | 13 / 13 | `[[4200,270,11]]` (`4200.270.11.a`) | `True` | [1.144511137, 1.144511138] |
| 12 | 8 / 8 | `[[4221,265,12]]` (`4221.265.12.a`) | `True` | [1.113964389, 1.113964390] |
| 13 | 9 / 10 | `[[4242,260,13]]` (`4242.260.13.a`) | `True` | [1.088562819, 1.088562820] |
| 14 | 5 / 6 | `[[4263,255,14]]` (`4263.255.14.a`) | `True` | [1.067223830, 1.067223831] |
| 15 | 7 / 8 | `[[4284,250,15]]` (`4284.250.15.a`) | `True` | [1.049161316, 1.049161317] |
| 16 | 2 / 4 | `[[1476,32,16]]` (`1476.32.16.a`) | `True` | [1.381868291, 1.381869333] |

## 6. Limits & trust base

- Both certified Phase 7 factories have **100% exact `d_Z`**: exhaustive exclusion of all fault sets of weight `≤ d_Z - 1` by two algorithmically independent C11 engines (compiled with UBSan `-fsanitize=undefined -fno-sanitize-recover=all`), with fail-closed `pthread_create`/`pthread_join` return-code checks and explicit per-worker completion accounting at every threaded dispatch site, paired with an explicit raw-matrix-verified harmful witness of exact weight `d_Z` (`G_0 e = 0` and `G_1 e ≠ 0`).
- At `L = 11, r = 4`, the `A`-dual minimum distance `d(RM(4, 11)^⊥) = 2^{r+1} = 32` alone does **not** automatically eliminate low-weight Case-B faults for arbitrary puncture sets `P` (for example, extending 31 points of a coordinate 5-flat `H` to a puncture set `P` and puncturing those 31 points on copy 0 restricts `(1_H, 0)` to a weight-1 harmful fault); exhaustive exact distance search therefore remains required for every `L = 11` design.
- Triorthogonality is verified **100% exhaustively on kept columns** across all `629` single moments, all `197,506` pair moments, and **all `C(629, 3) = 41,278,754` triple moments** (`0` violations, zero sampling), in addition to the exact algebraic Lemma 1 proof (`2r + 2 = 10 < 11`).
- The hyperplane `C_11 ⋊ C_10` orbit reduction for `w_6` and `w_7` does NOT trust design metadata: both engines independently verify directly on the reconstructed GF(2) matrices `G_0_kept` and `[G_1_kept; G_0_kept]` that both generators preserve both row spaces identically, compute the true generated permutation group order `aut_group_order` via BFS closure (verifying every orbit size divides `|G|`), and report `max_kept_orbit_size` separately.
- The generator (`scripts/msd_phase7_gen.c`) is not in the verification trust base; both verifiers reconstruct the full factory from scratch solely from the compact design JSON.

## 7. Sources & fresh prior-art pin

- Fresh prior-art pin (`data/msd_triorthogonal/phase7/prior_art_pin.json`, SHA-256 `a1745866c297a94d…`, observed `2026-12-02T22:16:58Z`):
  - `magic-state-factory-repo`: `main` at `7f738166c013444c401f7afde04294f8627afc4e` (matches Phase 2 commit `7f738166…`: `True`).
  - `arXiv:2608.24000` versions: `[v1]`; `arXiv:2610.06535` versions: `[v1]`.
  - INSPIRE forward citations of `arXiv:2608.24000` (recid 3195568): 9 records; pinned `data/msd_triorthogonal/frontier_snapshot.json` SHA-256 `452038ce2438c2591881afed68c1dcadcb2e76a36fd5c64c22b7d4246140d43c`.
  - No post-2026-10-05 public qubit pure-T factory improves on catalogue d=7 [[1842,206,7]] (gamma=1.125813), d=8 [[1893,155,8]] (gamma=1.203445), or d=9..16 catalogue rows (d=9 [[4158,280,9]] gamma=1.227913, d=10 [[4179,275,10]] gamma=1.181740, d=16 [[4305,245,16]] gamma=1.033790).
    (Note: the catalogue entry `[[4305,245,16]]` carries a distance-16 lower bound `d ≥ 16`; the best exact-distance `d = 16` row in Section 5 is `[[1476,32,16]]`.)

## 8. Reproduction

```bash
PYTHONPATH=src python3 scripts/msd_phase7_certify.py --threads 3
PYTHONPATH=src python3 scripts/render_msd_phase7_note.py --check
./verify.sh
```
