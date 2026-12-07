# Exact-Certified Pure-T Magic-State Distillation Frontier (`d = 3..9`, Sub-0.862 `[[14042, 2342, 8]]` & `n ≤ 1000` `[[976, 48, 9]]`)

Compact designs, exact JSON certificates, standalone C11 and Python 3 verifiers, and technical notes for **31 exact-certified binary pure-$T^{\otimes k}$ generalised triorthogonal (CSS) magic-state distillation factories** across **Phases 1–9 & 11** spanning every distance **`d = 3, 4, 5, 6, 7, 8, 9`**:

- **Flagship sub-0.862 `d = 8` milestone (`γ < 0.862`, Phase 11):** **`[[14042, 2342, 8]]`** (quadratic `(u | u+v)` weighted Reed–Muller design `W = {(a, a+b) : a ∈ RM(5, 13), b ∈ RM(2, 13)}` at `(L, r, s) = (13, 5, 0)` with hyperplane `C_13 ⋊ C_12` symmetry of order `|G| = 156`, `r_chk = 130`, `r_D = 38`, `N = 2,472`, certified via streaming **2-Stage `B`-Check Reduction** across all `1,184,899,187` anchored weight-7 base supports and all **`1,136,544,221,056` (`1.137` trillion) candidate weight-`≤ 7` lifts covered** on dual algorithmically independent UBSan-hardened C11 engines + **100% exhaustive `C(2,472, 3) = 2,514,588,440` kept-column triple moments**), proving exact integer margin `8 · 2,342 − 14,042 = 4,694 > 0` and outward-rounded overhead exponent **`γ = ln(14042/2342)/ln(8) ∈ [0.861311817, 0.861311818] < 0.8620`** (exact integer thresholds `γ < 87/100`, `< 173/200`, `< 431/500`, `< 603/700` all `True`). Strictly improves on Phase 9's `[[14055, 2329, 8]]` by **`+13` logical magic states and `−13` physical qubits** (`14,042 · 2,329 = 32,703,818 < 14,055 · 2,342 = 32,916,810`), every exact `d = 8` row in the pinned live catalogue (`magic-state-factory-repo @ 7f738166`) by **`−0.3421` (`−28.4%`)**, TABLE V (`[[742, 36, 8]]`), and every admissible `d = 8` member of Wills (`arXiv:2608.24000v1`) Lemma 4.1 for all **`m < 52`** (first crossing `m = 52`, `3.855` quadrillion qubits).
- **Sub-0.865 `d = 8` milestone (`γ < 0.865`, Phase 9):** **`[[14055, 2329, 8]]`** (quadratic `(u | u+v)` weighted Reed–Muller design `W = {(a, a+b) : a ∈ RM(5, 13), b ∈ RM(2, 13)}` at `(L, r, s) = (13, 5, 0)` with hyperplane `C_13 ⋊ C_12` symmetry of order `|G| = 156`, `r_chk = 143`, `N = 2,472`, certified via the **2-Stage `B`-Check Reduction** across all `2, 379, 154,021` canonical weight-`5, 6, 7` base words and all **`250,256,384` weight-`≤ 7` lifts** on dual algorithmically independent UBSan-hardened C11 engines + **100% exhaustive `C(2,472, 3) = 2,514,588,440` kept-column triple moments**), proving exact integer margin `8 · 2,329 − 14,055 = 4,577 > 0` and outward-rounded overhead exponent **`γ = ln(14055/2329)/ln(8) ∈ [0.864433636, 0.864433637] < 0.8650`** (exact integer thresholds `γ < 87/100`, `< 217/250`, `< 173/200` all `True`). It strictly beats:
  - every exact `d = 8` row in the pinned live catalogue (`magic-state-factory-repo @ 7f738166`, best `[[1893, 155, 8]]`, `γ ∈ [1.203444763, 1.203444764]`, `14,055 · 155 = 2,178,525 < 1,893 · 2,329 = 4,408,797`) by **`−0.3390` (`−28.2%`)** and TABLE V (`[[742, 36, 8]]`, `505,980 < 1,728,118`);
  - Phase 8 sub-0.88 **`[[14094, 2290, 8]]`** (`γ ∈ [0.873887205, 0.873887206]`, `14,055 · 2,290 = 32,185,950 < 14,094 · 2,329 = 32,824,926`), Phase 7 sub-0.90 **`[[3544, 552, 8]]`** (`7,758,360 < 8,253,976`), and Phase 6 `[[3589, 507, 8]]` (`7,125,885 < 8,358,781`);
  - every admissible `d = 8` member of Wills (`arXiv:2608.24000v1`) Lemma 4.1 for all **`m < 52`** (best beaten: `m = 50`, `965.974` trillion qubits, `γ ∈ [0.864858795, 0.864858796]`; exact first crossing at **`m = 52`**, `n = 3,855,250,900,403,824` physical qubits — **3.855 quadrillion qubits**, over `2.74 × 10^{11}×` larger).
- **Sub-0.88 `d = 8` milestone (`γ < 0.88`, Phase 8):** **`[[14094, 2290, 8]]`** (quadratic `(u | u+v)` weighted Reed–Muller design `W = {(a, a+b) : a ∈ RM(5, 13), b ∈ RM(2, 13)}` at `(L, r, s) = (13, 5, 0)` with hyperplane `C_13 ⋊ C_12` symmetry of order `|G| = 156`, certified via the **Base-Code Reduction Lemma** on the 5,902-column, 90-check base code `D` and **100% exhaustive `C(2,472, 3) = 2,514,588,440` kept-column triple moments**), proving exact integer margin `8 · 2,290 − 14,094 = 4,226 > 0` and outward-rounded overhead exponent **`γ = ln(14094/2290)/ln(8) ∈ [0.873887205, 0.873887206] < 0.8800`**. It beats every exact `d = 8` catalogue row by `−0.3296` (`−27.4%`), Phase 7 `[[3544, 552, 8]]`, Phase 6 `[[3589, 507, 8]]`, and every Wills Lemma 4.1 `d = 8` member for all **`m < 48`** (exact first crossing at **`m = 48`**, `242.064` trillion qubits).
- **Compact `n ≤ 1000` exact `d = 9` frontier record (Phase 8):** **`[[976, 48, 9]]`** (punctured `RM(3, 10)` on 48 points, `r_chk = 128`, `N = 176`, direct unreduced exhaustive search over all `C(976, 4) = 37,576,384,300` 4-sets up to weight 8 + **100% exhaustive `C(176, 3) = 893,200` triple moments**), outward-rounded exponent **`γ ∈ [1.370939323, 1.370939324]`**. Strictly beats all 13 exact `d = 9` catalogue rows with `n ≤ 1000` and TABLE V (best `[[756, 32, 9]]`, `γ ∈ [1.439227244, 1.439227245]`, `976 · 32 = 31,232 < 756 · 48 = 36,288`). *Scope note:* claimed strictly for **`n ≤ 1000`**; at larger blocklengths the pinned catalogue contains two lower-`γ` exact `d = 9` rows (`[[1836, 96, 9]]`, `γ ∈ [1.343056331, 1.343056332]`, and `[[4158, 280, 9]]`, `γ ∈ [1.227912655, 1.227912656]`).
- **Sub-0.90 `d = 8` & sub-linear `d = 7, 8` sweep (Phases 6 & 7):**
  - **`[[3544, 552, 8]]`** (Phase 7, `(11, 4, 0)`, hyperplane `C_11 ⋊ C_10` `|G| = 110`, **`γ ∈ [0.894212810, 0.894212811] < 0.9000`**, `8k − n = 872`, beats Wills Lemma 4.1 for all `m < 44`, first crossing at `m = 44` / `15.207` trillion qubits).
  - **`[[3533, 563, 7]]`** (`(11, 4, 1)`, unreduced, **`γ ∈ [0.943837525, 0.943837526] < 1.0`**, `7k − n = 408`) beats all 44 live catalogue exact `d = 7` rows (best `[[1842, 206, 7]]`, `γ ∈ [1.125813054, 1.125813055]`) by `−0.1820` (`−16.2%`) and every Wills Lemma 4.1 `d = 7` member for all `m ≥ 3` (zero finite crossing), with 100% unreduced exhaustive `w_1 = … = w_6 = 0`.
  - **`[[3543, 553, 7]]`** (`(11, 4, 1)`, hyperplane `C_11 ⋊ C_10`, `γ ∈ [0.954499931, 0.954499932] < 1.0`, `7k − n = 328`), **`[[3589, 507, 8]]`** (`C_23 ⋊ C_11`, `γ ∈ [0.941174756, 0.941174757]`, `8k − n = 467`, beats Lemma 4.1 for all `m < 36`), **`[[3590, 506, 8]]`** (`C_23 ⋊ C_11`, `γ ∈ [0.942258184, 0.942258185]`, `8k − n = 458`), and **`[[3588, 508, 7]]`** (`C_23 ⋊ C_11`, `γ ∈ [1.004603823, 1.004603824]`).
- **Global `d = 5` & sub-linear `d = 6` records (Phase 5):**
  - **`[[14002, 2382, 6]]`** (`(13, 5, 2)`, **`γ ∈ [0.988558864, 0.988558865] < 1.0`**, `6k − n = 290`) beats all 56 live catalogue exact `d = 6` rows (best `[[1715, 287, 6]]`, `γ ∈ [0.997726633, 0.997726634]`) and every Wills Lemma 4.1 `d = 6` member for all `m ≥ 3`.
  - **`[[55584, 9952, 5]]`** (`(15, 6, 3)`, **`γ ∈ [1.068771799, 1.068771800]`**) and **`[[14001, 2383, 5]]`** (`(13, 5, 3)`, `γ ∈ [1.100240365, 1.100240366]`) beat all 115 live catalogue exact `d = 5` rows (best `[[879, 145, 5]]`, `γ ∈ [1.119677336, 1.119677337]`) and every Wills Lemma 4.1 `d = 5` member for all `m ≥ 3`, accompanied by compact exact controls **`[[3532, 564, 6]]`** (`γ ∈ [1.023890394, 1.023890395]`) and **`[[3531, 565, 5]]`** (`γ ∈ [1.138602893, 1.138602894]`).
- **Sub-linear `d = 4` milestone (Phases 2 & 3):** **`[[104769, 26303, 4]]`** (`(16, 7)`, `4k − n = 443`, **`γ ∈ [0.996956320, 0.996956321] < 1.0`**) beats every Wills Lemma 4.1 `d = 4` member up to `m ≤ 146` (`n < 2^{146}`), reaching `γ < 1` roughly 38 orders of magnitude smaller in blocklength than the first sub-linear Lemma 4.1 `d = 4` member (`m = 143`, `n > 2^{142}`).
- **Global `d = 3` Pareto dominance & frontier (Phases 1 & 4):** **`[[3119, 977, 3]]`** strictly Pareto-dominates the live catalogue `#1` `d = 3` factory (`[[3122, 974, 3]]`, `−3` physical, `+3` logical), **`[[2351, 721, 3]]`** strictly Pareto-dominates `[[2360, 712, 3]]` (`−9` physical, `+9` logical), and **`[[24656, 8112, 3]]`** reaches **`γ ∈ [1.011890949, 1.011890950]`**.

Every single factory is reconstructed deterministically from a compact JSON design file and certified with **exact integer arithmetic only** (zero floats, zero Monte Carlo, zero probabilistic distance estimators): exact `GF(2)` ranks, exact triorthogonality (Lemma 1 + exact `G_1|_Π = I_k`, `G_0|_Π = 0` puncturing identity + direct kept-column moment verification, including **100% exhaustive `C(2,472, 3) = 2,514,588,440` triple moments** on both `[[14055, 2329, 8]]` and `[[14094, 2290, 8]]`, **`C(176, 3) = 893,200`** on `[[976, 48, 9]]`, and **`C(629, 3) = 41,278,754`** on all Phase 6 & 7 factories), exhaustive exclusion of every weight-`< d` accepted fault set by dual algorithmically independent UBSan-hardened C11 verifiers (using verified matrix-level automorphisms, the exact Base-Code Reduction Lemma for `[[14094, 2290, 8]]`, and the exact **2-Stage `B`-Check Reduction** testing all `250,256,384` weight-`≤ 7` lifts for `[[14055, 2329, 8]]`), and explicit weight-`d` accepted harmful witnesses checked directly at the raw matrix level.

---

## Certified Pure-`T` Frontier Tables

Outward-rounded 9-decimal enclosures of `γ = ln(n/k)/ln(d)` are computed from exact rational logarithm bounds (`qc_lab.msd_uuv.gamma_interval`). Every same-distance comparison uses the exact integer inequality `n · k' < n' · k`.

### Distances `d = 7, 8, 9` — Quadratic `(u | u+v)` Weighted RM & Punctured RM Designs (Phases 6–9 & 11)

| Phase | Factory `[[n, k, d]]` | Parent / `(L, r, s)` | Symmetry / Mode | Checks `r_chk` | Rows `N` | `γ` Enclosure (9 dp, outward) | Margin (`d·k − n`) / Scope | Wills Lemma 4.1 Beaten | Design / Certificate |
|---|---|---|---|---:|---:|---|---|---|---|
| **Phase 11** | **`[[14042, 2342, 8]]`** | `(u\|u+v)`, `(13, 5, 0)` | `C_13 ⋊ C_12` (`\|G\|=156`) / `two-stage` | 130 | 2,472 | **`[0.861311817, 0.861311818]`** | **Sub-0.862 (`8k − n = 4,694`)** | **`m < 52`** (crosses `m = 52`, `3.855Q`) | [`uuv_rm2_l13_r5_hyper12_c156_s0_14042_2342.json`](data/msd_triorthogonal/phase11/designs/uuv_rm2_l13_r5_hyper12_c156_s0_14042_2342.json) / [`qc-msd-14042-2342-8.json`](data/msd_triorthogonal/phase11/qc-msd-14042-2342-8.json) |
| **Phase 9** | **`[[14055, 2329, 8]]`** | `(u\|u+v)`, `(13, 5, 0)` | `C_13 ⋊ C_12` (`\|G\|=156`) / `two-stage` | 143 | 2,472 | **`[0.864433636, 0.864433637]`** | **Sub-0.865 (`8k − n = 4,577`)** | **`m < 52`** (crosses `m = 52`, `3.855Q`) | [`uuv_rm2_l13_r5_hyper12_c156_s0_14055_2329.json`](data/msd_triorthogonal/phase9/designs/uuv_rm2_l13_r5_hyper12_c156_s0_14055_2329.json) / [`qc-msd-14055-2329-8.json`](data/msd_triorthogonal/phase9/qc-msd-14055-2329-8.json) |
| **Phase 8** | **`[[14094, 2290, 8]]`** | `(u\|u+v)`, `(13, 5, 0)` | `C_13 ⋊ C_12` (`\|G\|=156`) / `base` | 182 | 2,472 | **`[0.873887205, 0.873887206]`** | **Sub-0.88 (`8k − n = 4,226`)** | **`m < 48`** (crosses `m = 48`, `242.064T`) | [`uuv_rm2_l13_r5_hyper12_c156_s0_14094_2290.json`](data/msd_triorthogonal/phase8/designs/uuv_rm2_l13_r5_hyper12_c156_s0_14094_2290.json) / [`qc-msd-14094-2290-8.json`](data/msd_triorthogonal/phase8/qc-msd-14094-2290-8.json) |
| **Phase 8** | **`[[976, 48, 9]]`** | `RM(3, 10)` punctured | None / `direct` | 128 | 176 | **`[1.370939323, 1.370939324]`** | **`n ≤ 1000` exact `d = 9` record** (`9k − n = −544`) | `0` members with `n ≤ 1000, d ≥ 9` | [`punctured_rm3_l10_cap7_976_48.json`](data/msd_triorthogonal/phase8/designs/punctured_rm3_l10_cap7_976_48.json) / [`qc-msd-976-48-9.json`](data/msd_triorthogonal/phase8/qc-msd-976-48-9.json) |
| Phase 7 | **`[[3544, 552, 8]]`** | `(u\|u+v)`, `(11, 4, 0)` | `C_11 ⋊ C_10` (`\|G\|=110`) / `direct` | 77 | 629 | **`[0.894212810, 0.894212811]`** | **Sub-0.90 (`8k − n = 872`)** | **`m < 44`** (crosses `m = 44`, `15.207T`) | [`uuv_rm2_l11_r4_hyper10_c110_s0_3544_552.json`](data/msd_triorthogonal/phase7/designs/uuv_rm2_l11_r4_hyper10_c110_s0_3544_552.json) / [`qc-msd-3544-552-8.json`](data/msd_triorthogonal/phase7/qc-msd-3544-552-8.json) |
| Phase 6 | **`[[3589, 507, 8]]`** | `(u\|u+v)`, `(11, 4, 0)` | `C_23 ⋊ C_11` (`\|G\|=253`) / `direct` | 122 | 629 | `[0.941174756, 0.941174757]` | Sub-linear (`8k − n = 467`) | `m < 36` (crosses `m = 36`, `60.137B`) | [`uuv_rm2_l11_r4_c253_s0_3589_507.json`](data/msd_triorthogonal/phase6/designs/uuv_rm2_l11_r4_c253_s0_3589_507.json) / [`qc-msd-3589-507-8.json`](data/msd_triorthogonal/phase6/qc-msd-3589-507-8.json) |
| Phase 6 | **`[[3590, 506, 8]]`** | `(u\|u+v)`, `(11, 4, 0)` | `C_23 ⋊ C_11` (`\|G\|=253`) / `direct` | 123 | 629 | `[0.942258184, 0.942258185]` | Sub-linear (`8k − n = 458`) | `m < 36` (crosses `m = 36`, `60.137B`) | [`uuv_rm2_l11_r4_c253_s0_3590_506.json`](data/msd_triorthogonal/phase6/designs/uuv_rm2_l11_r4_c253_s0_3590_506.json) / [`qc-msd-3590-506-8.json`](data/msd_triorthogonal/phase6/qc-msd-3590-506-8.json) |
| Phase 6 | **`[[3533, 563, 7]]`** | `(u\|u+v)`, `(11, 4, 1)` | None / `direct` | 66 | 629 | **`[0.943837525, 0.943837526]`** | **Sub-linear (`7k − n = 408`)** | **All `m ≥ 3`** (no crossing) | [`uuv_rm2_l11_r4_s1_3533_563.json`](data/msd_triorthogonal/phase6/designs/uuv_rm2_l11_r4_s1_3533_563.json) / [`qc-msd-3533-563-7.json`](data/msd_triorthogonal/phase6/qc-msd-3533-563-7.json) |
| Phase 7 | **`[[3543, 553, 7]]`** | `(u\|u+v)`, `(11, 4, 1)` | `C_11 ⋊ C_10` (`\|G\|=110`) / `direct` | 76 | 629 | `[0.954499931, 0.954499932]` | Sub-linear (`7k − n = 328`) | All `m ≥ 3` (no crossing) | [`uuv_rm2_l11_r4_hyper10_c110_s1_3543_553.json`](data/msd_triorthogonal/phase7/designs/uuv_rm2_l11_r4_hyper10_c110_s1_3543_553.json) / [`qc-msd-3543-553-7.json`](data/msd_triorthogonal/phase7/qc-msd-3543-553-7.json) |
| Phase 6 | `[[3588, 508, 7]]` | `(u\|u+v)`, `(11, 4, 1)` | `C_23 ⋊ C_11` (`\|G\|=253`) / `direct` | 121 | 629 | `[1.004603823, 1.004603824]` | No (`n − 7k = 32`) | All `m ≥ 3` (no crossing) | [`uuv_rm2_l11_r4_c253_s1_3588_508.json`](data/msd_triorthogonal/phase6/designs/uuv_rm2_l11_r4_c253_s1_3588_508.json) / [`qc-msd-3588-508-7.json`](data/msd_triorthogonal/phase6/qc-msd-3588-508-7.json) |

#### 2-Stage `B`-Check Reduction (Phase 9, `[[14055, 2329, 8]]`)

When pushing `|P|` past the Phase 8 threshold (`2,290 → 2,329` punctures on the same `W = {(a, a + b) : a ∈ RM(5, 13), b ∈ RM(2, 13)}` parent), the 5,863-column, 51-check base code `D` develops words of weight 5, 6, and 7 (`d(D) = 5`), so the Phase 8 Base-Code Reduction alone yields only `d_Z ≥ 5`. Extending any kept-column vector `e` by zero to `Π` defines its fold `u = (e_0 + e_1)|_K`, copy-1 base support `C_1 ⊆ supp(u)`, kept-puncture support `S_P ⊆ P`, and double-copy base support `S_K ⊆ K \ supp(u)` with `wt(e) = wt(u) + |S_P| + 2|S_K|`. Under **(H1)** `rank(A|_P) = |P|` and **(H2)** zero double punctures, every `u ∈ D` lifts uniquely to `ũ ∈ A^⊥`, and **`G_0 e = 0` holds if and only if `u ∈ D` and `τ(u) = β(C_1 ∪ S_P ∪ S_K)`**, where `β` evaluates a basis of `B` and `τ(u) = β(supp(ũ) ∩ P_1)` depends explicitly on the copy-bit assignment `h`. Consequently, for any `t < d(B^⊥) = 8`, no nonzero `e` of weight `≤ t` satisfies `G_0 e = 0` iff no weight-`≤ t` lift of any canonical nonzero word of `D` (up to the verified `C_13 ⋊ C_12` symmetry preserving `P` and `h`) satisfies `G_0 e = 0`. For `[[14055, 2329, 8]]`, both UBSan C11 engines independently verify `(H1)` (`rank = 2,329`), `(H2)` (`0` double punctures), all 51 folded checks in `row(G_0)`, slack-column injectivity (`rank = 92 = dim(RM(2, 13))`), `d(RM(2, 13)^⊥) = 8`, enumerate all canonical base words of weight `≤ 7` (`w_1 = … = w_4 = 0`, `w_5 = 2`, `w_6 = 379`, `w_7 = 154,021` across `C(5,863, 3) = 33,572,693,011` triples), test all **`250,256,384` weight-`≤ 7` lifts** (`174,025,216` from `w = 5`, `56,516,480` from `w = 6`, `19,714,688` from `w = 7`) directly against `G_0 e = 0` (`0` survivors), check all **`C(2,472, 3) = 2,514,588,440` kept-column triple moments** (`0` violations), and confirm the weight-8 accepted harmful witness on the raw factory matrices (see [`docs/msd_triorthogonal_phase9_note.md`](docs/msd_triorthogonal_phase9_note.md), Sections 2 & 4). Two un-tampered control designs on the exact same `P` with alternate copy bits (`control_copy0_14055_2329.json` and `control_fixed_points_14055_2329.json`) both drop to `d_Z = 5`, confirming that distance 8 relies directly on the `B`-check lift cancellations induced by `h`.

#### Base-Code Reduction Lemma (Phase 8, `[[14094, 2290, 8]]`)

For any linear codes `A, B ⊆ F_2^{2^L}` and parent `W = {(a, a + b) : a ∈ A, b ∈ B}` punctured once on each point of `P` (at copy `h(x) ∈ {0, 1}`), define `K = F_2^L \ P`, `A_0 = {a ∈ A : a|_P = 0}`, and the base code `D = {y ∈ F_2^K : ⟨a, y⟩ = 0 ∀ a ∈ A_0}`. Under **(H1)** `rank(A|_P) = |P|` and **(H2)** zero double punctures, every nonzero accepted fault `e` (`G_0 e = 0`) satisfies **`wt(e) ≥ min(d(B^⊥), d(D))`** regardless of the copy bits `h`, with upper bound `d_Z ≤ d(B^⊥)` whenever `P` contains a minimum-weight word of `B^⊥`. For `[[14094, 2290, 8]]` (`A = RM(5, 13)`, `B = RM(2, 13)`, `|P| = 2,290`), both C11 engines independently verify `(H1)` (`rank = 2,290`), `(H2)` (`0` double punctures), all 90 folded base checks in `row(G_0)`, `d(RM(2, 13)^⊥) = 8` (169 affine generators, orbit chain `[8192, 8191, 8190, 8188]`, 33,525,767 lookups), `w_1 = … = w_7 = 0` on the 5,902-column, 90-check base code `D` (`C(5,902, 3) = 34,247,240,300` triples, `341,944,565,664` `w = 7` queries), and the explicit weight-8 accepted harmful witness on the 14,094-column factory (see [`docs/msd_triorthogonal_phase8_note.md`](docs/msd_triorthogonal_phase8_note.md), Section 2).

### Distances `d = 5, 6` — Quadratic `(u | u+v)` Weighted Reed–Muller Designs (Phase 5)

| Phase | Factory `[[n, k, d]]` | `(L, r, s)` | Checks `r_chk` | Rows `N` | `γ` Enclosure (9 dp, outward) | `γ < 1` (`n < d·k`) | Wills Lemma 4.1 Beaten | Design / Certificate |
|---|---|---|---:|---:|---|---|---|---|
| Phase 5 | **`[[14002, 2382, 6]]`** | `(13, 5, 2)` | 90 | 2,472 | **`[0.988558864, 0.988558865]`** | **Yes (`6k − n = 290`)** | **All `m ≥ 3`** (no crossing) | [`uuv_rm2_l13_r5_s2_14002_2382.json`](data/msd_triorthogonal/phase5/designs/uuv_rm2_l13_r5_s2_14002_2382.json) / [`qc-msd-14002-2382-6.json`](data/msd_triorthogonal/phase5/qc-msd-14002-2382-6.json) |
| Phase 5 | `[[3532, 564, 6]]` | `(11, 4, 2)` | 65 | 629 | `[1.023890394, 1.023890395]` | No (`n − 6k = 148`) | All `m ≥ 3` (no crossing) | [`uuv_rm2_l11_r4_s2_3532_564.json`](data/msd_triorthogonal/phase5/designs/uuv_rm2_l11_r4_s2_3532_564.json) / [`qc-msd-3532-564-6.json`](data/msd_triorthogonal/phase5/qc-msd-3532-564-6.json) |
| Phase 5 | **`[[55584, 9952, 5]]`** | `(15, 6, 3)` | 118 | 10,070 | **`[1.068771799, 1.068771800]`** | No (`n − 5k = 5,824`) | **All `m ≥ 3`** (no crossing) | [`uuv_rm2_l15_r6_s3_55584_9952.json`](data/msd_triorthogonal/phase5/designs/uuv_rm2_l15_r6_s3_55584_9952.json) / [`qc-msd-55584-9952-5.json`](data/msd_triorthogonal/phase5/qc-msd-55584-9952-5.json) |
| Phase 5 | **`[[14001, 2383, 5]]`** | `(13, 5, 3)` | 89 | 2,472 | `[1.100240365, 1.100240366]` | No (`n − 5k = 2,086`) | All `m ≥ 3` (no crossing) | [`uuv_rm2_l13_r5_s3_14001_2383.json`](data/msd_triorthogonal/phase5/designs/uuv_rm2_l13_r5_s3_14001_2383.json) / [`qc-msd-14001-2383-5.json`](data/msd_triorthogonal/phase5/qc-msd-14001-2383-5.json) |
| Phase 5 | `[[3531, 565, 5]]` | `(11, 4, 3)` | 64 | 629 | `[1.138602893, 1.138602894]` | No (`n − 5k = 706`) | All `m ≥ 3` (no crossing) | [`uuv_rm2_l11_r4_s3_3531_565.json`](data/msd_triorthogonal/phase5/designs/uuv_rm2_l11_r4_s3_3531_565.json) / [`qc-msd-3531-565-5.json`](data/msd_triorthogonal/phase5/qc-msd-3531-565-5.json) |

### Distance `d = 4` — One-Copy Linear `(u | u+v)` Weighted Reed–Muller Designs (Phases 2 & 3)

| Phase | Factory `[[n, k, d]]` | `(L, r)` | Checks `r_chk` | Rows `N` | `γ` Enclosure (9 dp, outward) | `γ < 1` (`n < 4k`) | Exact `A_4` | Wills Lemma 4.1 Beaten | Design / Certificate |
|---|---|---|---:|---:|---|---|---:|---|---|
| Phase 3 | **`[[104769, 26303, 4]]`** | `(16, 7)` | 47 | 26,350 | **`[0.996956320, 0.996956321]`** | **Yes (`4k − n = 443`)** | — (exact `d_Z = 4`) | **`m ≤ 146`** (`n < 2^{146}`) | [`uuv16_104769_26303.json`](data/msd_triorthogonal/phase3/designs/uuv16_104769_26303.json) / [`qc-msd-104769-26303-4.json`](data/msd_triorthogonal/phase3/qc-msd-104769-26303-4.json) |
| Phase 3 | **`[[26316, 6452, 4]]`** | `(14, 6)` | 39 | 6,491 | `[1.014060937, 1.014060938]` | No | — (exact `d_Z = 4`) | `m ≤ 124` (`n < 2^{124}`) | [`uuv14_26316_6452.json`](data/msd_triorthogonal/phase3/designs/uuv14_26316_6452.json) / [`qc-msd-26316-6452-4.json`](data/msd_triorthogonal/phase3/qc-msd-26316-6452-4.json) |
| Phase 3 | **`[[6625, 1567, 4]]`** | `(12, 5)` | 32 | 1,599 | `[1.039957637, 1.039957638]` | No | `61,158,793` | `m ≤ 102` (`n < 2^{102}`) | [`uuv12_6625_1567.json`](data/msd_triorthogonal/phase3/designs/uuv12_6625_1567.json) / [`qc-msd-6625-1567-4.json`](data/msd_triorthogonal/phase3/qc-msd-6625-1567-4.json) |
| Phase 2 | `[[6626, 1566, 4]]` | `(12, 5)` | 33 | 1,599 | `[1.040526995, 1.040526996]` | No | `60,998,241` | `m ≤ 102` (`n < 2^{102}`) | [`uuv12_6626_1566.json`](data/msd_triorthogonal/designs/uuv12_6626_1566.json) / [`qc-msd-6626-1566-4.json`](data/msd_triorthogonal/qc-msd-6626-1566-4.json) |
| Phase 2 | `[[6630, 1562, 4]]` | `(12, 5)` | 37 | 1,599 | `[1.042807208, 1.042807209]` | No | `60,366,607` | `m ≤ 100` (`n < 2^{100}`) | [`uuv12_6630_1562.json`](data/msd_triorthogonal/designs/uuv12_6630_1562.json) / [`qc-msd-6630-1562-4.json`](data/msd_triorthogonal/qc-msd-6630-1562-4.json) |

### Distance `d = 3` — One-Copy Four-Block Designs (Phases 1 & 4)

| Phase | Factory `[[n, k, d]]` | `L` | Removed 4-Flats | Checks `r` | Rows `N` | Exact `A_3` | `γ` Enclosure (9 dp, outward) | Key Comparison vs. Pinned Frontier | Certificate |
|---|---|---:|---:|---:|---:|---:|---|---|---|
| Phase 1 | **`[[209, 47, 3]]`** | 6 | 0 | 9 | 56 | `2,910` | `[1.358246822, 1.358246823]` | Dominates `[[210, 46, 3]]`; best `d=3` for `n ≤ 260` | [`qc-msd-209-47-3.json`](data/msd_triorthogonal/qc-msd-209-47-3.json) |
| Phase 1 | **`[[359, 89, 3]]`** | 7 | 1 | 10 | 99 | `7,767` | `[1.269497923, 1.269497924]` | Dominates `[[359, 87, 3]]`, `[[360, 88, 3]]`; best any `d` for `n ≤ 404` | [`qc-msd-359-89-3.json`](data/msd_triorthogonal/qc-msd-359-89-3.json) |
| Phase 1 | **`[[407, 105, 3]]`** | 7 | 0 | 10 | 115 | `11,747` | `[1.233240196, 1.233240197]` | Dominates `[[408, 104, 3]]`, `[[407, 101, 3]]`; best `d=3` for `n ≤ 507` | [`qc-msd-407-105-3.json`](data/msd_triorthogonal/qc-msd-407-105-3.json) |
| Phase 1 | **`[[654, 178, 3]]`** | 8 | 3 | 11 | 189 | `25,770` | `[1.184515970, 1.184515971]` | Dominates `[[655, 177, 3]]`; best any `d` for `n ≤ 678` | [`qc-msd-654-178-3.json`](data/msd_triorthogonal/qc-msd-654-178-3.json) |
| Phase 1 | **`[[798, 226, 3]]`** | 8 | 0 | 11 | 237 | `49,716` | `[1.148333776, 1.148333777]` | Beats Table III `[[750, 210, 3]]`; best any `d` for `n ≤ 845` | [`qc-msd-798-226-3.json`](data/msd_triorthogonal/qc-msd-798-226-3.json) |
| Phase 1 | **`[[1574, 474, 3]]`** | 9 | 0 | 12 | 486 | `215,813` | `[1.092440089, 1.092440090]` | Dominates `[[1577, 471, 3]]`; best `d=3` for `n ≤ 2359` | [`qc-msd-1574-474-3.json`](data/msd_triorthogonal/qc-msd-1574-474-3.json) |
| Phase 4 | **`[[2351, 721, 3]]`** | 10 | 16 | 13 | 734 | `376,985` | `[1.075863544, 1.075863545]` | **Strictly Pareto-dominates `[[2360, 712, 3]]`** (`-9` phys, `+9` log) | [`qc-msd-2351-721-3.json`](data/msd_triorthogonal/phase4/qc-msd-2351-721-3.json) |
| Phase 4 | **`[[3119, 977, 3]]`** | 10 | 0 | 13 | 990 | `926,753` | `[1.056588458, 1.056588459]` | **Strictly Pareto-dominates catalogue #1 `[[3122, 974, 3]]`** (`-3` phys, `+3` log); beats all 350 live `d=3` | [`qc-msd-3119-977-3.json`](data/msd_triorthogonal/phase4/qc-msd-3119-977-3.json) |
| Phase 4 | **`[[6201, 1991, 3]]`** | 11 | 0 | 14 | 2,005 | `3,880,430` | `[1.034098704, 1.034098705]` | Beats all 350 live `d=3` & all 149 TABLE V `d=3` | [`qc-msd-6201-1991-3.json`](data/msd_triorthogonal/phase4/qc-msd-6201-1991-3.json) |
| Phase 4 | **`[[12356, 4028, 3]]`** | 12 | 0 | 15 | 4,043 | `15,982,252` | `[1.020261480, 1.020261481]` | Beats all 350 live `d=3` & all 149 TABLE V `d=3` | [`qc-msd-12356-4028-3.json`](data/msd_triorthogonal/phase4/qc-msd-12356-4028-3.json) |
| Phase 4 | **`[[24656, 8112, 3]]`** | 13 | 0 | 16 | 8,128 | `65,199,390` | **`[1.011890949, 1.011890950]`** | Global `d=3` lowest `γ`; within `0.0119` of four-block floor `γ = 1` | [`qc-msd-24656-8112-3.json`](data/msd_triorthogonal/phase4/qc-msd-24656-8112-3.json) |

---

## Exact Comparisons Against Pinned Prior Art

1. **Live Factory Catalogue (`shubhamj810/magic-state-factory-repo @ 7f738166c013444c401f7afde04294f8627afc4e`):**
   Filtered strictly via `data/msd_triorthogonal/uuv_d4_catalogue_gates.json` to `gate_family == 'T'` and `gate == '0+1+...+(k-1)'` (**1,522** pure-`T` rows, excluding 3 mixed `0+01` rows in the raw snapshot):
   - **`d = 3` (350 exact rows; best `[[3122, 974, 3]]`, `γ ∈ [1.060262851, 1.060262852]`):** Strictly Pareto-dominated by **`[[3119, 977, 3]]`**, and strictly beaten down to `γ ∈ [1.011890949, 1.011890950]` (`[[24656, 8112, 3]]`).
   - **`d = 4` (98 exact rows; best `[[1675, 373, 4]]`, `γ ∈ [1.083456779, 1.083456780]`):** Strictly beaten by all five Phase 2 & 3 `d = 4` factories, down to sub-linear **`[[104769, 26303, 4]]`** (`γ ∈ [0.996956320, 0.996956321]`).
   - **`d = 5` (115 exact rows; best `[[879, 145, 5]]`, `γ ∈ [1.119677336, 1.119677337]`):** Strictly beaten by **`[[55584, 9952, 5]]`** (`8,059,680 < 8,747,808`) and **`[[14001, 2383, 5]]`** (`2,030,145 < 2,094,657`).
   - **`d = 6` (56 exact rows; best `[[1715, 287, 6]]`, `γ ∈ [0.997726633, 0.997726634]`):** Strictly beaten by sub-linear **`[[14002, 2382, 6]]`** (`4,018,574 < 4,085,130`).
   - **`d = 7` (44 exact rows; best `[[1842, 206, 7]]`, `γ ∈ [1.125813054, 1.125813055]`):** Strictly beaten by **`[[3533, 563, 7]]`** (`727,798 < 1,037,046`), **`[[3543, 553, 7]]`** (`729,858 < 1,018,626`), and `[[3588, 508, 7]]` (`739,128 < 935,736`).
   - **`d = 8` (19 exact rows; best `[[1893, 155, 8]]`, `γ ∈ [1.203444763, 1.203444764]`):** Strictly beaten by flagship sub-0.865 **`[[14055, 2329, 8]]`** (`2,178,525 < 4,408,797`), sub-0.88 **`[[14094, 2290, 8]]`** (`2,184,570 < 4,334,970`), sub-0.90 **`[[3544, 552, 8]]`** (`549,320 < 1,044,936`), **`[[3589, 507, 8]]`** (`556,295 < 959,751`), and **`[[3590, 506, 8]]`** (`556,450 < 957,858`). Zero catalogue rows with `d ≥ 8` (exact or lower bound) have `n/k ≤ 14,055/2,329` (or `14,094/2,290`).
   - **`d = 9`, `n ≤ 1000` (13 exact rows; best `[[756, 32, 9]]`, `γ ∈ [1.439227244, 1.439227245]`):** Strictly beaten by **`[[976, 48, 9]]`** (`976 · 32 = 31,232 < 756 · 48 = 36,288`); zero catalogue rows with `d ≥ 9` and `n ≤ 1000` have `n/k ≤ 976/48`. Over all blocklengths (`16` exact `d = 9` catalogue rows), two larger rows have lower `γ`: `[[1836, 96, 9]]` (`γ ∈ [1.343056331, 1.343056332]`) and `[[4158, 280, 9]]` (`γ ∈ [1.227912655, 1.227912656]`).
   - **Note on higher-distance catalogue rows (`d = 10..16`):** In the pinned catalogue, the best exact-distance `d = 16` row is `[[1476, 32, 16]]` (`γ ∈ [1.381868291, 1.381869333]`), while `[[4305, 245, 16]]` (`γ = 1.033790`) carries a distance lower bound (`d ≥ 16`) rather than an exact distance. All `d = 8..16` baselines are pinned in [`data/msd_triorthogonal/phase7/lemma41_phase7_comparisons.json`](data/msd_triorthogonal/phase7/lemma41_phase7_comparisons.json), [`data/msd_triorthogonal/phase8/phase8_comparisons.json`](data/msd_triorthogonal/phase8/phase8_comparisons.json), and [`data/msd_triorthogonal/phase9/phase9_comparisons.json`](data/msd_triorthogonal/phase9/phase9_comparisons.json).
2. **Jain–Wills–Singh (`arXiv:2610.06535v1`, Oct 2026 — TABLE V & TABLE III):**
   - **TABLE V** (`tab:catalogue`, **220** pure-`T` rows: 149 exact `d = 3`, 28 exact `d = 4`, 10 exact `d = 5`, 30 exact `d = 6`, 1 exact `d = 7` `[[127, 1, 7]]`, 1 exact `d = 8` `[[742, 36, 8]]`, 1 exact `d = 9` `[[756, 32, 9]]`). Every headline factory across `d = 3..9` strictly beats every exact-distance TABLE V row at its distance (`505,980 < 1,728,118` for `[[14055, 2329, 8]]` and `507,384 < 1,699,180` for `[[14094, 2290, 8]]` vs `[[742, 36, 8]]`; `31,232 < 36,288` for `[[976, 48, 9]]` vs `[[756, 32, 9]]`).
3. **Wills (`arXiv:2608.24000v1`, Aug 2026 — Lemma 4.1 & Example 3.8):**
   - **`d = 3`:** **0** admissible Lemma 4.1 members have `d = 3` (proved algebraically and verified across `m = 3..104`).
   - **`d = 4`:** `[[104769, 26303, 4]]` beats every Lemma 4.1 `d = 4` member for **`m ≤ 146`** (116,936 admissible members checked across `m = 3..147`; first crossing `m = 147`, `n* > 2^{146}`; first sub-linear Lemma 4.1 `d = 4` member at `m = 143`, `n > 2^{142}`).
   - **`d = 5, 6, 7` (no finite crossing):** Every admissible Lemma 4.1 `d = 5` (`w ≤ 2`, global min `[[978, 46, 5]]` at `m = 10`, `γ ∈ [1.899339037, 1.899339050]`), `d = 6` (`w = 3`, global min `[[3864, 232, 6]]` at `m = 12`, `γ ∈ [1.569809381, 1.569809382]`), and `d = 7` (`w = 4`, global min `[[15291, 1093, 7]]` at `m = 14`, `γ ∈ [1.355837633, 1.355837634]`) member has fixed polynomial `k(m)` and strictly increasing `n(m)/k(m)`. Every certified Phase 5–7 `d = 5, 6, 7` factory beats every Lemma 4.1 and Example 3.8 member across all `m ≥ 3`.
   - **`d = 8` (exact finite crossings):** Flagship sub-0.865 **`[[14055, 2329, 8]]`** (Phase 9) strictly beats every admissible Wills Lemma 4.1 `d = 8` member for all **`m < 52`** (best beaten: `m = 50`, `[[965,973,590,168,268, 159,926,316,674,356, 8]]`, `γ ∈ [0.864858795, 0.864858796]`, `2,247,764,380,858,073,580 < 2,249,752,491,501,896,172`), with exact first crossing at **`m = 52`** (`(h, w, r) = (22, 23, 24)`, `[[3,855,250,900,403,824, 648,348,726,966,672, 8]]`, `γ ∈ [0.857327615, 0.857327616]`, `n > 2.74 × 10^{11} × 14,055`). Phase 8 sub-0.88 **`[[14094, 2290, 8]]`** beats all **`m < 48`** (first crossing `m = 48`, `242.064T` qubits), Phase 7 **`[[3544, 552, 8]]`** beats all `m < 44` (first crossing `m = 44`, `15.207T` qubits), and Phase 6 `[[3589, 507, 8]]` / `[[3590, 506, 8]]` beat all `m < 36` (first crossing `m = 36`, `60.137B` qubits). All certified `d = 8` factories beat every Hastings–Haah Example 3.8 `d = 8` member (global min `m = 19`, `[[507624, 16664, 8]]`, `γ ∈ [1.642984539, 1.642984544]`) across all `m ≥ 3`.
   - **`d = 9` at `n ≤ 1000`:** Neither Wills Lemma 4.1 (40 members with `n ≤ 1000`) nor Example 3.8 (15 members with `n ≤ 1000`, `d = 9` starts at `m = 22`, `[[4084248, 110056, 9]]`, `γ ∈ [1.644758318, 1.644758403]`) has any member with `n ≤ 1000` and `d ≥ 9`.

---

## Standalone Verification

Requirements: POSIX shell, `sha256sum`, any C11 compiler (`cc` — GCC or Clang), and Python 3.10+ (`verify.py` uses the standard library only; the full Phase 9 `pytest` suite in `./verify.sh` additionally uses `pytest` and `numpy`, or `uv` to provide them automatically).

```bash
./verify.sh
```

What `./verify.sh` checks (`nice -n 15`, default `--threads 3`, completes in ~3–5 minutes end-to-end on a fresh clone):
1. **Manifest integrity:** `sha256sum -c CHECKSUMS` across every tracked file.
2. **Strict UBSan C11 build:** Compiles all **17 C11 exact verifiers** across Phases 1–9 (`msd_dz_enum.c`, `msd_mitm.c`, `msd_phase4_engine.c`, `msd_phase4_verify_hash.c`, `msd_phase4_verify_sort.c`, `msd_uuv_phase3_verify_hash.c`, `msd_uuv_phase3_verify_sort.c`, `msd_phase5_verify_mitm.c`, `msd_phase5_verify_hash.c`, `msd_phase6_verify_mitm.c`, `msd_phase6_verify_hash.c`, `msd_phase7_verify_mitm.c`, `msd_phase7_verify_hash.c`, `msd_phase8_verify_mitm.c`, `msd_phase8_verify_hash.c`, `msd_phase9_verify_mitm.c`, `msd_phase9_verify_hash.c`) with `-std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all` into a temporary directory.
3. **Provenance, deterministic design generators & rendered note sync:** Checks every committed source/design/certificate SHA-256 digest across Phases 2–9, runs `msd_phase8_designs.py --check` and `msd_phase9_designs.py --check`, and runs `--check` on all **8 deterministic note renderers** (`render_msd_uuv_note.py`, `render_msd_uuv_phase3_note.py`, `render_msd_phase4_note.py`, `render_msd_phase5_note.py`, `render_msd_phase6_note.py`, `render_msd_phase7_note.py`, `render_msd_phase8_note.py`, `render_msd_phase9_note.py`).
4. **All 11 `d = 3` factories (Phases 1 & 4) & all 5 `d = 4` factories (Phases 2 & 3):** Full exact `GF(2)` reconstruction, triorthogonality moments, raw-matrix witness checks, and dual independent C11 exact distance verification (including sub-linear `[[104769, 26303, 4]]`).
5. **All 11 `d = 5, 6, 7, 8` factories (Phases 5, 6, 7):**
   - Exact Lemma 1 degree bounds (`2r + 2 < L`), exact affine 3-flat geometry & kept-column witness indices, exact outward-rounded rational `γ` enclosures, and dual-engine certificate agreement across all 11 certificates.
   - Live UBSan dual-engine C11 exact full-distance replays for `[[3531, 565, 5]]`, `[[3532, 564, 6]]`, and `[[14001, 2383, 5]]`.
   - Live UBSan dual-engine C11 matrix reconstruction, direct matrix-level automorphism group verification (`C_23 ⋊ C_11` `|G| = 253` in Phase 6; hyperplane `C_11 ⋊ C_10` `|G| = 110` in Phase 7), **100% exhaustive `C(629, 3) = 41,278,754` kept-column triple-moment verification**, live `w ≤ 4` exclusion, and raw-matrix weight-`d` witness verification across `[[14002, 2382, 6]]` and all 6 Phase 6 & 7 `d = 7, 8` factories (including sub-0.90 `[[3544, 552, 8]]`).
   - Live UBSan dual-engine C11 negative-control & tamper suite (`--tamper-w4 --max-weight 4 --threads 1` across Phase 5, 6, and 7 engines, algebraic `s = 4` `[[3530, 566, 4]]` control, and `L = 9, r = 3` 4-flat dual obstruction controls `[[893, 131]]` & `[[894, 130]]`).
6. **Both Phase 8 breakthroughs (`[[14094, 2290, 8]]` & `[[976, 48, 9]]`):**
   - Exact Python `GF(2)` rank (`rank(RM(5, 13)|_P) = 2,290`, `rank(RM(3, 10)|_P) = 48`), hyperplane `C_13 ⋊ C_12` invariance of `P` and copy bits, affine 3-flat / 4-flat witness geometry, Lemma 1 triorthogonality, dual-engine agreement across all 7 recorded steps, and exact binomial enumeration totals.
   - Live UBSan dual-engine C11 verification of all Base-Code Reduction hypotheses on `[[14094, 2290, 8]]` (`rank = 2,290`, `0` double punctures, 90 folded checks in `row(G_0)`, `d(RM(2, 13)^⊥) = 8` via 169 affine generators & 33,525,767 lookups, `C_13 ⋊ C_12` order 156 on kept columns & base points, live base `w ≤ 5` exclusion, and raw weight-8 witness), live `w ≤ 6` + **100% exhaustive `C(176, 3) = 893,200` triple moments** + raw weight-9 witness on `[[976, 48, 9]]`, and Phase 7 `[[3544, 552, 8]]` regression on both Phase 8 engines.
   - Live UBSan dual-engine `--tamper-w4` controls, malformed JSON rejection, and Linux `LD_PRELOAD` `pthread_create` `EAGAIN` fail-closed verification across all 4 worker entrypoints (`mitm_pass_worker`, `mitm_moment_worker`, `hash_pass_worker`, `hash_moment_worker`).
7. **Phase 9 sub-0.865 flagship (`[[14055, 2329, 8]]`) & full 18-test `pytest -v -W error tests/test_msd_phase9.py` suite:**
   - Exact Python `GF(2)` rank (`rank(RM(5, 13)|_P) = 2,329`), `C_13 ⋊ C_12` orbit invariance of `P` and copy bits, affine 3-flat witness geometry, closed-form lift enumeration (`250,256,384` lifts) and `C(2,472, 3) = 2,514,588,440` triple-moment checks, plus dual-engine agreement across all 11 recorded steps (main, Phase 8 regression, weight-7 tamper, all 6 slack-kind weight-4 injections, and both copy-bit control designs).
   - Independent Python/NumPy recomputation of `G_0` and the closed-form 2-Stage `B`-Check formula `τ(u) = β(C_1 ∪ S_P ∪ S_K)` over every lift of the lightest base word, plus live UBSan dual-engine C11 runs covering low-weight replays, the copy-0 `d_Z = 5` positive control, injected faults across all slack kinds (`--replay` on `main_inject_K`, `main_inject_PK`, `ctrl_copy0_w5`), toy-factory comparisons against direct exhaustive search and independent dynamic programming, malformed JSON rejection, and `LD_PRELOAD` `pthread_create` `EAGAIN` fail-closed checks on all 4 Phase 9 worker entrypoints.
8. **Exact frontier & Wills Lemma 4.1 crossings (`d = 3..9`):** Recomputes exact integer cross-multiplications and big-integer Wills Lemma 4.1 comparisons across Phases 1–9, verifying byte-level equality with all committed `lemma41_*`, `phase8_comparisons.json`, and `phase9_comparisons.json` files.

### Full Exhaustive `w = 5, 6, 7, 8` Certification Commands

The default `./verify.sh` completes in ~3–5 minutes by running the full Phases 1–9 standalone verifier plus the complete 18-test `tests/test_msd_phase9.py` suite (exercising all Phase 9 controls, injections, toy-code cross-checks, `EAGAIN` fail-closed tests, and fast replay steps) without waiting ~38 minutes for the full weight-7 main-factory replay. To reproduce the complete multi-minute exhaustive `w = 5, 6, 7, 8` dual-engine certifications from scratch (using `nice -n 15` and `<= 3` threads):

```bash
# Phase 9 live dual-engine replay of flagship sub-0.865 [[14055,2329,8]] into dist/msd_phase9_replay/
# (does not modify data/; recorded ~18-20 min per engine, ~38.6 min total on 3 threads with --check-moments)
nice -n 15 PYTHONPATH=src python3 scripts/msd_phase9_certify.py --replay dist/msd_phase9_replay --only main --threads 3

# Phase 9 full replay of all 11 steps into dist/msd_phase9_replay/ (~184 min total on 3 threads)
nice -n 15 PYTHONPATH=src python3 scripts/msd_phase9_certify.py --replay dist/msd_phase9_replay --threads 3

# Standalone single-factory C11 exact certification for flagship sub-0.865 [[14055,2329,8]]
# (~20.3 min mitm + ~18.2 min hash on 3 threads, nice -n 15)
cc -std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all -pthread \
   -o p9_mitm scripts/msd_phase9_verify_mitm.c
cc -std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all -pthread \
   -o p9_hash scripts/msd_phase9_verify_hash.c
nice -n 15 ./p9_mitm --design data/msd_triorthogonal/phase9/designs/uuv_rm2_l13_r5_hyper12_c156_s0_14055_2329.json --mode two-stage --max-weight 7 --threads 3 --check-moments
nice -n 15 ./p9_hash --design data/msd_triorthogonal/phase9/designs/uuv_rm2_l13_r5_hyper12_c156_s0_14055_2329.json --mode two-stage --max-weight 7 --threads 3 --check-moments
rm -f p9_mitm p9_hash

# Phase 8 full exact replay of all 7 steps into dist/msd_phase8_replay/ (~84 min total on 3 threads; does not modify data/)
nice -n 15 PYTHONPATH=src python3 scripts/msd_phase8_certify.py --replay dist/msd_phase8_replay --threads 3

# Phase 7 full exact certification (incl. w7 on sub-0.90 [[3544,552,8]] and [[3543,553,7]] + Phase 6 regression, ~50 min)
nice -n 15 PYTHONPATH=src python3 scripts/msd_phase7_certify.py --threads 3

# Phase 6 full exact certification (incl. w6 on [[3533,563,7]] and w7 on [[3589,507,8]], [[3590,506,8]], [[3588,508,7]], ~50 min)
nice -n 15 PYTHONPATH=src python3 scripts/msd_phase6_certify.py --threads 3

# Phase 5 full exact certification (incl. L=15 [[55584,9952,5]] and L=13 [[14002,2382,6]] w5, ~20 min)
nice -n 15 PYTHONPATH=src python3 scripts/msd_phase5_certify.py --threads 3

# Standalone single-factory exact certification for Phase 8 [[14094,2290,8]] (~27 min total for both engines)
# and compact n<=1000 d=9 [[976,48,9]] (~14 min total for both engines)
cc -std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all -pthread \
   -o p8_mitm scripts/msd_phase8_verify_mitm.c
cc -std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all -pthread \
   -o p8_hash scripts/msd_phase8_verify_hash.c
nice -n 15 ./p8_mitm --design data/msd_triorthogonal/phase8/designs/uuv_rm2_l13_r5_hyper12_c156_s0_14094_2290.json --mode base --max-weight 7 --threads 3 --check-moments
nice -n 15 ./p8_hash --design data/msd_triorthogonal/phase8/designs/uuv_rm2_l13_r5_hyper12_c156_s0_14094_2290.json --mode base --max-weight 7 --threads 3 --check-moments
nice -n 15 ./p8_mitm --design data/msd_triorthogonal/phase8/designs/punctured_rm3_l10_cap7_976_48.json --mode direct --max-weight 8 --threads 3 --check-moments
nice -n 15 ./p8_hash --design data/msd_triorthogonal/phase8/designs/punctured_rm3_l10_cap7_976_48.json --mode direct --max-weight 8 --threads 3 --check-moments
rm -f p8_mitm p8_hash
```

---

## Repository Layout

- [`verify.sh`](verify.sh), [`verify.py`](verify.py) — Standalone one-command exact verification entrypoint across Phases 1–9.
- [`CHECKSUMS`](CHECKSUMS) — SHA-256 manifest of all tracked repository files.
- [`LICENSE`](LICENSE) — MIT License with upstream attributions.
- [`docs/`](docs/) — Technical notes for all nine phases:
  - [`msd_triorthogonal_four_block_note.md`](docs/msd_triorthogonal_four_block_note.md) (Phase 1: `d = 3`, `L = 6..9`)
  - [`msd_triorthogonal_uuv_d4_note.md`](docs/msd_triorthogonal_uuv_d4_note.md) (Phase 2: `d = 4`, `L = 12`)
  - [`msd_triorthogonal_uuv_phase3_note.md`](docs/msd_triorthogonal_uuv_phase3_note.md) (Phase 3: sub-linear `d = 4`, `L = 12, 14, 16`)
  - [`msd_triorthogonal_four_block_phase4_note.md`](docs/msd_triorthogonal_four_block_phase4_note.md) (Phase 4: `d = 3`, `L = 10..13`)
  - [`msd_triorthogonal_phase5_d5_note.md`](docs/msd_triorthogonal_phase5_d5_note.md) (Phase 5: `d = 5` and sub-linear `d = 6`, `L = 11, 13, 15`)
  - [`msd_triorthogonal_phase6_d7_d8_note.md`](docs/msd_triorthogonal_phase6_d7_d8_note.md) (Phase 6: sub-linear `d = 7` and `d = 8`, `L = 11`, `C_23 ⋊ C_11`)
  - [`msd_triorthogonal_phase7_note.md`](docs/msd_triorthogonal_phase7_note.md) (Phase 7: sub-0.90 `d = 8` `[[3544, 552, 8]]` and `[[3543, 553, 7]]`, hyperplane `C_11 ⋊ C_10`)
  - [`msd_triorthogonal_phase8_note.md`](docs/msd_triorthogonal_phase8_note.md) (Phase 8: sub-0.88 `d = 8` `[[14094, 2290, 8]]` by Base-Code Reduction & `n ≤ 1000` `d = 9` `[[976, 48, 9]]`)
  - [`msd_triorthogonal_phase9_note.md`](docs/msd_triorthogonal_phase9_note.md) (Phase 9: sub-0.865 `d = 8` `[[14055, 2329, 8]]` by 2-Stage `B`-Check Reduction)
  - [`msd_triorthogonal_phase11_note.md`](docs/msd_triorthogonal_phase11_note.md) (Phase 11: sub-0.862 `d = 8` `[[14042, 2342, 8]]` by streaming 2-Stage `B`-Check Reduction at `r_D = 38`)
- [`src/qc_lab/`](src/qc_lab/) — Exact pure-Python `GF(2)` and rational-interval modules (`msd_triorthogonal.py`, `msd_uuv.py`).
- [`scripts/`](scripts/) — 19 C11 exact verifiers, C11/Python design generators, certification pipelines, Lemma 4.1 crossing calculators, and deterministic note renderers.
- [`tests/`](tests/) — Phase 9 and Phase 11 end-to-end `pytest` suites (`test_msd_phase9.py`, `test_msd_phase11.py`).
- [`data/msd_triorthogonal/`](data/msd_triorthogonal/) — Compact design JSONs, exact JSON certificates, matrix sidecars, negative controls, cross-phase regressions, pinned frontier snapshots, and Lemma 4.1 comparison tables for Phases 1–9.

---

## Scope & Certified Property

All certificates establish the exact `Z`-distance of the pure-`T` factory:
`d_Z = min { wt(e) : e ∈ GF(2)^n, G_0 e = 0, G_1 e ≠ 0 }`,
the minimum weight of an input `Z` fault set that passes every check (`G_0 e = 0`, accepted) and flips at least one output (`G_1 e ≠ 0`, harmful), which is the distance `d` governing `γ = ln(n/k)/ln(d)` and output infidelity `A_d p^d + O(p^{d+1})`. The `X`-distance of the associated CSS code plays no role in pure-`T` magic-state distillation and is not claimed or computed.
