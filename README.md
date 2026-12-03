# Exact-Certified Pure-T Magic-State Distillation Frontier (`d = 3..8`, Sub-0.90 `[[3544, 552, 8]]`)

Compact designs, exact JSON certificates, standalone C11 and Python 3 verifiers, and technical notes for **27 exact-certified binary pure-$T^{\otimes k}$ generalised triorthogonal (CSS) magic-state distillation factories** across **Phases 1–7** spanning every distance **`d = 3, 4, 5, 6, 7, 8`**:

- **Flagship sub-0.90 `d = 8` milestone (`γ < 0.90`):** **`[[3544, 552, 8]]`** (Phase 7, quadratic `(u | u+v)` weighted Reed–Muller design at `(L, r, s) = (11, 4, 0)` with low-overlap balanced hyperplane `C_11 ⋊ C_10` symmetry of order `|G| = 110`), proving exact integer margin `8 · 552 − 3,544 = 872 > 0` and outward-rounded overhead exponent **`γ = ln(3544/552)/ln(8) ∈ [0.894212810, 0.894212811] < 0.9000`**. It beats:
  - every exact `d = 8` row in the pinned live catalogue (`magic-state-factory-repo @ 7f738166`, best `[[1893, 155, 8]]`, `γ ∈ [1.203444763, 1.203444764]`) by **`−0.3092` (`−25.7%`)**;
  - Phase 6 `[[3589, 507, 8]]` (`γ ∈ [0.941174756, 0.941174757]`) with `−45` physical qubits and `+45` output `T` states;
  - every admissible `d = 8` member of Wills (`arXiv:2608.24000v1`) Lemma 4.1 for all **`m < 44`** (first crossing at `m = 44`, `n = 15,206,755,933,392` physical qubits — **15.2 trillion qubits**, over `4.29 × 10^9×` larger).
- **Sub-linear `d = 7` & `d = 8` sweep (Phases 6 & 7):**
  - **`[[3533, 563, 7]]`** (`(11, 4, 1)`, unreduced, **`γ ∈ [0.943837525, 0.943837526] < 1.0`**, `7k − n = 408`) beats all 44 live catalogue exact `d = 7` rows (best `[[1842, 206, 7]]`, `γ ∈ [1.125813054, 1.125813055]`) by `−0.1820` (`−16.2%`) and every Wills Lemma 4.1 `d = 7` member for all `m ≥ 3` (zero finite crossing), with 100% unreduced exhaustive `w_1 = … = w_6 = 0`.
  - **`[[3543, 553, 7]]`** (`(11, 4, 1)`, hyperplane `C_11 ⋊ C_10`, `γ ∈ [0.954499931, 0.954499932] < 1.0`, `7k − n = 328`), **`[[3589, 507, 8]]`** (`C_23 ⋊ C_11`, `γ ∈ [0.941174756, 0.941174757]`, `8k − n = 467`, beats Lemma 4.1 for all `m < 36`), **`[[3590, 506, 8]]`** (`C_23 ⋊ C_11`, `γ ∈ [0.942258184, 0.942258185]`, `8k − n = 458`), and **`[[3588, 508, 7]]`** (`C_23 ⋊ C_11`, `γ ∈ [1.004603823, 1.004603824]`).
- **Global `d = 5` & sub-linear `d = 6` records (Phase 5):**
  - **`[[14002, 2382, 6]]`** (`(13, 5, 2)`, **`γ ∈ [0.988558864, 0.988558865] < 1.0`**, `6k − n = 290`) beats all 56 live catalogue exact `d = 6` rows (best `[[1715, 287, 6]]`, `γ ∈ [0.997726633, 0.997726634]`) and every Wills Lemma 4.1 `d = 6` member for all `m ≥ 3`.
  - **`[[55584, 9952, 5]]`** (`(15, 6, 3)`, **`γ ∈ [1.068771799, 1.068771800]`**) and **`[[14001, 2383, 5]]`** (`(13, 5, 3)`, `γ ∈ [1.100240365, 1.100240366]`) beat all 115 live catalogue exact `d = 5` rows (best `[[879, 145, 5]]`, `γ ∈ [1.119677336, 1.119677337]`) and every Wills Lemma 4.1 `d = 5` member for all `m ≥ 3`, accompanied by compact exact controls **`[[3532, 564, 6]]`** (`γ ∈ [1.023890394, 1.023890395]`) and **`[[3531, 565, 5]]`** (`γ ∈ [1.138602893, 1.138602894]`).
- **Sub-linear `d = 4` milestone (Phases 2 & 3):** **`[[104769, 26303, 4]]`** (`(16, 7)`, `4k − n = 443`, **`γ ∈ [0.996956320, 0.996956321] < 1.0`**) beats every Wills Lemma 4.1 `d = 4` member up to `m ≤ 146` (`n < 2^{146}`), reaching `γ < 1` roughly 38 orders of magnitude smaller in blocklength than the first sub-linear Lemma 4.1 `d = 4` member (`m = 143`, `n > 2^{142}`).
- **Global `d = 3` Pareto dominance & frontier (Phases 1 & 4):** **`[[3119, 977, 3]]`** strictly Pareto-dominates the live catalogue `#1` `d = 3` factory (`[[3122, 974, 3]]`, `−3` physical, `+3` logical), **`[[2351, 721, 3]]`** strictly Pareto-dominates `[[2360, 712, 3]]` (`−9` physical, `+9` logical), and **`[[24656, 8112, 3]]`** reaches **`γ ∈ [1.011890949, 1.011890950]`**.

Every single factory is reconstructed deterministically from a compact JSON design file and certified with **exact integer arithmetic only** (zero floats, zero Monte Carlo, zero probabilistic distance estimators): exact `GF(2)` ranks, exact triorthogonality (Lemma 1 + exact `G_1|_Π = I_k`, `G_0|_Π = 0` puncturing identity + direct kept-column moment verification, including **100% exhaustive `C(629, 3) = 41,278,754` triple moments** on all Phase 6 & 7 factories), exhaustive exclusion of every weight-`< d` accepted fault set by dual algorithmically independent UBSan-hardened C11 verifiers (with direct matrix-level automorphism verification for symmetric `d = 7, 8` designs), and explicit weight-`d` accepted harmful witnesses checked directly at the raw matrix level.

---

## Certified Pure-`T` Frontier Tables

Outward-rounded 9-decimal enclosures of `γ = ln(n/k)/ln(d)` are computed from exact rational logarithm bounds (`qc_lab.msd_uuv.gamma_interval`). Every same-distance comparison uses the exact integer inequality `n · k' < n' · k`.

### Distances `d = 7, 8` — Quadratic `(u | u+v)` Weighted Reed–Muller Designs (Phases 6 & 7)

| Phase | Factory `[[n, k, d]]` | `(L, r, s)` | Symmetry | Checks `r_chk` | Rows `N` | `γ` Enclosure (9 dp, outward) | `γ < 0.90` / `γ < 1` (`d·k − n`) | Wills Lemma 4.1 Beaten | Design / Certificate |
|---|---|---|---|---:|---:|---|---|---|---|
| Phase 7 | **`[[3544, 552, 8]]`** | `(11, 4, 0)` | `C_11 ⋊ C_10` (`\|G\|=110`) | 77 | 629 | **`[0.894212810, 0.894212811]`** | **Sub-0.90 (`8k − n = 872`)** | **`m < 44`** (crosses `m = 44`, `15.207T`) | [`uuv_rm2_l11_r4_hyper10_c110_s0_3544_552.json`](data/msd_triorthogonal/phase7/designs/uuv_rm2_l11_r4_hyper10_c110_s0_3544_552.json) / [`qc-msd-3544-552-8.json`](data/msd_triorthogonal/phase7/qc-msd-3544-552-8.json) |
| Phase 6 | **`[[3589, 507, 8]]`** | `(11, 4, 0)` | `C_23 ⋊ C_11` (`\|G\|=253`) | 122 | 629 | `[0.941174756, 0.941174757]` | Sub-linear (`8k − n = 467`) | `m < 36` (crosses `m = 36`, `60.137B`) | [`uuv_rm2_l11_r4_c253_s0_3589_507.json`](data/msd_triorthogonal/phase6/designs/uuv_rm2_l11_r4_c253_s0_3589_507.json) / [`qc-msd-3589-507-8.json`](data/msd_triorthogonal/phase6/qc-msd-3589-507-8.json) |
| Phase 6 | **`[[3590, 506, 8]]`** | `(11, 4, 0)` | `C_23 ⋊ C_11` (`\|G\|=253`) | 123 | 629 | `[0.942258184, 0.942258185]` | Sub-linear (`8k − n = 458`) | `m < 36` (crosses `m = 36`, `60.137B`) | [`uuv_rm2_l11_r4_c253_s0_3590_506.json`](data/msd_triorthogonal/phase6/designs/uuv_rm2_l11_r4_c253_s0_3590_506.json) / [`qc-msd-3590-506-8.json`](data/msd_triorthogonal/phase6/qc-msd-3590-506-8.json) |
| Phase 6 | **`[[3533, 563, 7]]`** | `(11, 4, 1)` | None (unreduced) | 66 | 629 | **`[0.943837525, 0.943837526]`** | **Sub-linear (`7k − n = 408`)** | **All `m ≥ 3`** (no crossing) | [`uuv_rm2_l11_r4_s1_3533_563.json`](data/msd_triorthogonal/phase6/designs/uuv_rm2_l11_r4_s1_3533_563.json) / [`qc-msd-3533-563-7.json`](data/msd_triorthogonal/phase6/qc-msd-3533-563-7.json) |
| Phase 7 | **`[[3543, 553, 7]]`** | `(11, 4, 1)` | `C_11 ⋊ C_10` (`\|G\|=110`) | 76 | 629 | `[0.954499931, 0.954499932]` | Sub-linear (`7k − n = 328`) | All `m ≥ 3` (no crossing) | [`uuv_rm2_l11_r4_hyper10_c110_s1_3543_553.json`](data/msd_triorthogonal/phase7/designs/uuv_rm2_l11_r4_hyper10_c110_s1_3543_553.json) / [`qc-msd-3543-553-7.json`](data/msd_triorthogonal/phase7/qc-msd-3543-553-7.json) |
| Phase 6 | `[[3588, 508, 7]]` | `(11, 4, 1)` | `C_23 ⋊ C_11` (`\|G\|=253`) | 121 | 629 | `[1.004603823, 1.004603824]` | No (`n − 7k = 32`) | All `m ≥ 3` (no crossing) | [`uuv_rm2_l11_r4_c253_s1_3588_508.json`](data/msd_triorthogonal/phase6/designs/uuv_rm2_l11_r4_c253_s1_3588_508.json) / [`qc-msd-3588-508-7.json`](data/msd_triorthogonal/phase6/qc-msd-3588-508-7.json) |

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
   - **`d = 8` (19 exact rows; best `[[1893, 155, 8]]`, `γ ∈ [1.203444763, 1.203444764]`):** Strictly beaten by sub-0.90 **`[[3544, 552, 8]]`** (`549,320 < 1,044,936`), **`[[3589, 507, 8]]`** (`556,295 < 959,751`), and **`[[3590, 506, 8]]`** (`556,450 < 957,858`).
   - **Note on higher-distance catalogue rows (`d = 9..16`):** In the pinned catalogue, the best exact-distance `d = 16` row is `[[1476, 32, 16]]` (`γ ∈ [1.381868291, 1.381869333]`), while `[[4305, 245, 16]]` (`γ = 1.033790`) carries a distance lower bound (`d ≥ 16`) rather than an exact distance. All `d = 9..16` baselines are pinned in [`data/msd_triorthogonal/phase7/lemma41_phase7_comparisons.json`](data/msd_triorthogonal/phase7/lemma41_phase7_comparisons.json).
2. **Jain–Wills–Singh (`arXiv:2610.06535v1`, Oct 2026 — TABLE V & TABLE III):**
   - **TABLE V** (`tab:catalogue`, **220** pure-`T` rows: 149 exact `d = 3`, 28 exact `d = 4`, 10 exact `d = 5`, 30 exact `d = 6`, 1 exact `d = 7` `[[127, 1, 7]]`, 1 exact `d = 8` `[[742, 36, 8]]`). Every headline factory across `d = 3..8` strictly beats every exact-distance TABLE V row at its distance.
3. **Wills (`arXiv:2608.24000v1`, Aug 2026 — Lemma 4.1 & Example 3.8):**
   - **`d = 3`:** **0** admissible Lemma 4.1 members have `d = 3` (proved algebraically and verified across `m = 3..104`).
   - **`d = 4`:** `[[104769, 26303, 4]]` beats every Lemma 4.1 `d = 4` member for **`m ≤ 146`** (116,936 admissible members checked across `m = 3..147`; first crossing `m = 147`, `n* > 2^{146}`; first sub-linear Lemma 4.1 `d = 4` member at `m = 143`, `n > 2^{142}`).
   - **`d = 5, 6, 7` (no finite crossing):** Every admissible Lemma 4.1 `d = 5` (`w ≤ 2`, global min `[[978, 46, 5]]` at `m = 10`, `γ ∈ [1.899339037, 1.899339050]`), `d = 6` (`w = 3`, global min `[[3864, 232, 6]]` at `m = 12`, `γ ∈ [1.569809381, 1.569809382]`), and `d = 7` (`w = 4`, global min `[[15291, 1093, 7]]` at `m = 14`, `γ ∈ [1.355837633, 1.355837634]`) member has fixed polynomial `k(m)` and strictly increasing `n(m)/k(m)`. Every certified Phase 5–7 `d = 5, 6, 7` factory beats every Lemma 4.1 and Example 3.8 member across all `m ≥ 3`.
   - **`d = 8` (exact finite crossing):** Flagship **`[[3544, 552, 8]]`** strictly beats every admissible Wills Lemma 4.1 `d = 8` member for all **`m < 44`** (best beaten: `m = 42`, `[[3,812,326,490,748, 585,720,020,356, 8]]`, `γ ∈ [0.900796188, 0.900796189]`), with exact first crossing at **`m = 44`** (`[[15,206,755,933,392, 2,385,430,111,024, 8]]`, `γ ∈ [0.890797030, 0.890797031]`). Phase 6 `[[3589, 507, 8]]` and `[[3590, 506, 8]]` beat all `m < 36` (first crossing `m = 36`, `60.137B` qubits). All certified `d = 8` factories beat every Hastings–Haah Example 3.8 `d = 8` member (global min `m = 19`, `[[507624, 16664, 8]]`, `γ ∈ [1.642984539, 1.642984544]`) across all `m ≥ 3`.

---

## Standalone Verification

Requirements: POSIX shell, `sha256sum`, Python 3.10+ (standard library only — zero `pip` packages required), and any C11 compiler (`cc` — GCC or Clang).

```bash
./verify.sh
```

What `./verify.sh` checks (`nice -n 15`, default `--threads 3`, completes in ~2–3 minutes end-to-end on a fresh clone):
1. **Manifest integrity:** `sha256sum -c CHECKSUMS` across every tracked file.
2. **Strict UBSan C11 build:** Compiles all **13 C11 exact verifiers** across Phases 1–7 (`msd_dz_enum.c`, `msd_mitm.c`, `msd_phase4_engine.c`, `msd_phase4_verify_hash.c`, `msd_phase4_verify_sort.c`, `msd_uuv_phase3_verify_hash.c`, `msd_uuv_phase3_verify_sort.c`, `msd_phase5_verify_mitm.c`, `msd_phase5_verify_hash.c`, `msd_phase6_verify_mitm.c`, `msd_phase6_verify_hash.c`, `msd_phase7_verify_mitm.c`, `msd_phase7_verify_hash.c`) with `-std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all` into a temporary directory.
3. **Provenance & rendered note sync:** Checks every committed source/design/certificate SHA-256 digest across Phases 2–7 and runs `--check` on all **6 deterministic note renderers** (`render_msd_uuv_note.py`, `render_msd_uuv_phase3_note.py`, `render_msd_phase4_note.py`, `render_msd_phase5_note.py`, `render_msd_phase6_note.py`, `render_msd_phase7_note.py`).
4. **All 11 `d = 3` factories (Phases 1 & 4) & all 5 `d = 4` factories (Phases 2 & 3):** Full exact `GF(2)` reconstruction, triorthogonality moments, raw-matrix witness checks, and dual independent C11 exact distance verification (including sub-linear `[[104769, 26303, 4]]`).
5. **All 11 `d = 5, 6, 7, 8` factories (Phases 5, 6, 7):**
   - Exact Lemma 1 degree bounds (`2r + 2 < L`), exact affine 3-flat geometry & kept-column witness indices, exact outward-rounded rational `γ` enclosures, and dual-engine certificate agreement across all 11 certificates.
   - Live UBSan dual-engine C11 exact full-distance replays for `[[3531, 565, 5]]`, `[[3532, 564, 6]]`, and `[[14001, 2383, 5]]`.
   - Live UBSan dual-engine C11 matrix reconstruction, direct matrix-level automorphism group verification (`C_23 ⋊ C_11` `|G| = 253` in Phase 6; hyperplane `C_11 ⋊ C_10` `|G| = 110` in Phase 7), **100% exhaustive `C(629, 3) = 41,278,754` kept-column triple-moment verification**, live `w ≤ 4` exclusion, and raw-matrix weight-`d` witness verification across `[[14002, 2382, 6]]` and all 6 Phase 6 & 7 `d = 7, 8` factories (including flagship sub-0.90 `[[3544, 552, 8]]`).
   - Live UBSan dual-engine C11 negative-control & tamper suite (`--tamper-w4 --max-weight 4 --threads 1` across Phase 5, 6, and 7 engines, algebraic `s = 4` `[[3530, 566, 4]]` control, and `L = 9, r = 3` 4-flat dual obstruction controls `[[893, 131]]` & `[[894, 130]]`).
6. **Exact frontier & Wills Lemma 4.1 crossings (`d = 3..8`):** Recomputes exact integer cross-multiplications and big-integer Wills Lemma 4.1 comparisons across Phases 1–7, verifying byte-level equality with all committed `lemma41_*` JSON files.

### Full Exhaustive `w = 5, 6, 7` Certification Commands

The default `./verify.sh` completes in ~2–3 minutes by verifying `w ≤ 4` live on the heaviest `d = 6, 7, 8` designs while confirming full exact `w ≤ 4` / `w ≤ 5` on `L = 11, 13` controls and checking every source SHA-256 binding. To reproduce the complete multi-minute exhaustive `w = 5, 6, 7` dual-engine certifications from scratch (using `nice -n 15` and `<= 3` threads):

```bash
# Phase 5 full exact certification (incl. L=15 [[55584,9952,5]] and L=13 [[14002,2382,6]] w5, ~20 min)
nice -n 15 PYTHONPATH=src python3 scripts/msd_phase5_certify.py --threads 3

# Phase 6 full exact certification (incl. w6 on [[3533,563,7]] and w7 on [[3589,507,8]], [[3590,506,8]], [[3588,508,7]], ~50 min)
nice -n 15 PYTHONPATH=src python3 scripts/msd_phase6_certify.py --threads 3

# Phase 7 full exact certification (incl. w7 on flagship sub-0.90 [[3544,552,8]] and [[3543,553,7]] + Phase 6 regression, ~50 min)
nice -n 15 PYTHONPATH=src python3 scripts/msd_phase7_certify.py --threads 3

# Standalone single-factory exact w=7 verification for flagship sub-0.90 [[3544,552,8]] (~18 min total for both engines)
cc -std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all -pthread \
   -o p7_mitm scripts/msd_phase7_verify_mitm.c
cc -std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all -pthread \
   -o p7_hash scripts/msd_phase7_verify_hash.c
nice -n 15 ./p7_mitm --design data/msd_triorthogonal/phase7/designs/uuv_rm2_l11_r4_hyper10_c110_s0_3544_552.json --max-weight 7 --threads 3 --check-moments
nice -n 15 ./p7_hash --design data/msd_triorthogonal/phase7/designs/uuv_rm2_l11_r4_hyper10_c110_s0_3544_552.json --max-weight 7 --threads 3
rm -f p7_mitm p7_hash
```

---

## Repository Layout

- [`verify.sh`](verify.sh), [`verify.py`](verify.py) — Standalone one-command exact verification entrypoint across Phases 1–7.
- [`CHECKSUMS`](CHECKSUMS) — SHA-256 manifest of all tracked repository files.
- [`LICENSE`](LICENSE) — MIT License with upstream attributions.
- [`docs/`](docs/) — Technical notes for all seven phases:
  - [`msd_triorthogonal_four_block_note.md`](docs/msd_triorthogonal_four_block_note.md) (Phase 1: `d = 3`, `L = 6..9`)
  - [`msd_triorthogonal_uuv_d4_note.md`](docs/msd_triorthogonal_uuv_d4_note.md) (Phase 2: `d = 4`, `L = 12`)
  - [`msd_triorthogonal_uuv_phase3_note.md`](docs/msd_triorthogonal_uuv_phase3_note.md) (Phase 3: sub-linear `d = 4`, `L = 12, 14, 16`)
  - [`msd_triorthogonal_four_block_phase4_note.md`](docs/msd_triorthogonal_four_block_phase4_note.md) (Phase 4: `d = 3`, `L = 10..13`)
  - [`msd_triorthogonal_phase5_d5_note.md`](docs/msd_triorthogonal_phase5_d5_note.md) (Phase 5: `d = 5` and sub-linear `d = 6`, `L = 11, 13, 15`)
  - [`msd_triorthogonal_phase6_d7_d8_note.md`](docs/msd_triorthogonal_phase6_d7_d8_note.md) (Phase 6: sub-linear `d = 7` and `d = 8`, `L = 11`, `C_23 ⋊ C_11`)
  - [`msd_triorthogonal_phase7_note.md`](docs/msd_triorthogonal_phase7_note.md) (Phase 7: sub-0.90 `d = 8` `[[3544, 552, 8]]` and `[[3543, 553, 7]]`, hyperplane `C_11 ⋊ C_10`)
- [`src/qc_lab/`](src/qc_lab/) — Exact pure-Python `GF(2)` and rational-interval modules (`msd_triorthogonal.py`, `msd_uuv.py`).
- [`scripts/`](scripts/) — 13 C11 exact verifiers, C11 search/design generators, certification pipelines, Lemma 4.1 crossing calculators, and deterministic note renderers.
- [`data/msd_triorthogonal/`](data/msd_triorthogonal/) — Compact design JSONs, exact JSON certificates, matrix sidecars, negative controls, cross-phase regressions, pinned frontier snapshots, and Lemma 4.1 comparison tables for Phases 1–7.

---

## Scope & Certified Property

All certificates establish the exact `Z`-distance of the pure-`T` factory:
`d_Z = min { wt(e) : e ∈ GF(2)^n, G_0 e = 0, G_1 e ≠ 0 }`,
the minimum weight of an input `Z` fault set that passes every check (`G_0 e = 0`, accepted) and flips at least one output (`G_1 e ≠ 0`, harmful), which is the distance `d` governing `γ = ln(n/k)/ln(d)` and output infidelity `A_d p^d + O(p^{d+1})`. The `X`-distance of the associated CSS code plays no role in pure-`T` magic-state distillation and is not claimed or computed.
