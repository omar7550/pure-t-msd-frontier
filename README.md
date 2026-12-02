# Exact-Certified Pure-T Magic-State Distillation Frontier (`d = 3` and Sub-Linear `d = 4`)

Compact designs, exact JSON certificates, standalone C11 and Python 3 verifiers, and technical notes for **16 exact-certified binary pure-$T^{\otimes k}$ generalised triorthogonal (CSS) magic-state distillation factories** across **Phases 1–4**:

- **Sub-linear `d = 4` milestone (`γ < 1`):** **`[[104769, 26303, 4]]`** from a one-copy `(u | u+v)` weighted Reed–Muller puncture at `(L, r) = (16, 7)`, proving exact integer sub-linearity `n < 4k` (`4 · 26,303 − 104,769 = 443 > 0`) with outward-rounded overhead exponent **`γ = ln(104769/26303)/ln(4) ∈ [0.996956320, 0.996956321] < 1.0000`**. It beats every distance-4 member of Wills (`arXiv:2608.24000v1`) Lemma 4.1 up to `m ≤ 146` (`n < 2^{146}`), reaching `γ < 1` at `n = 104,769` — roughly 38 orders of magnitude smaller in blocklength than the first sub-linear Lemma 4.1 `d = 4` member (`m = 143`, `n > 2^{142}`).
- **Global `d = 3` Pareto dominance & frontier (`L = 6..13`):**
  - **`[[3119, 977, 3]]`** (`L = 10`, `γ ∈ [1.056588458, 1.056588459]`) strictly Pareto-dominates the all-time global lowest-`γ` distance-3 pure-`T` factory in the live catalogue (`[[3122, 974, 3]]`, `3122.974.3.a`, `γ ∈ [1.060262851, 1.060262852]`) with `-3` physical qubits and `+3` logical `T` states.
  - **`[[2351, 721, 3]]`** (`L = 10`, 16 removed 4-flats, `γ ∈ [1.075863544, 1.075863545]`) strictly Pareto-dominates the catalogue's `n ≤ 2400` champion `[[2360, 712, 3]]` (`2360.712.3.a`) with `-9` physical qubits and `+9` logical `T` states.
  - **`[[6201, 1991, 3]]`**, **`[[12356, 4028, 3]]`**, and **`[[24656, 8112, 3]]`** extend the explicit `d = 3` frontier successively down to **`γ ∈ [1.011890949, 1.011890950]`** (within `0.0119` of the four-block one-copy floor `γ = 1`).
  - At smaller blocklengths (`n ≤ 1000`), **`[[209, 47, 3]]`**, **`[[359, 89, 3]]`**, **`[[407, 105, 3]]`**, **`[[654, 178, 3]]`**, and **`[[798, 226, 3]]`** (`γ ∈ [1.148333776, 1.148333777]`, lowest known pure-`T` `γ` at any distance for `n ≤ 845`) set records across the pinned catalogue and `arXiv:2610.06535v1`.

Every single factory is reconstructed deterministically from a compact JSON design file and certified with **exact integer arithmetic only** (zero floats, zero Monte Carlo, zero probabilistic distance estimators): exact `GF(2)` ranks, exact triorthogonality (Lemma 1 + exact `G_1|_J = I_k`, `G_0|_J = 0` puncturing identity + direct kept-column moment verification), exhaustive exclusion of every weight-`< d` accepted fault set by independent C11 verifiers, and explicit weight-`d` accepted harmful witnesses checked at the raw matrix / parent level.

---

## Certified Pure-`T` Frontier Tables

### Distance `d = 4` — One-Copy `(u | u+v)` Weighted Reed–Muller Designs (Phases 2 & 3)

Outward-rounded 9-decimal enclosures of `γ = ln(n/k)/ln(4)` are computed from exact rational logarithm bounds (`qc_lab.msd_uuv.gamma_interval`). Every comparison against `d = 4` baselines uses the exact integer inequality `n · k' < n' · k`.

| Phase | Factory `[[n, k, d]]` | `(L, r)` | Checks `r_chk` | Rows `N` | `γ` Enclosure (9 dp, outward) | `γ < 1` (`n < 4k`) | Exact `A_4` | Wills Lemma 4.1 Beaten | Design / Certificate |
|---|---|---|---:|---:|---|---|---:|---|---|
| Phase 3 | **`[[104769, 26303, 4]]`** | `(16, 7)` | 47 | 26,350 | **`[0.996956320, 0.996956321]`** | **Yes (`4k − n = 443`)** | — (exact `d_Z = 4`) | **`m ≤ 146`** (`n < 2^{146}`) | [`uuv16_104769_26303.json`](data/msd_triorthogonal/phase3/designs/uuv16_104769_26303.json) / [`qc-msd-104769-26303-4.json`](data/msd_triorthogonal/phase3/qc-msd-104769-26303-4.json) |
| Phase 3 | **`[[26316, 6452, 4]]`** | `(14, 6)` | 39 | 6,491 | `[1.014060937, 1.014060938]` | No | — (exact `d_Z = 4`) | `m ≤ 124` (`n < 2^{124}`) | [`uuv14_26316_6452.json`](data/msd_triorthogonal/phase3/designs/uuv14_26316_6452.json) / [`qc-msd-26316-6452-4.json`](data/msd_triorthogonal/phase3/qc-msd-26316-6452-4.json) |
| Phase 3 | **`[[6625, 1567, 4]]`** | `(12, 5)` | 32 | 1,599 | `[1.039957637, 1.039957638]` | No | `61,158,793` | `m ≤ 102` (`n < 2^{102}`) | [`uuv12_6625_1567.json`](data/msd_triorthogonal/phase3/designs/uuv12_6625_1567.json) / [`qc-msd-6625-1567-4.json`](data/msd_triorthogonal/phase3/qc-msd-6625-1567-4.json) |
| Phase 2 | `[[6626, 1566, 4]]` | `(12, 5)` | 33 | 1,599 | `[1.040526995, 1.040526996]` | No | `60,998,241` | `m ≤ 102` (`n < 2^{102}`) | [`uuv12_6626_1566.json`](data/msd_triorthogonal/designs/uuv12_6626_1566.json) / [`qc-msd-6626-1566-4.json`](data/msd_triorthogonal/qc-msd-6626-1566-4.json) |
| Phase 2 | `[[6630, 1562, 4]]` | `(12, 5)` | 37 | 1,599 | `[1.042807208, 1.042807209]` | No | `60,366,607` | `m ≤ 100` (`n < 2^{100}`) | [`uuv12_6630_1562.json`](data/msd_triorthogonal/designs/uuv12_6630_1562.json) / [`qc-msd-6630-1562-4.json`](data/msd_triorthogonal/qc-msd-6630-1562-4.json) |

### Distance `d = 3` — One-Copy Four-Block Designs (Phases 1 & 4)

Outward-rounded 9-decimal enclosures of `γ = ln(n/k)/ln(3)`. Every comparison against `d = 3` baselines uses the exact integer inequality `n · k' < n' · k`.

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
   - **350 exact `d = 3` rows** (lowest `γ`: `[[3122, 974, 3]]`, `γ ∈ [1.060262851, 1.060262852]`). Strictly Pareto-dominated by **`[[3119, 977, 3]]`** (`3,037,906 < 3,050,194`), and strictly beaten by `[[6201, 1991, 3]]`, `[[12356, 4028, 3]]`, and `[[24656, 8112, 3]]`.
   - **98 exact `d = 4` rows** (lowest `γ`: `[[1675, 373, 4]]`, `γ ∈ [1.083456779, 1.083456780]`). Strictly beaten by all five Phase 2 & 3 `d = 4` factories (`[[104769, 26303, 4]]`: `39,078,837 < 44,057,525`).
2. **Jain–Wills–Singh (`arXiv:2610.06535v1`, Oct 2026):**
   - **TABLE V** (`tab:catalogue`, **220** pure-`T` rows: **149** exact `d = 3`, lowest `γ` `[[750, 210, 3]]`; **28** exact `d = 4`, lowest `γ` `[[1675, 373, 4]]`). Every certified `d = 3` factory at `n ≥ 798` beats all 149 TABLE V `d = 3` rows; all five `d = 4` factories beat all 28 TABLE V `d = 4` rows.
   - **TABLE III** (`tab:rates`): `d = 3` Haah–Hastings `[[863, 161, 3]]` (printed `γ = 1.528`) and `[[750, 210, 3]]` (printed `γ = 1.159`); `d = 4` Haah–Hastings `[[872, 152, 4]]` (printed `γ = 1.260`) and `[[429, 83, 4]]` (printed `γ = 1.185`).
3. **Wills (`arXiv:2608.24000v1`, Aug 2026 — Lemma 4.1 & Example 3.8):**
   - **Exact Lemma 4.1 `d = 4` crossings** (enumerating all **116,936** admissible `(h, w, r)` with `d = 4` across `m = 3..147` in exact big-integer arithmetic):
     - First sub-linear (`γ < 1`, `n < 4k`) Lemma 4.1 `d = 4` member: **`m = 143`** (`r = 70, h = w = 69`), `n = 8,916,565,431,386,116,972,933,720,953,000,607,596,392,106` (143 bits, `n > 2^{142}`), `γ ∈ [0.998491727, 0.998491728]`.
     - `[[104769, 26303, 4]]` beats every Lemma 4.1 `d = 4` member for **`m ≤ 146`**; first crossing at `(m=147, r=72, h=w=71)`, `n* = 142,545,455,021,342,250,411,747,215,775,448,588,613,177,496` (147 bits), `γ* ∈ [0.995477133, 0.995477134]`.
     - `[[26316, 6452, 4]]` beats all `m ≤ 124` (first crossing `m = 125`); `[[6625, 1567, 4]]` and `[[6626, 1566, 4]]` beat all `m ≤ 102` (first crossing `m = 103`); `[[6630, 1562, 4]]` beats all `m ≤ 100` (first crossing `m = 101`).
     - All **141** Hastings–Haah (Example 3.8) `d = 4` members in `m = 7..147` have strictly larger `γ` than every certified `d = 4` factory.
   - **Exact Lemma 4.1 `d = 3` emptiness:** **0** admissible Lemma 4.1 members have `d = 3` (verified exhaustively for `m = 3..104` and proved algebraically in [`docs/msd_triorthogonal_four_block_phase4_note.md`](docs/msd_triorthogonal_four_block_phase4_note.md)).

---

## One-Command Verification (`< 2` Minutes)

Requirements: POSIX shell, `sha256sum`, Python 3.10+ (standard library only — zero `pip` packages required), and any C11 compiler (`cc` — GCC or Clang).

```bash
./verify.sh
```

What `./verify.sh` checks (default `--threads 2`, ~95 seconds end-to-end):
1. **Manifest integrity:** `sha256sum -c CHECKSUMS` across every tracked file.
2. **Strict C11 build:** Compiles all 7 C11 verifiers (`msd_dz_enum.c`, `msd_mitm.c`, `msd_phase4_engine.c`, `msd_phase4_verify_hash.c`, `msd_phase4_verify_sort.c`, `msd_uuv_phase3_verify_hash.c`, `msd_uuv_phase3_verify_sort.c`) with `-std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all` into a temporary directory.
3. **Provenance & rendered note sync:** Checks all committed `provenance.files` SHA-256 digests and runs `--check` on all three Phase 2–4 note renderers.
4. **All 11 `d = 3` factories (Phases 1 & 4):** Reconstructs each factory from its compact design JSON, verifies Lemma 1 (`f ⊥ Q_S`), exact puncture identity (`G_1|_J = I_k`, `G_0|_J = 0`), exact `GF(2)` ranks, 100% of single & pair moments (plus 100% of all triple moments for `L ≤ 10`), exact raw-matrix weight-3 witness check, exact `columns_sha256`, and **both** independent C11 exact `d_Z = 3` + exact `A_3` engines (`msd_phase4_verify_hash` and `msd_phase4_verify_sort`, plus `msd_dz_enum` and `msd_mitm` for `L ≤ 10`).
5. **All 5 `d = 4` factories (Phases 2 & 3, including sub-linear `[[104769, 26303, 4]]`):** Verifies Lemma 1 monomial degree/parity bounds, runs independent C11 Engine 2 (`msd_uuv_phase3_verify_sort`, radix-bucketed sorted-array search, zero hash tables) on all 5 designs proving exact `rank(A|_P) = k`, `rank(G_0) = r_chk`, `G_0|_J = 0`, exhaustive `w_1 = w_2 = w_3 = 0`, `d_Z = 4`, and parent-level harmful weight-4 witness, plus C11 Engine 1 (`msd_uuv_phase3_verify_hash`, Bloom + open-addressing hash table) cross-check on `L = 12, 14` (with `--check-moments` at `L = 12`).
6. **Exact frontier & Wills Lemma 4.1 crossings:** Recomputes outward-rounded `γ` enclosures, exact integer cross-multiplications against all 1,522 live catalogue pure-`T` rows and all 220 TABLE V pure-`T` rows, and exact big-integer Wills Lemma 4.1 crossings across `m = 3..147`.

To also run C11 Engine 1 (`msd_uuv_phase3_verify_hash --check-moments`) on `L = 16` `[[104769, 26303, 4]]` (~10 minutes):

```bash
./verify.sh --full
```

---

## Repository Layout

- [`verify.sh`](verify.sh), [`verify.py`](verify.py) — Standalone one-command exact verification entrypoint.
- [`CHECKSUMS`](CHECKSUMS) — SHA-256 manifest of all tracked repository files.
- [`LICENSE`](LICENSE) — MIT License with upstream attributions.
- [`docs/`](docs/) — Technical notes for all four phases:
  - [`msd_triorthogonal_four_block_note.md`](docs/msd_triorthogonal_four_block_note.md) (Phase 1: `d = 3`, `L = 6..9`)
  - [`msd_triorthogonal_uuv_d4_note.md`](docs/msd_triorthogonal_uuv_d4_note.md) (Phase 2: `d = 4`, `L = 12`)
  - [`msd_triorthogonal_uuv_phase3_note.md`](docs/msd_triorthogonal_uuv_phase3_note.md) (Phase 3: sub-linear `d = 4`, `L = 12, 14, 16`)
  - [`msd_triorthogonal_four_block_phase4_note.md`](docs/msd_triorthogonal_four_block_phase4_note.md) (Phase 4: `d = 3`, `L = 10..13`)
- [`src/qc_lab/`](src/qc_lab/) — Exact pure-Python `GF(2)` and rational-interval modules (`msd_triorthogonal.py`, `msd_uuv.py`).
- [`scripts/`](scripts/) — C11 exact verifiers, C11 search engines, certificate generators, Lemma 4.1 crossing calculator, and deterministic note renderers.
- [`data/msd_triorthogonal/`](data/msd_triorthogonal/) — Compact design JSONs, exact JSON certificates, matrix sidecars, pinned frontier snapshot, and Lemma 4.1 crossing tables for Phases 1–4.

---

## Scope & Certified Property

All certificates establish the exact `Z`-distance of the pure-`T` factory:
`d_Z = min { wt(e) : e ∈ GF(2)^n, G_0 e = 0, G_1 e ≠ 0 }`,
the minimum weight of an input `Z` fault set that passes every check (`G_0 e = 0`, accepted) and flips at least one output (`G_1 e ≠ 0`, harmful), which is the distance `d` governing `γ = ln(n/k)/ln(d)` and output infidelity `A_d p^d + O(p^{d+1})`. The `X`-distance of the associated CSS code plays no role in pure-`T` magic-state distillation and is not claimed or computed.
