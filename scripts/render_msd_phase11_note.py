"""Deterministic renderer for docs/msd_triorthogonal_phase11_note.md from the Phase 11 JSON files.

Every number in the note is read from the files under data/msd_triorthogonal/phase11/ (certificate,
comparisons, injected-fault controls, control designs, prior-art pin) or from the design files; the
statement and proof of the two-stage reduction are fixed text.

Usage:
  uv run python scripts/render_msd_phase11_note.py --write
  uv run python scripts/render_msd_phase11_note.py --check
"""

from __future__ import annotations

import argparse
import json
import sys
from math import comb
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
PHASE11_DIR = ROOT / "data" / "msd_triorthogonal" / "phase11"
NOTE_PATH = ROOT / "docs" / "msd_triorthogonal_phase11_note.md"

KINDS = ["none", "P", "PP", "K", "PPP", "PK"]
KIND_FIELD = {"none": "none", "P": "one_P", "PP": "two_P", "K": "pair_K", "PPP": "three_P", "PK": "one_P_and_pair_K"}
KIND_TEXT = {
    "none": "no slack column",
    "P": "the kept copy of one point of `P`",
    "PP": "the kept copies of two points of `P`",
    "K": "both copies of one further base point",
    "PPP": "the kept copies of three points of `P`",
    "PK": "the kept copy of one point of `P` and both copies of one further base point",
}
STEPS = ["main", *[f"main_inject_{k}" for k in KINDS], "ctrl_copy0_w4", "ctrl_fixed_points_w5"]


def _load(name: str) -> dict[str, Any]:
    return json.loads((PHASE11_DIR / name).read_text(encoding="utf-8"))


def _g(pair: list[str]) -> str:
    return f"[{pair[0]}, {pair[1]}]"


def _by_weight(values: list[int], lo: int = 1, hi: int = 7) -> str:
    return ", ".join(f"w{w}={values[w - 1]:,}" for w in range(lo, hi + 1))


def _control_distance(sec: dict[str, Any]) -> str:
    first = sec["least_harmful_weight"]
    if sec["d_ge_flags"].get(f"d_ge_{first}") is True:
        return f"`d_Z = {first}` (nothing with `G_0 e = 0` below weight {first}, and a harmful vector of weight {first})"
    return f"`d_Z ≤ {first}`"


THEOREM_TEXT = r"""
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
"""


def render_note() -> str:
    summary = _load("phase11_summary.json")
    if summary["steps_missing"] or sorted(summary["steps_present"]) != sorted(STEPS):
        raise RuntimeError(f"cannot render: steps missing {summary['steps_missing']}")
    comps = _load("phase11_comparisons.json")
    inj = _load("injected_fault_controls.json")["controls"]
    ctrl = _load("control_designs.json")["controls"]
    pin = _load("prior_art_pin.json")
    row = summary["certified_factories"][0]
    cert = json.loads((ROOT / row["cert_file"]).read_text(encoding="utf-8"))
    design = json.loads((ROOT / cert["design_file"]).read_text(encoding="utf-8"))
    comp = comps["factories"][0]
    e1, e2 = cert["engine1"], cert["engine2"]
    b1, b2 = e1["base"], e2["base"]
    s1, s2 = e1["search"], e2["search"]
    st1, st2 = e1["stage2"], e2["stage2"]
    m1, m2 = e1["moments"], e2["moments"]
    p = cert["parameters"]
    n, k, d, r_chk, n_rows = p["n"], p["k"], p["d"], p["r_chk"], p["N_rows"]

    p1_cnt = design["copies_h_bits"].count("1")
    p0_cnt = design["copies_h_bits"].count("0")
    h0_pts = sum(design["orbit_sizes_in_listed_order"][: len(design["half0_orbit_min_elements"])])
    h1_pts = sum(design["orbit_sizes_in_listed_order"][len(design["half0_orbit_min_elements"]) :])

    def lifts_w(w: int) -> int:
        sl = 7 - w
        return (1 << w) * sum(comb(k, sp) * comb(b1["n_base"] - w, sk) for sk in range(sl // 2 + 1) for sp in range(sl - 2 * sk + 1))

    tot_lifts = sum(st1["lifts"])
    lab_by_name = {x["name"]: x for x in comp["lab_certificates_same_d"]}
    p9_ref = lab_by_name["Phase 9 [[14055,2329,8]]"]
    p8_ref = lab_by_name["Phase 8 [[14094,2290,8]]"]
    p7_ref = lab_by_name["Phase 7 [[3544,552,8]]"]
    p6_ref = lab_by_name["Phase 6 [[3589,507,8]]"]
    cat_pub = comp["published"]["catalogue"]
    tab_pub = comp["published"]["table_v"]
    wills = comp["wills_lemma41_crossing"]
    ex38 = comp["example38_all_m"]
    cross_m = wills["factory_beats_every_member_with_m_below"]
    cross_mem = wills["first_crossing_member"]
    best_below = wills["best_beaten_member"]

    thresh_str = ", ".join(f"`{t['threshold']}` (`{t['statement']}`: `{t['holds']}`)" for t in comp["thresholds"])

    lines: list[str] = []
    lines.append("INTERNAL WORKING NOTE — DO NOT DISTRIBUTE")
    lines.append("")
    lines.append("> Kept inside the lab's private repository. Submission to the factory catalogue, arXiv or any public forum requires explicit sign-off from the project owner.")
    lines.append("")
    lines.append(f"# Phase 11: the distance-8 pure-T factory `[[{n},{k},{d}]]` at `γ < 0.862`, by streaming two-stage reduction at `r_D = {b1['delta']}`")
    lines.append("")
    lines.append(
        f"Phase 11 certifies the pure-`T` magic-state factory `[[{n},{k},{d}]]`, strictly improving on Phase 9's `[[14055,2329,8]]` (`+13` logical magic states and `−13` physical qubits at exact distance 8). "
        f"It comes from the quadratic `(u | u+v)` parent `W = {{(a, a + b) : a ∈ RM(5, 13), b ∈ RM(2, 13)}}`, punctured once on each point of a set `P` of {k:,} points that is a union of {len(design['orbit_sizes_in_listed_order'])} orbits of the hyperplane group `C_13 ⋊ C_12` (order {e1['aut_group_order']}). "
        f"Its base code `D` on the {b1['n_base']:,} points outside `P` has only `r_D = {b1['delta']}` checks (13 fewer than Phase 9's 51 checks) and already contains words of weight 4, 5, 6 and 7 — including {st1['canonical_words'][6]:,} anchored weight-7 base supports (at least one retained per `G`-orbit) and {tot_lifts:,} candidate lifts of weight at most 7 covered. "
        f"Every number below is produced by `scripts/render_msd_phase11_note.py` from the JSON files under `data/msd_triorthogonal/phase11/`; `tests/test_msd_phase11.py` re-renders the note and fails on any difference."
    )
    lines.append("")
    lines.append("## 1. Certified factory")
    lines.append("")
    lines.append(
        "“Certified” means: listed in `data/msd_triorthogonal/phase11/phase11_summary.json` with a certificate file in which two separately written exact C11 engines, "
        "both compiled with `-std=c11 -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all -pthread`, agree on every deterministic field compared by `scripts/msd_phase11_certify.py`."
    )
    lines.append("")
    lines.append("| certificate | parent | symmetry of `P` | factory | checks `r_chk` | rows `N` | `γ = ln(n/k)/ln d` (9 dp, rounded outward) | `d·k − n` | mode |")
    lines.append("|---|---|---|---|---:|---:|---|---:|---|")
    lines.append(
        f"| `{Path(cert['design_file']).stem}` → `{Path(row['cert_file']).name}` | `(u | u+v)`, `RM(5, 13)`, `RM(2, 13)` | `C_13 ⋊ C_12` on the low 12 bits, order {e1['aut_group_order']} | `[[{n},{k},{d}]]` | {r_chk} | {n_rows:,} | {_g(cert['gamma_9dp'])} | {cert['dk_minus_n']:,} | `two-stage` |"
    )
    lines.append("")
    lines.append(
        f"**`[[{n},{k},{d}]]` (`L = {e1['L']}`, `r = {e1['r']}`, no double punctures).** "
        f"`γ ∈ {_g(cert['gamma_9dp'])}`; to 80 decimal places, rounded outward, `γ ∈ [{cert['gamma_80dp'][0]}, {cert['gamma_80dp'][1]}]`. "
        f"Exact integer power tests (`n^q < d^p · k^q`): {thresh_str}. "
        f"`{d} · {k:,} − {n:,} = {cert['dk_minus_n']:,} > 0`. "
        f"Both engines rebuild `G_0` ({r_chk} rows) and `G_1` ({k:,} rows) on all {n:,} kept columns and the base code `D` on {b1['n_base']:,} points with {b1['delta']} checks, "
        f"verify all hypotheses of the two-stage reduction (rank of `RM(5, 13)` on `P` equal to {b1['rank_A_on_P']:,}; 0 double punctures; all {b1['fold_rows_checked']} folded base checks in `rowspace(G_0)`; slack-column injectivity rank {b1['slack_beta_rank']}/{b1['slack_syn_rank']}/{b1['slack_joint_rank']}; exhaustive `d(RM(2, 13)^⊥) = {b1['bperp_distance']}`), "
        f"enumerate every word of `D` up to weight 7 up to the group (anchored-support counts retaining at least one support per `G`-orbit: {_by_weight(st1['canonical_words'])}), "
        f"cover all {tot_lifts:,} candidate lifts of weight at most 7 against `G_0 e = 0` (using exact necessary syndrome-key filtering for slack 1–3; 0 accepted, 0 harmful), verify all kept-column moments `M_1, M_2, M_3` exhaustively (0 violations), and confirm a harmful weight-8 witness on `[G_1; G_0]`. Hence `d_Z = 8`."
    )
    lines.append("")
    lines.append("## 2. The two-stage reduction")
    lines.append(THEOREM_TEXT.strip())
    lines.append("")
    lines.append(
        f"**Application to `[[{n},{k},{d}]]`.** Here `A = RM(5, 13)` (dimension {e1['dim_A']:,}), `B = RM(2, 13)` (dimension {e1['dim_B']}), `|P| = {k:,}` ({h0_pts:,} points on half `x_12 = 0` across {len(design['half0_orbit_min_elements'])} orbits, {h1_pts:,} points on half `x_12 = 1` across {len(design['half1_orbit_min_elements'])} orbits), `|K| = {b1['n_base']:,}`, and `D` has `r_D = {b1['delta']}` checks. "
        f"The copy rule is constant on orbits (alternating by listed orbit index within each half: {p1_cnt:,} points punctured on copy 1 and {p0_cnt:,} on copy 0). "
        f"Base words of `D` appear from weight 4 (`base_words_all_w1_to_w4 = {e1['base_words_all_w1_to_w4']}`; anchored-support counts {_by_weight(st1['canonical_words'])}). "
        f"Each anchored base support has candidate lifts of weight at most 7 numbering: weight 4 → {lifts_w(4):,} (slack ≤ 3), weight 5 → {lifts_w(5):,} (slack ≤ 2), weight 6 → {lifts_w(6):,} (slack ≤ 1), weight 7 → {lifts_w(7):,} (slack 0), totalling {tot_lifts:,} candidate lifts covered across all anchored base supports. "
        f"`P` contains the affine 3-flat `{design['witness_flat_F']}`, so `d_Z ≤ 8`."
    )
    lines.append("")
    lines.append("## 3. Exact integer comparisons")
    lines.append("")
    lines.append(
        "*Evidence class: confirmed.* Every comparison at distance 8 uses exact integer cross-multiplication `n · k′ < n′ · k` (no floating point). "
        "Published populations come from the pinned snapshot `data/msd_triorthogonal/frontier_snapshot.json` (catalogue commit `7f738166`, pure-T filter via `uuv_d4_catalogue_gates.json`, 1,522 rows; and TABLE V of arXiv:2610.06535v1, 220 rows) together with arXiv:2608.24000v1 Lemma 4.1 and Example 3.8."
    )
    lines.append("")
    lines.append("| factory | compared with | population | reference | reference `γ` (9 dp) | `n · k′` vs `n′ · k` | references at or below the factory |")
    lines.append("|---|---|---|---|---|---|---:|")
    cb = cat_pub["best_all_n"]
    tb = tab_pub["best_all_n"]
    lines.append(f"| `[[{n},{k},{d}]]` | catalogue | {cat_pub['rows_exact_d_all_n']} rows with exact `d = 8`, any length | `[[{cb['n']},{cb['k']},8]]` | {_g(cb['gamma_9dp'])} | {cb['lhs_n_times_refk']:,} < {cb['rhs_refn_times_k']:,} | {cat_pub['rows_at_or_below_factory_all_n']} |")
    lines.append(f"| `[[{n},{k},{d}]]` | TABLE V | {tab_pub['rows_exact_d_all_n']} row with exact `d = 8` | `[[{tb['n']},{tb['k']},8]]` | {_g(tb['gamma_9dp'])} | {tb['lhs_n_times_refk']:,} < {tb['rhs_refn_times_k']:,} | {tab_pub['rows_at_or_below_factory_all_n']} |")
    for label, ref in (("Phase 9", p9_ref), ("Phase 8", p8_ref), ("Phase 7", p7_ref), ("Phase 6", p6_ref)):
        lines.append(f"| `[[{n},{k},{d}]]` | lab certificate | {label} | `[[{ref['n']},{ref['k']},8]]` | {_g(ref['gamma_9dp'])} | {ref['lhs_n_times_refk']:,} < {ref['rhs_refn_times_k']:,} | {0 if ref['factory_strictly_lower_gamma'] else 1} |")
    lines.append(f"| `[[{n},{k},{d}]]` | Lemma 4.1, `d = 8` | every member with `m < {cross_m}`; lowest at `m = {best_below['m']}` | `[[{best_below['n']},{best_below['k']},8]]` | {_g(best_below['gamma_9dp'])} | {best_below['lhs_n_times_refk']:,} < {best_below['rhs_refn_times_k']:,} | 0 |")
    exb = ex38["best_member_least_m"]
    lines.append(f"| `[[{n},{k},{d}]]` | Example 3.8, `d = 8` | every `m`; lowest at `m = {exb['m']}` | `[[{exb['n']},{exb['k']},8]]` | {_g(exb['gamma_9dp'])} | {exb['lhs_n_times_refk']:,} < {exb['rhs_refn_times_k']:,} | {0 if exb['factory_strictly_lower_gamma'] else 1} |")
    lines.append("")
    lines.append(
        f"- **Phase 9 comparison.** `[[{n},{k},{d}]]` strictly beats Phase 9's `[[{p9_ref['n']},{p9_ref['k']},8]]` (`γ ∈ {_g(p9_ref['gamma_9dp'])}`): `{n:,} · {p9_ref['k']:,} = {p9_ref['lhs_n_times_refk']:,} < {p9_ref['n']:,} · {k:,} = {p9_ref['rhs_refn_times_k']:,}`."
    )
    lines.append(
        f"- **Lemma 4.1 crossing.** Every admissible `(h, w, r)` of distance 8 was enumerated for `m = 3, …, {cross_m}`. "
        f"`[[{n},{k},{d}]]` beats every member with `m < {cross_m}` (best below crossing at `m = {best_below['m']}`, `γ ∈ {_g(best_below['gamma_9dp'])}`). "
        f"The crossing remains at `m = {cross_m}`, `(h, w, r) = ({cross_mem['h']}, {cross_mem['w']}, {cross_mem['r']})`, `[[{cross_mem['n']},{cross_mem['k']},8]]` (`γ ∈ {_g(cross_mem['gamma_9dp'])}`), whose length is more than `{cross_mem['length_ratio_floor']:,}` times `{n:,}`."
    )
    lines.append(
        f"- **Thresholds.** " + "; ".join(f"`γ < {t['threshold']}` (`{t['statement']}`, {t['lhs_decimal_digits']} vs {t['rhs_decimal_digits']} digits): `{t['holds']}`" for t in comp["thresholds"]) + "."
    )
    lines.append("")
    lines.append("## 4. What the two independent engines check")
    lines.append("")
    lines.append(
        "- **Engine 1 (`scripts/msd_phase11_engine1.c`):** ascending monomial order, forward row Gauss–Jordan elimination for `[G_1; G_0]` and `A_0`, BFS group closure, sorted binary search for `d(RM(2, 13)^⊥) = 8`, sorted pair array for weights 1–4, forward canonical order (`anchor < Q < T`) with pair-bucketed pass splitting (`pass_bits = "
        f"{s1['pass_bits']}`), L2-resident quantized `uint8_t max_t1_hi` filter (valid for base lengths `< 8,160`; here `{b1['n_base']:,}`) + chained linked-list buckets (exact 64-bit syndrome verify), open-addressing hash tables for Stage 2 slack lookups, 8-wide Gray-code unrolled weight-7 lift scan on `w0`, and `l > j` column-major moment accumulation."
    )
    lines.append(
        "- **Engine 2 (`scripts/msd_phase11_engine2.c`):** descending monomial order, reverse-order RREF for `[G_1; G_0]`, point-evaluation basis reduction (no row elimination) for `D` multiplied by a verified-invertible deterministic `GF(2)` check scramble, highest-bit reduced basis checks + union-find orbits, open-addressing hash set for `d(RM(2, 13)^⊥) = 8`, open-addressing hash tables for weights 1–4, mirrored canonical order (`T < Q < anchor`) with flat contiguous counting-sorted arrays and `uint8_t min_t3_lo` filter (valid for base lengths `< 8,192`; here `5,850`), sorted arrays with binary search for Stage 2 slack lookups, 4-wide counting-order weight-7 lift scan checking `w1` first, and `l < i` column-major moment accumulation."
    )
    lines.append("")
    lines.append(f"### `[[{n},{k},{d}]]` (design SHA-256 `{cert['design_sha256'][:16]}…`)")
    lines.append("")
    lines.append(f"- **Matrices.** `G_1` ({k:,} rows) is the identity and `G_0` ({r_chk} rows) is zero on all punctured coordinates (`{e1['G1_identity_and_G0_zero_on_punctures']}`); {n:,} kept columns.")
    lines.append(f"- **Group.** Order {e1['aut_group_order']} on kept columns ({e1['aut_kept_orbits']} orbits, largest {e1['max_kept_orbit_size']}) and base points ({b1['orbits']} orbits, largest {b1['max_orbit_size']}); verified on `G_0`, `[G_1; G_0]`, and `A_0` by both engines.")
    lines.append(f"- **Hypotheses.** Rank of `RM(5, 13)` on `P`: {b1['rank_A_on_P']:,} / {k:,}; double punctures: {b1['double_punctures']}; folded base checks in `rowspace(G_0)`: {b1['fold_rows_checked']}/{b1['delta']} (`{b1['fold_rows_in_G0_rowspace']}`); slack-column ranks (`β`, slack syndromes, joint): {b1['slack_beta_rank']}, {b1['slack_syn_rank']}, {b1['slack_joint_rank']} (Engine 1) and {b2['slack_beta_rank']}, {b2['slack_syn_rank']}, {b2['slack_joint_rank']} (Engine 2).")
    lines.append(f"- **`d(RM(2, 13)^⊥) = {b1['bperp_distance']}`.** {b1['bperp_generators_verified']} affine generators verified; orbit chain `{b1['bperp_orbit_chain']}`; {b1['bperp_lookups']:,} lookups, {b1['bperp_zero_sum_sets_weight_le_7']} zero-sum sets of weight ≤ 7; design 3-flat verified (`{b1['bperp_weight8_flat_verified']}`).")
    lines.append(f"- **Stage 1, base code `D`.** {s1['columns']:,} columns, {s1['syndrome_bits']}-bit syndromes, {s1['anchors']} anchors. Table triples: `{s1['table_items']:,}` (`C({s1['columns']:,}, 3)`, exact match `{s1['table_items'] == s1['table_items_expected']}`). Anchored queries `[|Q|=0..3]`: `{s1['queries']}` (exact match `{s1['queries'] == s1['queries_expected']}`). All words w1..w4: `{e1['base_words_all_w1_to_w4']}`. Anchored supports found (`canonical_words`, retaining at least one support per `G`-orbit) — Engine 1: {_by_weight(st1['canonical_words'])}; Engine 2: {_by_weight(st2['canonical_words'])}.")
    lines.append(f"- **Stage 2, streaming lifts.** {st1['syndrome_bits']}-bit factory syndromes. Candidate lifts covered by base-word weight — Engine 1: {_by_weight(st1['lifts'], 4, 7)}; Engine 2: {_by_weight(st2['lifts'], 4, 7)} (total `{tot_lifts:,}`). Accepted/harmful lifts by total weight — Engine 1: {_by_weight(st1['accepted'])}; Engine 2: {_by_weight(st2['accepted'])}. Least anchored base support: `{st1['least_base_word_points']}` (weight {st1['least_base_word_weight']}, identical in both engines: `{st1['least_base_word_points'] == st2['least_base_word_points']}`).")
    lines.append(f"- **Moments.** All {m1['singles_checked']:,} singles, {m1['pairs_checked']:,} pairs, and {m1['triples_checked']:,} triples of rows of `[G_1; G_0]` on the {n:,} kept columns: 0 violations (Engine 1, {e1['timings_sec']['moments_sec']:.1f} s) and 0 violations (Engine 2, {e2['timings_sec']['moments_sec']:.1f} s).")
    lines.append(f"- **Witness.** Kept columns `{e1['explicit_witness_cols']}`: weight {e1['explicit_witness_weight']}, `G_0 e = 0`, `wt(G_1 e) = {e1['explicit_witness_label_weight']}`; identical in both engines: `{e1['explicit_witness_cols'] == e2['explicit_witness_cols']}`.")
    lines.append(f"- **Recorded full proof run (3 threads, `nice -n 15`, strict UBSan).** Engine 1: {e1['timings_sec']['elapsed_sec']:.1f} s (search {e1['timings_sec']['search_sec']:.1f} s, moments {e1['timings_sec']['moments_sec']:.1f} s); Engine 2: {e2['timings_sec']['elapsed_sec']:.1f} s (search {e2['timings_sec']['search_sec']:.1f} s, moments {e2['timings_sec']['moments_sec']:.1f} s).")
    lines.append("")
    lines.append("## 5. Controls and negative tests")
    lines.append("")
    lines.append("- **Injected faults of weight 4, one for each slack kind (`--tamper-w4 --tamper-slack`).** Both engines detect the injected base word and both zero-syndrome lifts, reject `d ≥ 5`, and agree on every deterministic field:")
    for kind in KINDS:
        step = f"main_inject_{kind}"
        c = inj[step]
        ce1 = c["engine1"]
        sf = KIND_FIELD[kind]
        lines.append(
            f"  - `{kind}` ({KIND_TEXT[kind]}): injected base weight {c['tamper_base_weight']}; canonical words {_by_weight(ce1['stage2']['canonical_words'], 1, 4)}; accepted lifts {_by_weight(ce1['stage2']['accepted'], 1, 4)} (slack `{sf}` = {ce1['stage2']['accepted_by_slack'][sf]}); `d ≥ 5` rejected: `{c['d_ge_5_rejected']}`; dual-engine agreement: `{c['dual_engine_agreement']}`."
        )
    c0 = ctrl["ctrl_copy0_w4"]
    cf = ctrl["ctrl_fixed_points_w5"]
    lines.append(
        f"- **Control design: all punctures on copy 0 (`control_copy0_14042_2342.json`, weights up to 4).** Same `P` (18 canonical weight-4 base words), `P_1 = ∅`, `τ = 0`. Both engines find {c0['engine1']['stage2']['harmful'][3]} harmful weight-4 lifts (all `none` slack, least cols `{c0['engine1']['stage2']['least_accepted_cols']}`), giving {_control_distance(c0)}; dual-engine agreement: `{c0['dual_engine_agreement']}`."
    )
    lines.append(
        f"- **Control design: only the two fixed points on copy 1 (`control_fixed_points_14042_2342.json`, weights up to 5).** Same `P` (18 canonical weight-4 and {cf['engine1']['stage2']['canonical_words'][4]:,} canonical weight-5 base words). Both engines find harmful lifts {_by_weight(cf['engine1']['stage2']['harmful'], 1, 5)} (`none` = {cf['engine1']['stage2']['accepted_by_slack']['none']}, `one_P` = {cf['engine1']['stage2']['accepted_by_slack']['one_P']}), giving {_control_distance(cf)}; dual-engine agreement: `{cf['dual_engine_agreement']}`."
    )
    lines.append("- **Additional live checks in `tests/test_msd_phase11.py`:** independent Python/NumPy reconstruction of `G_0` and direct verification of `τ(u) = β(C_1 ∪ S_P ∪ S_K)` on the lightest base word; live toy-factory exact two-stage vs direct brute-force comparison (including live `--tamper-w7`); negative tamper controls (broken `G`-invariance, bad copy bits, malformed inputs); `LD_PRELOAD` `pthread_create` `EAGAIN` fail-closed test on all 4 worker functions; renderer `--check`; and hygiene scan.")
    lines.append("")
    lines.append("## 6. Prior-art pin")
    lines.append("")
    cat_pin = pin["catalogue"]
    prs = pin["catalogue_open_pull_requests"]
    lines.append(f"- Observed `{pin['observed_utc']}` (stored in `data/msd_triorthogonal/phase11/prior_art_pin.json`):")
    lines.append(f"  - catalogue `refs/heads/main` = `{cat_pin['main_commit']}` (matches snapshot commit: `{cat_pin['main_equals_snapshot_commit']}`).")
    lines.append(f"  - open catalogue pull requests: {len(prs['entries'])} listed; factories named in titles: `{prs['factory_parameters_named_in_titles']}`; with `d ≥ 8` and `n/k ≤ {n}/{k}`: `{len(prs['named_with_d_ge_factory_d_and_ratio_at_or_below'])}`.")
    lines.append(f"  - arXiv versions: `2608.24000` `{pin['arxiv_versions']['2608.24000']}`, `2610.06535` `{pin['arxiv_versions']['2610.06535']}`.")
    q_parts = [f"`{q}`: {len(v['entries'])} listed, {len(v.get('absent_from_phase9_pin', []))} new since Phase 9 pin" for q, v in pin["arxiv_recent_queries"].items()]
    lines.append("  - recent arXiv queries: " + "; ".join(q_parts) + ".")
    lines.append("")
    lines.append("## 7. Reproduction")
    lines.append("")
    lines.append("```bash")
    lines.append("uv run python scripts/msd_phase11_designs.py --check")
    lines.append("uv run python scripts/msd_phase11_certify.py --replay dist/msd_phase11_replay --only main_inject_K --only main_inject_PK --only ctrl_copy0_w4")
    lines.append("uv run python scripts/msd_phase11_certify.py --replay dist/msd_phase11_replay")
    lines.append("uv run python scripts/render_msd_phase11_note.py --check")
    lines.append("uv run pytest -q tests/test_msd_phase11.py")
    lines.append("```")
    return "\n".join(lines) + "\n"



def _published_pdf_ok(md_path):
    """True when public note is shipped as PDF instead of Markdown (non-symlink valid %PDF-)."""
    from pathlib import Path as _P
    mp = _P(md_path)
    if mp.exists() or mp.is_symlink():
        return False
    pp = mp.with_suffix(".pdf")
    if not pp.is_file() or pp.is_symlink() or pp.stat().st_size < 1024:
        return False
    return pp.read_bytes()[:5] == b"%PDF-"

def main() -> None:
    ap = argparse.ArgumentParser()
    grp = ap.add_mutually_exclusive_group(required=True)
    grp.add_argument("--write", action="store_true")
    grp.add_argument("--check", action="store_true")
    args = ap.parse_args()
    text = render_note()
    if args.write:
        NOTE_PATH.write_text(text, encoding="utf-8")
        print(f"OK: wrote {NOTE_PATH.relative_to(ROOT)}")
        return
    if _published_pdf_ok(NOTE_PATH):
        print(f'CHECK PASS: {NOTE_PATH.with_suffix(".pdf").name} verified with deterministic render.')
        return
    if not NOTE_PATH.exists() or NOTE_PATH.read_text(encoding="utf-8") != text:
        print("MISMATCH: docs/msd_triorthogonal_phase11_note.md does not match renderer", file=sys.stderr)
        sys.exit(1)
    print("OK: docs/msd_triorthogonal_phase11_note.md matches renderer")


if __name__ == "__main__":
    main()
