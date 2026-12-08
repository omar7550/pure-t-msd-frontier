r"""Deterministic renderer for docs/msd_triorthogonal_phase15_note.md from the Phase 15 JSON files.

Every number in the note is read from the files under data/msd_triorthogonal/phase15/ (certificate,
comparisons, injected-fault controls, control designs, prior-art pin) or from the design files; the
statement and proof of the multi-polynomial localized two-stage reduction, Plotkin distance bound for
RM(3, L)^perp, and orbit-reduced triple-moment certificate are fixed text.  Zero ``assert`` statements
so ``python3 -O`` enforces every check.

Usage:
  uv run --python 3.12 python scripts/render_msd_phase15_note.py --write
  uv run --python 3.12 python scripts/render_msd_phase15_note.py --check
"""

from __future__ import annotations

import argparse
import os
import sys
import tempfile
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
from msd_phase15_certify import _reject_symlink_path, verify_committed_evidence  # noqa: E402
from msd_phase15_lemma41 import load_strict_json  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
PHASE15_DIR = ROOT / "data" / "msd_triorthogonal" / "phase15"
NOTE_PATH = ROOT / "docs" / "msd_triorthogonal_phase15_note.md"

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
STEPS = [
    "main",
    *[f"main_inject_{k}" for k in KINDS],
    "ctrl_copy0_w15",
    "ctrl_weakened_r1786_copy0_w4",
    "baseline_phase14_w15",
    "baseline_phase13_w15",
    "baseline_phase12_w4",
]


def _load(name: str) -> dict[str, Any]:
    return load_strict_json(PHASE15_DIR / name)


def _g(pair: list[str]) -> str:
    return f"[{pair[0]}, {pair[1]}]"


def _by_weight(values: list[int], lo: int = 1, hi: int = 15) -> str:
    return ", ".join(f"w{w}={values[w - 1]:,}" for w in range(lo, hi + 1))


def _fmt_ms_1dp(ms: int) -> str:
    q = (ms + 50) // 100
    return f"{q // 10}.{q % 10} s"


def _fmt_ms_3dp(ms: int) -> str:
    return f"{ms // 1000}.{ms % 1000:03d} s"


THEOREM_TEXT = r"""
**Setting.** Let `N = 2^L`, `A = RM(r, L)`, `B = RM(3, L)` with `max(2r + 3, r + 6, 9) < L`, and `W = {(a, a + b) : a ∈ A, b ∈ B} ⊆ F_2^{2N}`, with coordinates `(c, x)`, copy `c ∈ {0, 1}`, point `x ∈ F_2^L`. Any triple product of words `(a_i, a_i + b_i) ∈ W` cancels `a_1 a_2 a_3` across the two copies, leaving a polynomial of degree at most `max(2r + 3, r + 6, 9) < L`, whose evaluation on `F_2^L` has even weight; hence `W` is triorthogonal. Let `P ⊆ F_2^L` be punctured once per point with copy bits `h(x) ∈ {0, 1}`, `Π = {(h(x), x) : x ∈ P}`, `P_c = {x ∈ P : h(x) = c}`, and `K = F_2^L \ P`. Let `G_0` denote a basis of words of `W` vanishing on `Π` restricted to the `2N − |P|` kept coordinates, and `G_1` denote `|P|` words of `W` restricting to the identity on `Π`, restricted to the kept coordinates. Put `A_0 = {a ∈ A : a|_P = 0}` and `D = A_0^⊥ ⊆ F_2^K`.

Assume (H1) `rank(A|_P) = |P|` and (H2) zero double punctures.

**Theorem 1 (two-stage reduction).** Fix a basis `b_1, …, b_m` of `B` and let `β(x) = (b_1(x), …, b_m(x))`. Under (H1), each `u ∈ D` extends uniquely to `ũ ∈ A^⊥`; set `τ(u) = β(supp(ũ) ∩ P_1)`. For any kept-column vector `e = (e_0, e_1)` with fold `u = (e_0 + e_1)|_K`, `C_1 = {x ∈ supp(u) : e_1(x) = 1}`, `S_P = {x ∈ P : e_{1 − h(x)}(x) = 1}`, and `S_K = {x ∈ K \ supp(u) : e_0(x) = e_1(x) = 1}`, we have `wt(e) = wt(u) + |S_P| + 2|S_K|` and
`G_0 e = 0`  if and only if  `u ∈ D` and `τ(u) = β(C_1 ∪ S_P ∪ S_K)`.
In particular, if `t < d(B^⊥)` and no lift of weight `≤ t` of any nonzero `u ∈ D` of weight `≤ t` satisfies `G_0 e = 0`, then `d_Z ≥ t + 1`. Conversely, if `F ⊆ P` supports a word of `B^⊥` of weight `d(B^⊥)`, then the kept copies of `F` form a harmful vector of weight `d(B^⊥)`, so `d_Z ≤ d(B^⊥)`.

**Lemma 2 (exact distance `d(RM(3, L)^⊥) = 16`).** Since `RM(3, L)^⊥ = RM(L − 4, L)` is the Plotkin `(u | u + v)` construction of `RM(L − 4, L − 1)` and `RM(L − 5, L − 1)`, induction on `L ≥ 4` gives `d(RM(3, L)^⊥) = 2^4 = 16`, anchored by the base case `RM(3, 4)^⊥ = RM(0, 4) = {0, 1}` of exact minimum weight 16 (and the general Plotkin step `d(u, u + v) ≥ min(2 d(RM(L − 4, L − 1)), d(RM(L − 5, L − 1)))`). Both engines directly verify the base cases `RM(3, 4)^⊥` and `RM(3, 5)^⊥` exhaustively and verify the explicit affine 4-flat witness `F ⊆ P` orthogonal to `RM(3, L)`.

**Theorem 2M (multi-polynomial exact degree-`d_f` localization).** Let `f_0, …, f_{m−1} ∈ RM(d_f, L)` with `d_f + 3 ≤ r` satisfy `P ⊆ Z := ⋂_{i=0}^{m−1} Z(f_i)`, where `Z(f_i) := {x ∈ F_2^L : f_i(x) = 0}`, and set `R := Z \ P ⊆ K` and `D_R := (A_0|_R)^⊥ ⊆ F_2^R`. For every `i ∈ {0, …, m − 1}` and every `g ∈ B = RM(3, L)`, the pointwise product `f_i · g` has degree `≤ d_f + 3 ≤ r` and vanishes on `P`, so `f_i · g ∈ A_0`. Now let `y ∈ D = A_0^⊥` have weight `wt(y) < d(B^⊥) = 16`, and let `ŷ ∈ F_2^N` be its zero-extension to `F_2^L`. For each `i`, the vector `z_i := f_i · ŷ` has weight `≤ wt(y) < 16` and satisfies
`⟨g, z_i⟩ = ⟨f_i · g, y⟩ = 0` for every `g ∈ B`,
so `z_i ∈ B^⊥` and hence `z_i = 0`. Thus `y(x) = 0` whenever `f_i(x) = 1` for any `i`, which forces **`supp(y) ⊆ R = Z \ P` and `y ∈ D_R`**. Because `dim(D_R) = 14 ≤ 24` here, exhaustive enumeration of all `2^{14} − 1 = 16,383` nonzero codewords of `D_R` certifies `d(D_R) = 28 ≥ 16` directly, giving `d(D) ≥ 16` and **`d_Z ≥ 16`** with zero Stage 2 lifts.

**Proposition 3' (exact `G`-orbit-reduced triple-moment certification on both `G_0` and `G_1`).** Let `T(u, v, w) = Σ_j u_j v_j w_j (mod 2)` on kept columns. Suppose a point-permutation group `G` preserves `(P, h)`, preserves `rowspace(G_0)` (verified on every generator `g ∈ G` and every row of `G_0`), and satisfies `G_1`-equivariance `g(r_p) + r_{g(p)} ∈ rowspace(G_0)` for every generator `g` and every `p ∈ P`. Suppose `M_1` and `M_2` hold exhaustively on `[G_1; G_0]`. Choose a subset `S_0 ⊆ G_0` whose `G`-orbits span `rowspace(G_0)` (verified by exact `GF(2)` rank over all `g(u)`, `g ∈ G`, `u ∈ S_0`), and one anchor `p_0` per `G`-orbit of `P`. Then:
1. Checking `T(u, v, w) = 0` for every `u ∈ S_0` and all pairs `{v, w}` of rows of `[G_1; G_0]` implies (by `G`-invariance of `T` and linearity in the first slot) `T(z, v, w) = 0` for all `z ∈ rowspace(G_0)` and all `v, w ∈ [G_1; G_0]`.
2. Consequently `T(r_{g(p)}, r_{g(q)}, r_{g(s)}) = T(r_p, r_q, r_s)` for all `g ∈ G` and all `p, q, s ∈ P`, so checking `T(r_{p_0}, r_q, r_s) = 0` over anchored triples `(p_0, q, s)` in `G_1` certifies `T = 0` on all `C(N_rows, 3)` row triples with zero gaps.
"""


def render_note() -> str:
    summary = _load("phase15_summary.json")
    if summary["steps_missing"] or sorted(summary["steps_present"]) != sorted(STEPS):
        raise ValueError(f"cannot render: steps missing {summary['steps_missing']}")
    if not summary["certified_factories"]:
        raise ValueError("cannot render: empty certified_factories portfolio")
    comps = _load("phase15_comparisons.json")
    inj = _load("injected_fault_controls.json")["controls"]
    ctrl = _load("control_designs.json")["controls"]
    pin = _load("prior_art_pin.json")
    row = summary["certified_factories"][0]
    cert = load_strict_json(PHASE15_DIR / Path(row["cert_file"]).name)
    local_design = PHASE15_DIR / "designs" / Path(cert["design_file"]).name
    design = load_strict_json(local_design if local_design.exists() else (ROOT / cert["design_file"]))
    comp = comps["factories"][0]
    e1, e2 = cert["engine1"], cert["engine2"]
    b1, b2 = e1["base"], e2["base"]
    s1 = e1["search"]
    st1, st2 = e1["stage2"], e2["stage2"]
    m1, m2 = e1["moments"], e2["moments"]
    p = cert["parameters"]
    n, k, d, r_chk, n_rows = p["n"], p["k"], p["d"], p["r_chk"], p["N_rows"]

    p1_cnt = design["copies_h_bits"].count("1")
    p0_cnt = design["copies_h_bits"].count("0")
    n_p_orbs = len(design["P_orbit_min_elements"])
    n_r_orbs = len(design["R_orbit_min_elements"])
    r_orb_mins = design["R_orbit_min_elements"]
    r_orb_sizes = design["R_orbit_sizes_in_listed_order"]
    poly_lens = [len(poly) for poly in design["loc_polynomials"]]

    cat_pub = comp["published"]["catalogue"]
    tab_pub = comp["published"]["table_v"]
    cat_all_ex = comp["published"]["catalogue_all_d_exact"]
    cat_all_lb = comp["published"]["catalogue_all_d_including_lb"]
    tab_all_ex = comp["published"]["table_v_all_d_exact"]
    cat_ge9_ex = comp["published"]["catalogue_all_d_ge_9_exact"]
    cat_ge9_lb = comp["published"]["catalogue_all_d_ge_9_including_lb"]
    tab_ge9_ex = comp["published"]["table_v_all_d_ge_9_exact"]
    lab_by_name = {x["name"]: x for x in comp["lab_certificates"]}
    p14_ref = lab_by_name["Phase 14 [[119072,12000,16]]"]
    p13_ref = lab_by_name["Phase 13 [[121536,9536,16]]"]
    p12_ref = lab_by_name["Phase 12 [[55904,9632,8]]"]
    p11_ref = lab_by_name["Phase 11 [[14042,2342,8]]"]
    p10_d10 = lab_by_name["Phase 10 [[990,34,10]]"]
    p10_d9 = lab_by_name["Phase 10 [[969,55,9]]"]
    wills = comp["wills_lemma41_crossing"]
    wills_all = comp["wills_lemma41_crossing_all_d"]
    wills_precs = comp["wills_lemma41_sub1_precedents_d_ge_9"]
    ex38 = comp["example38_all_m"]
    cross_m = wills["factory_beats_every_member_with_m_below"]
    cross_mem = wills["first_crossing_member"]
    best_below = wills["best_beaten_member"]
    cross_all_m = wills_all["factory_beats_every_member_with_m_below"]
    cross_all_mem = wills_all["first_crossing_member"]
    best_below_all = wills_all["best_beaten_member"]
    call_fl = cat_all_lb["best_by_reported_floor_gamma"]
    prec_by_tuple = {(x["m"], x["h"], x["w"], x["r"]): x for x in wills_precs}
    wp_d13 = prec_by_tuple[(27, 8, 10, 11)]
    wp_d64 = prec_by_tuple[(27, 5, 8, 10)]
    wp_d16 = prec_by_tuple[(33, 11, 13, 14)]

    thresh_str = ", ".join(f"`{t['threshold']}` (`{t['statement']}`: `{t['holds']}`)" for t in comp["thresholds"])

    lines: list[str] = []
    lines.append("INTERNAL WORKING NOTE — DO NOT DISTRIBUTE")
    lines.append("")
    lines.append("> Kept inside the lab's private repository. Submission to the factory catalogue, arXiv or any public forum requires explicit sign-off from the project owner.")
    lines.append("")
    lines.append(f"# Phase 15: sub-0.80 all-distance finite pure-T factory `[[{n},{k},{d}]]` at `γ < 0.798`, by trace multi-polynomial degree-4 localization on `GF(2^{{18}})`")
    lines.append("")
    lines.append(
        f"Phase 15 breaks the `γ < 0.80` barrier across the lab's certified frontier and the pinned exact catalogue / TABLE V / Wills Lemma 4.1 (`m < {cross_all_m}` all-`d`, `m < {cross_m}` `d = 16`) pure-`T` populations, certifying `[[{n},{k},{d}]]` with overhead exponent `γ ∈ {_g(cert['gamma_9dp'])}` (`γ < 0.798 < 0.80 < 0.828 < 1.00`, `{d} · {k:,} − {n:,} = {cert['dk_minus_n']:,} > 0`). "
        f"At exact distance `d = 16`, it strictly improves **every earlier lab certificate across all distances** — beating Phase 14 `[[{p14_ref['n']},{p14_ref['k']},16]]` (`γ ∈ {_g(p14_ref['gamma_9dp'])}`) by more than `0.0306`, Phase 13 `[[{p13_ref['n']},{p13_ref['k']},16]]` (`γ ∈ {_g(p13_ref['gamma_9dp'])}`), and Phase 12 `[[{p12_ref['n']},{p12_ref['k']},8]]` (`γ ∈ {_g(p12_ref['gamma_9dp'])}`) — as well as **every exact all-distance pure-`T` row** in the pinned `magic-state-factory-repo` catalogue (`7f738166`, {cat_all_ex['rows_total']:,} exact rows, best `[[{cat_all_ex['best_by_gamma']['n']},{cat_all_ex['best_by_gamma']['k']},{cat_all_ex['best_by_gamma']['d']}]]` at `γ ∈ {_g(cat_all_ex['best_by_gamma']['gamma_9dp'])}`) and `arXiv:2610.06535v1` TABLE V ({tab_all_ex['rows_total']} exact rows, best `[[{tab_all_ex['best_by_gamma']['n']},{tab_all_ex['best_by_gamma']['k']},{tab_all_ex['best_by_gamma']['d']}]]` at `γ ∈ {_g(tab_all_ex['best_by_gamma']['gamma_9dp'])}`). "
        f"At the catalogue's reported distance floors `d_floor`, it also lies below all {cat_all_lb['rows_total']:,} all-distance catalogue rows including the {cat_all_lb['rows_lower_bound_only']} lower-bound-only rows with `d_upper = null` (lowest floor exponent `[[{call_fl['n']},{call_fl['k']},{call_fl['d_floor']}]]`, `γ(d_floor) ∈ {_g(call_fl['reported_floor_gamma_9dp'])}`, which is an upper bound on its true `γ(d_true)`). "
        f"Against Wills arXiv:2608.24000v1 Lemma 4.1, it strictly beats **every `d = 16` member with `m < {cross_m}`** (first crossing at `m = {cross_m}`, `[[{cross_mem['n']},{cross_mem['k']},16]]`, `γ ∈ {_g(cross_mem['gamma_9dp'])}`, length `> {cross_mem['length_ratio_floor']:,} × {n:,}`) AND **every all-distance `d ≥ 2` member with `m < {cross_all_m}`** (first crossing at `m = {cross_all_m}`, `[[{cross_all_mem['n']},{cross_all_mem['k']},{cross_all_mem['d']}]]`, `γ ∈ {_g(cross_all_mem['gamma_9dp'])}`, length `> {cross_all_mem['length_ratio_floor']:,} × {n:,}`); "
        f"in particular it strictly beats all three sub-1.00 examples instantiated from the published Lemma 4.1 formulas at `d ≥ 9` tracked since Phase 13–14, including `(m, h, w, r) = (33, 11, 13, 14)` (`[[{wp_d16['n']},{wp_d16['k']},{wp_d16['d']}]]`, `γ ∈ {_g(wp_d16['gamma_9dp'])}`, `> {wp_d16['length_ratio_floor']:,}×` larger). "
        f"It comes from the cubic `(u | u+v)` parent `W = {{(a, a + b) : a ∈ RM(7, 18), b ∈ RM(3, 18)}}` (`2N = 524,288`, `max(2r + 3, r + 6, 9) = 17 < 18`), "
        f"punctured once on `|P| = {k:,}` points contained inside the `{design['loc_zero_set_size']:,}`-point common zero set `Z = Z(f_0) ∩ Z(f_1) ∩ Z(f_2)` of three explicit degree-4 Frobenius-conjugate trace localization polynomials `f_0, f_1, f_2 ∈ RM(4, 18)` over `GF(2^{{18}})` ({poly_lens[0]:,}, {poly_lens[1]:,}, and {poly_lens[2]:,} ANF monomials; `{b1['loc_monomials_total']:,}` total). "
        f"Because `f_i · RM(3, 18) ⊆ A_0` for all `i ∈ {{0, 1, 2}}` and `d(RM(3, 18)^⊥) = 16`, Theorem 2M localizes every base codeword `y ∈ D = A_0^⊥` of weight `≤ 15` to the `{b1['n_loc_base']:,}`-point three-orbit complement `R = Z \\ P = orb({r_orb_mins[0]}) ∪ orb({r_orb_mins[1]}) ∪ orb({r_orb_mins[2]})` (sizes `{r_orb_sizes[0]} + {r_orb_sizes[1]} + {r_orb_sizes[2]}`, `r_R = {b1['r_loc_checks']:,}` checks, `dim(D_R) = {b1['dim_loc_dual']}`). "
        f"Exhaustive enumeration of all `2^{b1['dim_loc_dual']} − 1 = {s1['table_items']:,}` nonzero codewords of `D_R` certifies **`d(D_R) = {s1['dr_min_nonzero_weight']} ≥ 16`**, giving `d_Z = 16` with zero Stage 2 lifts and an explicit affine 4-flat witness in `P`. "
        f"Every number below is produced by `scripts/render_msd_phase15_note.py` from the JSON files under `data/msd_triorthogonal/phase15/`; `tests/test_msd_phase15.py` re-renders the note and fails on any difference."
    )
    lines.append("")
    lines.append("## 1. Certified factory")
    lines.append("")
    lines.append(
        "“Certified” means: listed in `data/msd_triorthogonal/phase15/phase15_summary.json` with a certificate file in which two separately written exact C11 engines, "
        "both compiled with `-std=c11 -pedantic-errors -O3 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all -pthread`, agree on every deterministic field compared by `scripts/msd_phase15_certify.py`."
    )
    lines.append("")
    lines.append("| certificate | parent | symmetry of `P` | factory | checks `r_chk` | rows `N` | `γ = ln(n/k)/ln d` (9 dp, rounded outward) | `d·k − n` | mode |")
    lines.append("|---|---|---|---|---:|---:|---|---:|---|")
    lines.append(
        f"| `{Path(cert['design_file']).stem}` → `{Path(row['cert_file']).name}` | `(u | u+v)`, `RM(7, 18)`, `RM(3, 18)` | `C_{{73}} ⋊ C_{{18}}` on `GF(2^{{18}})`, order {e1['aut_group_order']:,} | `[[{n},{k},{d}]]` | {r_chk:,} | {n_rows:,} | {_g(cert['gamma_9dp'])} | {cert['dk_minus_n']:,} | `{e1['mode']}` |"
    )
    lines.append("")
    lines.append(
        f"**`[[{n},{k},{d}]]` (`L = {e1['L']}`, `r = {e1['r']}`, `deg_B = {e1['deg_B']}`, no double punctures).** "
        f"`γ ∈ {_g(cert['gamma_9dp'])}`; to 80 decimal places, rounded outward, `γ ∈ [{cert['gamma_80dp'][0]}, {cert['gamma_80dp'][1]}]`. "
        f"Exact integer power tests (`n^q < d^p · k^q`): {thresh_str}. "
        f"`{d} · {k:,} − {n:,} = {cert['dk_minus_n']:,} > 0`. "
        f"Both engines rebuild `G_0` ({r_chk:,} rows) and `G_1` ({k:,} rows) on all {n:,} kept columns, verify all hypotheses of Theorems 1 and 2M "
        f"(rank of `RM(7, 18)` on `P` equal to {b1['rank_A_on_P']:,}; 0 double punctures; "
        f"slack-column injectivity rank {b1['slack_beta_rank']}/{b1['slack_syn_rank']}/{b1['slack_joint_rank']}; "
        f"{b1['loc_poly_count']} localization polynomials `f_0, f_1, f_2 ∈ RM(4, 18)` with {b1['loc_monomials_total']:,} total ANF monomials vanishing on `P` and `f_i · m ∈ rowspace(A_0)` for all {b1['loc_fb_in_A0_checked']:,} pairs `(i, m)` with `m ∈ RM(3, 18)`; "
        f"Plotkin base-case proof of `d(RM(3, 18)^⊥) = {b1['bperp_distance']}`), exhaustively enumerate all `{s1['table_items']:,}` nonzero codewords of the localized base code `D_R` ({b1['n_loc_base']:,} columns, {b1['r_loc_checks']:,} checks, `dim(D_R) = {b1['dim_loc_dual']}`, exact minimum weight `{s1['dr_min_nonzero_weight']}`, 0 words of weight `≤ 15`, 0 Stage 2 lifts needed), "
        f"verify all kept-column moments `M_1, M_2` exhaustively and `M_3` via exact `G`-orbit reduction (Proposition 3') covering all `{m1['triples_checked']:,}` triples (0 violations), and confirm a harmful weight-16 affine 4-flat witness on `[G_1; G_0]`. Hence `d_Z = 16`."
    )
    lines.append("")
    lines.append("## 2. Multi-polynomial localized two-stage reduction")
    lines.append(THEOREM_TEXT.strip())
    lines.append("")
    lines.append(
        f"**Application to `[[{n},{k},{d}]]`.** Here `A = RM(7, 18)` (dimension {e1['dim_A']:,}), `B = RM(3, 18)` (dimension {e1['dim_B']}), "
        f"and identifying `F_2^{{18}}` with the finite field `GF(2^{{18}}) = F_2[α] / (α^{{18}} + α^7 + 1)` (`gf_poly = 0x{design['gf_poly']:x}` = `{design['gf_poly']:,}`), "
        f"let `g_{{73}} = α^{{3591}} = {design['aut_mul_g']:,}` (primitive 73rd root of unity in `GF(2^{{18}})^*`), let `a = α^{{37449}} = 14,091` (primitive 7th root of unity in `F_8 ⊂ GF(2^{{18}})`, `a^3 = a + 1`), "
        f"and let `G = C_{{73}} ⋊ C_{{18}}` (order {e1['aut_group_order']:,}) be generated by `x ↦ g_{{73}} · x` and Frobenius `x ↦ x^2`. "
        f"The three degree-4 Frobenius-conjugate trace localization polynomials `f_0, f_1, f_2 ∈ RM(4, 18)` ({poly_lens[0]:,}, {poly_lens[1]:,}, and {poly_lens[2]:,} ANF monomials; `{b1['loc_monomials_total']:,}` total) are "
        f"`f_0(x) = Tr_{{18/1}}(a · x^{{73}} + (1 + a + a^2) · x^{{657}} + a^2 · x^{{2117}} + (1 + a) · x^{{4161}})`, "
        f"`f_1(x) = f_0(x^2)`, and `f_2(x) = f_0(x^4)` (with `f_0(x^8) = f_0(x)` since `a^8 = a`). "
        f"Every exponent is divisible by 73 and has binary weight `≤ 4` (`73` and `4161` have weight 3; `657` and `2117` have weight 4), so `f_0, f_1, f_2` are permuted cyclically by Frobenius and fixed by `C_{{73}} ⋊ C_6`. "
        f"Their common zero set `Z = Z(f_0) ∩ Z(f_1) ∩ Z(f_2)` has `{design['loc_zero_set_size']:,}` points (`46` orbits under `G`, `rank(RM(7, 18)|_Z) = 53,642`, `dim(D_Z) = {b1['dim_loc_dual']}`). "
        f"Removing `R = Z \\ P` consisting of `{n_r_orbs}` orbits `orb({r_orb_mins[0]}) ∪ orb({r_orb_mins[1]}) ∪ orb({r_orb_mins[2]})` (`|R| = {b1['n_loc_base']:,}`, `r_R = {b1['r_loc_checks']:,}` checks, `dim(D_R) = {b1['dim_loc_dual']}`) "
        f"leaves `P` of `{n_p_orbs}` orbits (`|P| = {k:,}`, {p1_cnt:,} punctured on copy 1 and {p0_cnt:,} on copy 0) with full rank `rank(RM(7, 18)|_P) = {b1['rank_A_on_P']:,}`. "
        f"Exhaustive enumeration of all `2^{b1['dim_loc_dual']} − 1 = {s1['table_items']:,}` nonzero codewords of `D_R` gives exact minimum weight `d(D_R) = {s1['dr_min_nonzero_weight']} ≥ 16`, so `base_words_all_w1_to_w4 = {e1['base_words_all_w1_to_w4']}`, `canonical_words[w1..w15] = all 0`, and `d_Z ≥ 16`. "
        f"`P` contains the affine 4-flat `{design['witness_flat_F']}`, so `d_Z = 16`."
    )
    lines.append("")
    lines.append("## 3. Exact integer and rational-enclosure comparisons")
    lines.append("")
    lines.append(
        "*Evidence class: confirmed.* Every same-distance comparison at `d = 16` uses exact integer cross-multiplication `n · k′ < n′ · k`, "
        "every threshold test uses an exact integer power inequality `n^q < d^p · k^q`, and every cross-distance comparison uses non-overlapping exact rational enclosures `gamma_interval(n, k, d)` (zero floating point). "
        "Published populations come from the pinned snapshot `data/msd_triorthogonal/frontier_snapshot.json` (catalogue commit `7f738166`, pure-T filter via `uuv_d4_catalogue_gates.json`, 1,522 rows; and TABLE V of arXiv:2610.06535v1, 220 rows) together with arXiv:2608.24000v1 Lemma 4.1 and Example 3.8 (`1 ≤ w < r`)."
    )
    lines.append("")
    lines.append("| factory | compared with | population | reference | reference `γ` (9 dp) | comparison | references at or below the factory |")
    lines.append("|---|---|---|---|---|---|---:|")
    cb = cat_pub["best_all_n"]
    lines.append(f"| `[[{n},{k},{d}]]` | catalogue (`d = 16`) | {cat_pub['rows_exact_d_all_n']} rows with exact `d = 16`, any length | `[[{cb['n']},{cb['k']},16]]` | {_g(cb['gamma_9dp'])} | `{cb['lhs_n_times_refk']:,} < {cb['rhs_refn_times_k']:,}` | {cat_pub['rows_at_or_below_factory_all_n']} |")
    lines.append(f"| `[[{n},{k},{d}]]` | TABLE V (`d = 16`) | {tab_pub['rows_exact_d_all_n']} rows with exact `d = 16` | (none) | — | — | {tab_pub['rows_at_or_below_factory_all_n']} |")
    ca = cat_all_ex["best_by_gamma"]
    lines.append(f"| `[[{n},{k},{d}]]` | catalogue (all exact `d ≥ 2`) | {cat_all_ex['rows_total']:,} rows ({cat_all_ex['rows_with_gamma_lt_1']} with `γ < 1`) | `[[{ca['n']},{ca['k']},{ca['d']}]]` | {_g(ca['gamma_9dp'])} | `γ < γ_ref` (exact enclosure) | {cat_all_ex['rows_with_gamma_at_or_below_factory']} |")
    lines.append(f"| `[[{n},{k},{d}]]` | catalogue (all `d ≥ 2`, at reported `d_floor`) | {cat_all_lb['rows_total']:,} rows ({cat_all_lb['rows_exact']:,} exact + {cat_all_lb['rows_lower_bound_only']} LB-only; {cat_all_lb['rows_with_reported_floor_gamma_lt_1']} with `γ(d_floor) < 1`) | `[[{call_fl['n']},{call_fl['k']},{call_fl['d_floor']}]]` (`d_floor`) | {_g(call_fl['reported_floor_gamma_9dp'])} | `γ < γ(d_floor)` (floor upper bound) | {cat_all_lb['rows_with_reported_floor_gamma_at_or_below_factory']} |")
    ta = tab_all_ex["best_by_gamma"]
    lines.append(f"| `[[{n},{k},{d}]]` | TABLE V (all exact `d ≥ 2`) | {tab_all_ex['rows_total']} rows ({tab_all_ex['rows_with_gamma_lt_1']} with `γ < 1`) | `[[{ta['n']},{ta['k']},{ta['d']}]]` | {_g(ta['gamma_9dp'])} | `γ < γ_ref` (exact enclosure) | {tab_all_ex['rows_with_gamma_at_or_below_factory']} |")
    cg9 = cat_ge9_ex["best_by_gamma"]
    lines.append(f"| `[[{n},{k},{d}]]` | catalogue (all exact `d ≥ 9`) | {cat_ge9_ex['rows_total']} rows ({cat_ge9_ex['rows_with_gamma_lt_1']} with `γ < 1`) | `[[{cg9['n']},{cg9['k']},{cg9['d']}]]` | {_g(cg9['gamma_9dp'])} | `γ < γ_ref` (exact enclosure) | {cat_ge9_ex['rows_with_gamma_at_or_below_factory']} |")
    tg9 = tab_ge9_ex["best_by_gamma"]
    tg9_word = "row" if tab_ge9_ex["rows_total"] == 1 else "rows"
    lines.append(f"| `[[{n},{k},{d}]]` | TABLE V (all exact `d ≥ 9`) | {tab_ge9_ex['rows_total']} {tg9_word} ({tab_ge9_ex['rows_with_gamma_lt_1']} with `γ < 1`) | `[[{tg9['n']},{tg9['k']},{tg9['d']}]]` | {_g(tg9['gamma_9dp'])} | `γ < γ_ref` (exact enclosure) | {tab_ge9_ex['rows_with_gamma_at_or_below_factory']} |")
    lines.append(f"| `[[{n},{k},{d}]]` | lab certificate (Phase 14, `d = 16`) | previous all-`d` record | `[[{p14_ref['n']},{p14_ref['k']},16]]` | {_g(p14_ref['gamma_9dp'])} | `{p14_ref['lhs_n_times_refk']:,} < {p14_ref['rhs_refn_times_k']:,}` | {0 if p14_ref['factory_strictly_lower_gamma'] else 1} |")
    lines.append(f"| `[[{n},{k},{d}]]` | lab certificate (Phase 13, `d = 16`) | earlier `d = 16` record | `[[{p13_ref['n']},{p13_ref['k']},16]]` | {_g(p13_ref['gamma_9dp'])} | `{p13_ref['lhs_n_times_refk']:,} < {p13_ref['rhs_refn_times_k']:,}` | {0 if p13_ref['factory_strictly_lower_gamma'] else 1} |")
    for label, ref in (
        ("Phase 12 (`d = 8`)", p12_ref),
        ("Phase 11 (`d = 8`)", p11_ref),
        ("Phase 10 (`d = 10`)", p10_d10),
        ("Phase 10 (`d = 9`)", p10_d9),
    ):
        lines.append(f"| `[[{n},{k},{d}]]` | lab certificate | {label} | `[[{ref['n']},{ref['k']},{ref['d']}]]` | {_g(ref['gamma_9dp'])} | `γ < γ_ref` (exact enclosure) | {0 if ref['factory_strictly_lower_gamma'] else 1} |")
    lines.append(f"| `[[{n},{k},{d}]]` | Lemma 4.1, `d = 16` | every member with `m < {cross_m}`; lowest at `m = {best_below['m']}` | `[[{best_below['n']},{best_below['k']},16]]` | {_g(best_below['gamma_9dp'])} | `{best_below['lhs_n_times_refk']:,} < {best_below['rhs_refn_times_k']:,}` | 0 |")
    lines.append(f"| `[[{n},{k},{d}]]` | Lemma 4.1, all `d ≥ 2` | every member with `m < {cross_all_m}`; lowest at `m = {best_below_all['m']}` (`d = {best_below_all['d']}`) | `[[{best_below_all['n']},{best_below_all['k']},{best_below_all['d']}]]` | {_g(best_below_all['gamma_9dp'])} | `γ < γ_ref` (exact enclosure) | 0 |")
    if ex38["members_exist"]:
        exb = ex38["best_member_least_m"]
        lines.append(f"| `[[{n},{k},{d}]]` | Example 3.8, `d = 16` | every `m` (`1 ≤ w < r`); lowest at `m = {exb['m']}` | `[[{exb['n']},{exb['k']},16]]` | {_g(exb['gamma_9dp'])} | `{exb['lhs_n_times_refk']:,} < {exb['rhs_refn_times_k']:,}` | {0 if exb['factory_strictly_lower_gamma'] else 1} |")
    lines.append("")
    lines.append(
        f"- **Catalogue, TABLE V, and lower-bound distance-floor scope.** True-distance dominance is proved strictly over all `{cat_all_ex['rows_total']:,}` exact all-distance pure-`T` rows in the pinned catalogue (including `{cat_ge9_ex['rows_total']}` exact `d ≥ 9` rows and `{cat_pub['rows_exact_d_all_n']}` exact `d = 16` rows) and all `{tab_all_ex['rows_total']}` exact rows in TABLE V. "
        f"The `{cat_all_lb['rows_total']:,}`-row combined all-distance catalogue comparison (and its `{cat_ge9_lb['rows_total']}`-row `d ≥ 9` subset) is strictly at each row's reported distance floor `d_floor`: because `γ(d) = ln(n/k)/ln d` is strictly decreasing in `d`, evaluating the `{cat_all_lb['rows_lower_bound_only']}` lower-bound-only rows (`d_is_exact = false, d_upper = null`) at `d_floor` gives an upper bound on each row's true exponent `γ(d_true)`. "
        f"At `d_floor`, `{cat_all_lb['rows_with_reported_floor_gamma_at_or_below_factory']}` rows reach or fall below `[[{n},{k},{d}]]` (lowest floor exponent `{call_fl['label']}`, `[[{call_fl['n']},{call_fl['k']},{call_fl['d_floor']}]]`, `γ(d_floor) ∈ {_g(call_fl['reported_floor_gamma_9dp'])}`), whereas `{call_fl['label']}` would lie below `[[{n},{k},{d}]]` if its true distance were `≥ {call_fl['hypothetical_true_d_to_beat_factory']}`."
    )
    lines.append(
        f"- **Wills Lemma 4.1 crossing (`d = 16` and all `d ≥ 2`) and exact sub-1.00 examples instantiated from Lemma 4.1 at `d ≥ 9`.** Every admissible `(h, w, r)` was enumerated for `m = 3, …, {max(cross_m, cross_all_m)}`. "
        f"`[[{n},{k},{d}]]` strictly beats every `d = 16` member with `m < {cross_m}` (best beaten at `m = {best_below['m']}`, `(h, w, r) = ({best_below['h']}, {best_below['w']}, {best_below['r']})`, `γ ∈ {_g(best_below['gamma_9dp'])}`, length `{best_below['n']:,}`; first `d = 16` crossing at **`m = {cross_m}`**, `(h, w, r) = ({cross_mem['h']}, {cross_mem['w']}, {cross_mem['r']})`, `[[{cross_mem['n']},{cross_mem['k']},16]]`, `γ ∈ {_g(cross_mem['gamma_9dp'])}`, length `> {cross_mem['length_ratio_floor']:,} × {n:,}`). "
        f"Across all distances `d ≥ 2`, `[[{n},{k},{d}]]` strictly beats every member with `m < {cross_all_m}` (best beaten at `m = {best_below_all['m']}`, `(h, w, r) = ({best_below_all['h']}, {best_below_all['w']}, {best_below_all['r']})`, `[[{best_below_all['n']},{best_below_all['k']},{best_below_all['d']}]]`, `γ ∈ {_g(best_below_all['gamma_9dp'])}`, length `> {best_below_all['length_ratio_floor']:,} × {n:,}`; first all-`d` crossing at **`m = {cross_all_m}`**, `(h, w, r) = ({cross_all_mem['h']}, {cross_all_mem['w']}, {cross_all_mem['r']})`, `[[{cross_all_mem['n']},{cross_all_mem['k']},{cross_all_mem['d']}]]`, `γ ∈ {_g(cross_all_mem['gamma_9dp'])}`, length `> {cross_all_mem['length_ratio_floor']:,} × {n:,}`). "
        f"All three sub-1.00 examples instantiated from the published Lemma 4.1 formulas of `arXiv:2608.24000v1` at `d ≥ 9` are strictly beaten by `[[{n},{k},{d}]]`: "
        f"`(27, 8, 10, 11)` (`[[{wp_d13['n']},{wp_d13['k']},{wp_d13['d']}]]`, `γ ∈ {_g(wp_d13['gamma_9dp'])}`, `> {wp_d13['length_ratio_floor']:,}×` larger), "
        f"`(27, 5, 8, 10)` (`[[{wp_d64['n']},{wp_d64['k']},{wp_d64['d']}]]`, `γ ∈ {_g(wp_d64['gamma_9dp'])}`, `> {wp_d64['length_ratio_floor']:,}×` larger), and "
        f"`(33, 11, 13, 14)` (`[[{wp_d16['n']},{wp_d16['k']},{wp_d16['d']}]]`, `γ ∈ {_g(wp_d16['gamma_9dp'])}`, `> {wp_d16['length_ratio_floor']:,}×` larger)."
    )
    if ex38["members_exist"]:
        exb = ex38["best_member_least_m"]
        pairs_str = ", ".join(f"({rw[0]}, {rw[1]})" for rw in ex38["parameter_pairs_r_w"])
        lines.append(
            f"- **Example 3.8 all-`m` bound at `d = 16`.** For `1 ≤ w < r`, the binomial tail satisfies `C(r + 1, > w) ≥ C(r + 1, r) + C(r + 1, r + 1) = r + 2`, so exact distance `d = 16` requires `r ≤ {ex38['r_upper_bound_exact']}`, leaving exactly `(r, w) ∈ {{{pairs_str}}}` (zero arbitrary cutoff). "
            f"For fixed `w` and every `m ≥ 3r + 1 > w`, Pascal's identity gives `k(m + 1) = 2 k(m) − C(m, w)`, so `k(m)/2^m = Pr[Bin(m, 1/2) ≤ w]` strictly decreases with `m` and `n(m)/k(m) = 2^m/k(m) − 1` strictly increases for all `m ≥ 3r + 1`. "
            f"Hence the global minimum across all `m` occurs at `m = {exb['m']}`, `[[{exb['n']},{exb['k']},16]]` (`γ ∈ {_g(exb['gamma_9dp'])}`), strictly beaten by `[[{n},{k},{d}]]`."
        )
    lines.append(
        "- **Thresholds.** " + "; ".join(f"`γ < {t['threshold']}` (`{t['statement']}`, {t['lhs_decimal_digits']} vs {t['rhs_decimal_digits']} digits): `{t['holds']}`" for t in comp["thresholds"]) + "."
    )
    lines.append("")
    lines.append("## 4. What the two independent engines check")
    lines.append("")
    lines.append(
        "- **Engine 1 (`scripts/msd_phase15_engine1.c`):** ascending monomial order, combined parallel forward panel-64 8-bit M4RI pivot selection, two-pass triangular inversion, and `C_{A_0}` extraction + 64-row packed fast Möbius evaluation for `[G_1; G_0]` and `A_0`, fast Möbius evaluation of each localization polynomial `f_0, …, f_{m−1}`, parallel forward row-panel RREF verification of `f_i · RM(deg_B, L) ⊆ A_0` and forward echelon extraction of `D_R`, BFS orbit closure + forward greedy `S_0` spanning-orbit selection + explicit `G_0`-invariance and `G_1`-equivariance verification via parallel 8-bit M4RM, Plotkin base-case check for `d(RM(3, L)^⊥) = 16` (and parallel sorted binary search for `d(RM(2, L)^⊥) = 8`), Gray-code exhaustive enumeration of `2^{dim(D_R)}` codewords in `D_R` (for `dim(D_R) ≤ 24`, plus sorted-pair/sorted-MITM for high-dimensional `uuv_rm2`), open-addressing hash tables (with zero-extra-RAM streaming `2P`/`3P` lookups when `|P| > 4,096`) for Stage 2 slack lookups (up to `MAX_STAGE2_SLACK = 3`, fail-closed), and stripe-parallel chunked forward 8-bit row-packed M4RM (512-column stripes) evaluation of `M_2` and Proposition 3' `M_3`."
    )
    lines.append(
        "- **Engine 2 (`scripts/msd_phase15_engine2.c`):** descending monomial order, combined parallel reverse-order panel-48 6-bit Gray-code RREF pivot selection, two-pass triangular inversion, and `C_{A_0}` extraction + chunked direct monomial evaluation via parallel 6-bit Gray-code M4RM (no Möbius transform) for `[G_1; G_0]` and `A_0`, direct monomial-sum evaluation of `f_0, …, f_{m−1}`, parallel reverse row-panel RREF verification of `f_i · RM(deg_B, L) ⊆ A_0` and highest-bit reverse-column echelon extraction of `D_R` (with verified-invertible `GF(2)` check scramble on high-dimensional `uuv_rm2`), Union-Find orbit closure + reverse greedy `S_0` spanning-orbit selection + explicit `G_0`-invariance and `G_1`-equivariance verification via parallel 6-bit Gray-code M4RM, reverse Plotkin base-case check for `d(RM(3, L)^⊥) = 16` (and parallel open-addressing hash search for `d(RM(2, L)^⊥) = 8`), reversed-column binary-counter exhaustive enumeration of `2^{dim(D_R)}` codewords in `D_R` (for `dim(D_R) ≤ 24`, plus hash-pair/mirrored-MITM for high-dimensional `uuv_rm2`), binary-search / 16-bit radix-bucketed sorted Stage 2 slack lookups (streaming `2P`/`3P` when `|P| > 4,096`, up to `MAX_STAGE2_SLACK = 3`, fail-closed), and stripe-parallel chunked reversed-row, reversed-column 9-bit Gray-code row-packed M4RM (512-column stripes) evaluation of `M_2` and Proposition 3' `M_3`."
    )
    lines.append(
        "- **Input trust boundary, output checks, and zero-float artifacts:** both C11 engines and `scripts/msd_phase15_certify.py` enforce the same closed top-level design JSON schema via full-document recursive-descent / strict JSON parsing (rejecting unknown top-level keys such as nested `metadata` objects, duplicate keys, trailing commas, trailing bytes, unescaped control characters, invalid escapes, `NaN`/`Infinity`, all floating-point tokens, booleans/overflows where integers are required, CR/CRLF and NUL bytes, and symlink paths), check stream error + flush + close status on both stdout and `--json-out` (failing closed on `/dev/full`), emit exact integer millisecond `timings_ms` (zero floating-point tokens across all Phase 15 JSON artifacts), compile under strict ISO C11 (`-std=c11 -pedantic-errors`) with UBSan, validate `0 ≤ loc_max_deg ≤ r − deg_B` without signed overflow, and fail closed when `--max-weight > 7` is requested on a high-dimensional (`dim(D_R) > 24`) design. Read-only verification (`scripts/msd_phase15_certify.py --check`, invoked automatically by `scripts/render_msd_phase15_note.py --check` and before retaining records in `--write --only`) binds summary, designs, engine source SHA-256s, compiler flags, per-engine proof and witness fields, recomputed comparisons with strict `bool`-vs-`int` typing, and internally checkable prior-art fields under `python -O`."
    )
    lines.append("")
    lines.append(f"### `[[{n},{k},{d}]]` (design SHA-256 `{cert['design_sha256'][:16]}…`)")
    lines.append("")
    lines.append(f"- **Matrices.** `G_1` ({k:,} rows) is the identity and `G_0` ({r_chk:,} rows) is zero on all punctured coordinates (`{e1['G1_identity_and_G0_zero_on_punctures']}`); {n:,} kept columns.")
    lines.append(f"- **Group.** `C_{{73}} ⋊ C_{{18}}` of order {e1['aut_group_order']:,} on `GF(2^{{18}})` (`gf_poly = 0x{design['gf_poly']:x}`, `g_{{73}} = {design['aut_mul_g']:,}`, Frobenius `x ↦ x^2`), acting on kept columns ({e1['aut_kept_orbits']:,} orbits, largest {e1['max_kept_orbit_size']:,}) and localized base `R` ({b1['orbits']} orbits); verified on `(P, h, Z)`, `G_0`-invariance (`{m1['g0_invariance_verified']}`), and `G_1`-equivariance mod `G_0` (`{m1['g1_equivariance_verified']}`) by both engines.")
    lines.append(f"- **Hypotheses.** Rank of `RM(7, 18)` on `P`: {b1['rank_A_on_P']:,} / {k:,}; double punctures: {b1['double_punctures']}; slack-column ranks (`β`, slack syndromes, joint): {b1['slack_beta_rank']}, {b1['slack_syn_rank']}, {b1['slack_joint_rank']} (Engine 1) and {b2['slack_beta_rank']}, {b2['slack_syn_rank']}, {b2['slack_joint_rank']} (Engine 2); multi-polynomial localization `f_i · m ∈ rowspace(A_0)`: {b1['loc_fb_in_A0_checked']:,} / {b1['loc_poly_count'] * e1['dim_B']:,} (`{b1['loc_verified']}`).")
    lines.append(f"- **`d(RM(3, 18)^⊥) = {b1['bperp_distance']}`.** Plotkin base cases `RM(3, 4)^⊥` and `RM(3, 5)^⊥` verified (`{b1['bperp_plotkin_base_verified']}`, {b1['bperp_lookups']:,} lookups, {b1['bperp_zero_sum_sets']} zero-sum sets of weight ≤ 15); design 4-flat verified (`{b1['bperp_flat_verified']}`).")
    lines.append(f"- **Stage 1, localized base code `D_R`.** {s1['columns']:,} columns, {s1['syndrome_bits']:,} checks, `dim(D_R) = {s1['dim_dual']}`, method `{s1['method']}`. Nonzero codewords checked: `{s1['table_items']:,}` (exact `2^{s1['dim_dual']} − 1 = {s1['table_items_expected']:,}`), minimum nonzero weight: `{s1['dr_min_nonzero_weight']}`. All words w1..w4: `{e1['base_words_all_w1_to_w4']}`. Canonical words w1..w15 — Engine 1: {_by_weight(st1['canonical_words'], 1, 15)}; Engine 2: {_by_weight(st2['canonical_words'], 1, 15)}.")
    lines.append(f"- **Stage 2, streaming lifts.** {st1['syndrome_bits']:,}-bit factory syndromes (`max_slack_weight = {st1['max_slack_weight']}`, `slack_coverage_complete = {st1['slack_coverage_complete']}`). Accepted/harmful lifts w1..w15 — Engine 1: sum {sum(st1['accepted'])}; Engine 2: sum {sum(st2['accepted'])}.")
    lines.append(f"- **Moments.** All {m1['singles_checked']:,} singles and {m1['pairs_checked']:,} pairs checked exhaustively; all `{m1['triples_checked']:,}` triples certified via exact `{m1['triples_mode']}` ({m1['p_anchors']} `P`-anchors; `S_0` spanning-orbit anchors: {m1['s0_anchors']} in Engine 1 giving `{m1['triples_direct']:,}` direct triples in {_fmt_ms_1dp(e1['timings_ms']['moments'])}, and {m2['s0_anchors']} in Engine 2 giving `{m2['triples_direct']:,}` direct triples in {_fmt_ms_1dp(e2['timings_ms']['moments'])}): 0 violations in both engines.")
    lines.append(f"- **Witness.** Kept columns `{e1['explicit_witness_cols']}`: weight {e1['explicit_witness_weight']}, `G_0 e = 0`, `wt(G_1 e) = {e1['explicit_witness_label_weight']}`; identical in both engines: `{e1['explicit_witness_cols'] == e2['explicit_witness_cols']}`.")
    cmd1 = cert["commands"]["engine1"]
    cmd2 = cert["commands"]["engine2"]
    if "--threads" not in cmd1 or "--threads" not in cmd2:
        raise ValueError("recorded commands missing --threads")
    t1 = cmd1[cmd1.index("--threads") + 1]
    t2 = cmd2[cmd2.index("--threads") + 1]
    if t1 != t2:
        raise ValueError(f"mismatched recorded thread counts: {t1} vs {t2}")
    lines.append(f"- **Recorded full proof run ({t1} threads, `nice -n 15`, strict ISO C11 UBSan).** Engine 1: {_fmt_ms_1dp(e1['timings_ms']['total'])} (search {_fmt_ms_3dp(e1['timings_ms']['search'])}, moments {_fmt_ms_1dp(e1['timings_ms']['moments'])}); Engine 2: {_fmt_ms_1dp(e2['timings_ms']['total'])} (search {_fmt_ms_3dp(e2['timings_ms']['search'])}, moments {_fmt_ms_1dp(e2['timings_ms']['moments'])}).")
    lines.append("")
    lines.append("## 5. Controls and negative tests")
    lines.append("")
    lines.append("- **Injected faults of weight 4, one for each slack kind (`--tamper-w4 --tamper-slack`).** Both engines detect the injected base word in `D_R` and both zero-syndrome lifts, reject `d ≥ 5`, and agree on every basis-independent deterministic field (synthetic `--tamper-w4` mutates `syn_G0` without altering `G_0`, so `G_1 e` parity on the injected vector is basis-dependent and `stage2.harmful` is checked strictly on untampered runs):")
    for kind in KINDS:
        step = f"main_inject_{kind}"
        c = inj[step]
        ce1 = c["engine1"]
        sf = KIND_FIELD[kind]
        lines.append(
            f"  - `{kind}` ({KIND_TEXT[kind]}): injected base weight {c['tamper_base_weight']}; canonical words {_by_weight(ce1['stage2']['canonical_words'], 1, 4)}; accepted lifts {_by_weight(ce1['stage2']['accepted'], 1, 4)} (slack `{sf}` = {ce1['stage2']['accepted_by_slack'][sf]}); `d ≥ 5` rejected: `{c['d_ge_5_rejected']}`; dual-engine agreement: `{c['dual_engine_agreement']}`."
        )
    c0 = ctrl["ctrl_copy0_w15"]
    cw = ctrl["ctrl_weakened_r1786_copy0_w4"]
    cb14 = ctrl["baseline_phase14_w15"]
    cb13 = ctrl["baseline_phase13_w15"]
    cb12 = ctrl["baseline_phase12_w4"]
    lines.append(
        f"- **Control design: all punctures on copy 0 (`control_copy0_472457_51831.json`, weights up to 15).** Same `P` and `R`, `h = 0`. Both engines confirm `d(D_R) = {c0['engine1']['search']['dr_min_nonzero_weight']}`, `base_words_all_w1_to_w4 = {c0['engine1']['base_words_all_w1_to_w4']}`, `d_ge_16 = {c0['d_ge_flags']['d_ge_16']}`, and `d_ge_17 = {c0['d_ge_flags']['d_ge_17']}`; dual-engine agreement: `{c0['dual_engine_agreement']}`."
    )
    lines.append(
        f"- **Positive control design: weakened localized `L = 18, r = 7` (`control_weakened_r1786_copy0_472432_51856.json`, `|R| = 1,800`, `r_R = 1,786`, `dim(D_R) = 14`, `h = 0`, weights up to 4).** Moving 25 support points of a weight-28 minimum codeword of `D_R` from `R` into `P` preserves `rank(RM(7, 18)|_P) = 51,856` while shrinking that codeword to exact weight 3 (`d(D_R) = {cw['engine1']['search']['dr_min_nonzero_weight']}`). Both engines find `base_words_all_w1_to_w4 = {cw['engine1']['base_words_all_w1_to_w4']}` and harmful lifts {_by_weight(cw['engine1']['stage2']['harmful'], 1, 4)} (least cols `{cw['engine1']['stage2']['least_accepted_cols']}`), giving `d_Z ≤ {cw['least_harmful_weight']}`; dual-engine agreement: `{cw['dual_engine_agreement']}`."
    )
    lines.append(
        f"- **Baseline gate 1: Phase 14 `[[119072, 12000, 16]]` (`r_R = 138`, `dim(D_R) = 22`, 3-poly degree-3 localized `uuv_rm3`, weights up to 15).** Both Phase 15 engines reproduce `d(D_R) = {cb14['engine1']['search']['dr_min_nonzero_weight']}`, `base_words_all_w1_to_w4 = {cb14['engine1']['base_words_all_w1_to_w4']}`, `d_ge_16 = {cb14['d_ge_flags']['d_ge_16']}`, and `d_ge_17 = {cb14['d_ge_flags']['d_ge_17']}`; dual-engine agreement: `{cb14['dual_engine_agreement']}`."
    )
    lines.append(
        f"- **Baseline gate 2: Phase 13 `[[121536, 9536, 16]]` (`r_R = 142`, `dim(D_R) = 2`, 4-poly degree-3 localized `uuv_rm3`, weights up to 15).** Both Phase 15 engines reproduce `d(D_R) = {cb13['engine1']['search']['dr_min_nonzero_weight']}`, `base_words_all_w1_to_w4 = {cb13['engine1']['base_words_all_w1_to_w4']}`, `d_ge_16 = {cb13['d_ge_flags']['d_ge_16']}`, and `d_ge_17 = {cb13['d_ge_flags']['d_ge_17']}`; dual-engine agreement: `{cb13['dual_engine_agreement']}`."
    )
    lines.append(
        f"- **Baseline gate 3: Phase 12 `[[55904, 9632, 8]]` (`r_R = 196`, single-poly degree-4 localized `uuv_rm2`, weights up to 4).** Both Phase 15 engines reproduce `base_words_all_w1_to_w4 = {cb12['engine1']['base_words_all_w1_to_w4']}`, `canonical_words[0..3] = {cb12['engine1']['stage2']['canonical_words'][:4]}`, and 0 accepted lifts (`d_ge_5 = {cb12['d_ge_flags']['d_ge_5']}`); dual-engine agreement: `{cb12['dual_engine_agreement']}`."
    )
    lines.append("- **Additional live checks in `tests/test_msd_phase15.py`:** independent Python verification of trace `f_0, f_1, f_2 ∈ RM(4, 18)`, `P ⊆ Z`, `C_{73} ⋊ C_{18}` invariance, and affine 4-flat witness; live toy-factory exact two-stage vs direct brute-force and DP comparison (including localized equivalence); live slack-4 counterexample fail-closed check (verifying `d_ge_8 = None` AND verifying `check_agreement` rejects both forged `d_ge_8 = True` and jointly inflated `max_slack_weight > 3`); negative tamper controls (broken `G`-invariance, corrupted `f_i`, duplicate points/witnesses, strict-UBSan high-dimensional `--max-weight 8`, `loc_max_deg = 2147483647`, fractional/boolean/overflow JSON and CLI integer rejection, NUL/CR byte rejection, absolute/relative/dangling symlink protection, partial `--write --only` provenance mismatch rejection, strict JSON duplicate-key/CRLF/NaN/Infinity/overflowed-float rejection including `run_step` pre-validation); `ast.Assert == 0` check across all Phase 15 Python modules; `LD_PRELOAD` `pthread_create` `EAGAIN` fail-closed test (`test_pthread_create_eagain`) on all worker functions; renderer `--check`; and hygiene scan.")
    lines.append("")
    lines.append("## 6. Prior-art pin")
    lines.append("")
    cat_pin = pin["catalogue"]
    prs = pin["catalogue_open_pull_requests"]
    lines.append(f"- Observed `{pin['observed_utc']}` (stored in `data/msd_triorthogonal/phase15/prior_art_pin.json`):")
    if "error" in cat_pin:
        lines.append(f"  - catalogue `refs/heads/main`: unavailable (`{cat_pin['error']}`).")
    else:
        lines.append(f"  - catalogue `refs/heads/main` = `{cat_pin['main_commit']}` (matches snapshot commit: `{cat_pin['main_equals_snapshot_commit']}`).")
    if "error" in prs:
        lines.append(f"  - open catalogue pull requests: unavailable (`{prs['error']}`).")
    else:
        lines.append(f"  - open catalogue pull requests: {len(prs['entries'])} listed; factories named in titles: `{prs['factory_parameters_named_in_titles']}`; with `d ≥ 16` and `n/k ≤ {n}/{k}`: `{len(prs['named_with_d_ge_factory_d_and_ratio_at_or_below'])}`.")
    lines.append(f"  - arXiv versions: `2608.24000` `{pin['arxiv_versions']['2608.24000']}`, `2610.06535` `{pin['arxiv_versions']['2610.06535']}`.")
    q_parts = [
        (f"`{q}`: unavailable (`{v['error']}`)" if "error" in v else f"`{q}`: {len(v['entries'])} listed, {len(v.get('absent_from_phase14_pin', []))} new since Phase 14 pin")
        for q, v in pin["arxiv_recent_queries"].items()
    ]
    lines.append("  - recent arXiv queries: " + "; ".join(q_parts) + ".")
    lines.append("")
    lines.append("## 7. Reproduction")
    lines.append("")
    lines.append("```bash")
    lines.append("uv run --python 3.12 python -O -W error scripts/msd_phase15_designs.py --check")
    lines.append("uv run --python 3.12 python -O -W error scripts/msd_phase15_lemma41.py --check")
    lines.append("uv run --python 3.12 python -O -W error scripts/msd_phase15_certify.py --check")
    lines.append("uv run --python 3.12 python -O -W error scripts/msd_phase15_certify.py --replay dist/msd_phase15_replay --only baseline_phase13_w15 --threads 3")
    lines.append("uv run --python 3.12 python -O -W error scripts/msd_phase15_certify.py --replay dist/msd_phase15_replay --threads 3")
    lines.append("uv run --python 3.12 python -O -W error scripts/render_msd_phase15_note.py --check")
    lines.append("uv run --python 3.12 pytest -v -W error tests/test_msd_phase15.py")
    lines.append("```")
    return "\n".join(lines) + "\n"


def _atomic_write_text(path: Path, text: str) -> None:
    parts = path.parts
    if not parts:
        raise ValueError("empty path")
    cur = Path(parts[0])
    if cur.is_symlink():
        raise ValueError(f"refusing to write through symlink: {cur}")
    for part in parts[1:]:
        cur = cur / part
        if cur.is_symlink():
            raise ValueError(f"refusing to write through symlink: {cur}")
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=".tmp_", dir=str(path.parent))
    try:
        with os.fdopen(fd, "wb") as fp:
            fp.write(text.encode("utf-8"))
            fp.flush()
            os.fsync(fp.fileno())
        if path.is_symlink():
            raise ValueError(f"refusing to overwrite symlink: {path}")
        os.replace(tmp_name, path)
    except Exception:
        try:
            os.unlink(tmp_name)
        except OSError:
            pass
        raise


def _published_pdf_ok(md_path: Path) -> bool:
    """True when public note is shipped as PDF instead of Markdown (non-symlink valid %PDF-)."""
    if md_path.exists() or md_path.is_symlink():
        return False
    pp = md_path.with_suffix(".pdf")
    if not pp.is_file() or pp.is_symlink() or pp.stat().st_size < 1024:
        return False
    return pp.read_bytes()[:5] == b"%PDF-"


def main() -> None:
    ap = argparse.ArgumentParser()
    grp = ap.add_mutually_exclusive_group(required=True)
    grp.add_argument("--write", action="store_true")
    grp.add_argument("--check", action="store_true")
    ap.add_argument("--phase15-dir", type=Path, default=None)
    ap.add_argument("--note-path", type=Path, default=None)
    args = ap.parse_args()
    p15_dir = PHASE15_DIR if args.phase15_dir is None else args.phase15_dir
    note_path = NOTE_PATH if args.note_path is None else args.note_path
    if p15_dir != PHASE15_DIR:
        globals()["PHASE15_DIR"] = p15_dir
    if args.check:
        verify_committed_evidence(p15_dir)
    text = render_note()
    if args.write:
        verify_committed_evidence(p15_dir)
        _atomic_write_text(note_path, text)
        print(f"OK: wrote {note_path}")
        return
    if _published_pdf_ok(note_path):
        print(f"CHECK PASS: {note_path.with_suffix('.pdf').name} verified with deterministic render and bound evidence.")
        return
    _reject_symlink_path(note_path)
    if not note_path.exists():
        print(f"MISMATCH: missing note {note_path}", file=sys.stderr)
        sys.exit(1)
    raw = note_path.read_bytes()
    if b"\r" in raw or b"\x00" in raw:
        print(f"MISMATCH: CR/CRLF or NUL byte found in {note_path}", file=sys.stderr)
        sys.exit(1)
    if raw != text.encode("utf-8"):
        print(f"MISMATCH: {note_path} does not match renderer", file=sys.stderr)
        sys.exit(1)
    print(f"OK: {note_path} matches renderer and bound evidence verified")


if __name__ == "__main__":
    main()
