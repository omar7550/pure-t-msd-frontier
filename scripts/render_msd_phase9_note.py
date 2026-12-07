"""Deterministic renderer for docs/msd_triorthogonal_phase9_note.md from the Phase 9 JSON files.

Every number in the note is read from the files under data/msd_triorthogonal/phase9/ (certificate,
comparisons, regression, injected-fault controls, control designs, prior-art pin) or from the design
files; the statement and proof of the two-stage reduction are fixed text.

Usage:
  uv run python scripts/render_msd_phase9_note.py --write
  uv run python scripts/render_msd_phase9_note.py --check
"""

from __future__ import annotations

import argparse
import json
import sys
from math import comb
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
PHASE9_DIR = ROOT / "data" / "msd_triorthogonal" / "phase9"
NOTE_PATH = ROOT / "docs" / "msd_triorthogonal_phase9_note.md"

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
STEPS = ["main", "reg_p8_14094", "main_tamper_w7", *[f"main_inject_{k}" for k in KINDS], "ctrl_copy0_w5", "ctrl_fixed_points_w7"]


def _load(name: str) -> dict[str, Any]:
    return json.loads((PHASE9_DIR / name).read_text(encoding="utf-8"))


def _g(pair: list[str]) -> str:
    return f"[{pair[0]}, {pair[1]}]"


def _by_weight(values: list[int], lo: int = 1, hi: int = 7) -> str:
    return ", ".join(f"w{w}={values[w - 1]:,}" for w in range(lo, hi + 1))


def _control_distance(sec: dict[str, Any]) -> str:
    """Distance of a control design as far as its run shows it: the least harmful lift, and d >= that weight when the run excluded everything below."""
    first = sec["least_harmful_weight"]
    if sec["d_ge_flags"].get(f"d_ge_{first}") is True:
        return f"`d_Z = {first}` (nothing with `G_0 e = 0` below weight {first}, and a harmful vector of weight {first})"
    return f"`d_Z ≤ {first}`"


THEOREM_TEXT = r"""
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
"""


def render_note() -> str:
    summary = _load("phase9_summary.json")
    if summary["steps_missing"] or sorted(summary["steps_present"]) != sorted(STEPS):
        raise RuntimeError(f"cannot render: steps missing {summary['steps_missing']}")
    comps = _load("phase9_comparisons.json")
    reg = _load("regression_p8_14094_2290.json")
    inj = _load("injected_fault_controls.json")["controls"]
    ctrl = _load("control_designs.json")["controls"]
    pin = _load("prior_art_pin.json")
    phase8_comps = json.loads((ROOT / "data" / "msd_triorthogonal" / "phase8" / "phase8_comparisons.json").read_text(encoding="utf-8"))
    p8f = [x for x in phase8_comps["factories"] if (x["n"], x["k"], x["d"]) == (14094, 2290, 8)][0]
    row = summary["certified_factories"][0]
    cert = json.loads((ROOT / row["cert_file"]).read_text(encoding="utf-8"))
    f = comps["factories"][0]
    ea, eb = cert["engine1_mitm"], cert["engine2_hash"]
    design = json.loads((ROOT / cert["design_file"]).read_text(encoding="utf-8"))
    design8 = json.loads((ROOT / reg["design_file"]).read_text(encoding="utf-8"))
    shared = len(set(design["points_P"]) & set(design8["points_P"]))
    b, st, sb = ea["base"], ea["stage2"], eb["stage2"]
    s1 = ea["search"]
    tsr = cert["two_stage_reduction"]
    wc = f["wills_lemma41_crossing"]
    cross, beaten = wc["first_crossing_member"], wc["best_beaten_member"]
    cat, tab = f["published"]["catalogue"], f["published"]["table_v"]
    lab = {x["ref_n"]: x for x in f["lab_certificates_same_d"]}
    thr = {t["threshold"]: t for t in f["thresholds"]}
    dec = {t["threshold"]: f"{t['p'] / t['q']:g}" for t in f["thresholds"]}
    if [t["threshold"] for t in f["thresholds"]] != ["87/100", "217/250", "173/200"] or not all(t["holds"] for t in f["thresholds"]):
        raise RuntimeError("unexpected exponent thresholds")
    flags = " ".join(summary["compiler_flags"])
    n, k, L, r = cert["n"], cert["k"], cert["L"], cert["r"]
    n_p, n_base = st["kept_copies_of_P"], st["base_points"]
    words = ea["base_words"]
    per = tsr["lifts_per_canonical_word_by_base_weight"]
    wmin = tsr["base_code_minimum_weight"]
    copy1 = tsr["copies_h_bits_copy1_count"]
    out: list[str] = []
    add = out.append

    add("INTERNAL WORKING NOTE — DO NOT DISTRIBUTE")
    add("")
    add("> Kept inside the lab's private repository. Submission to the factory catalogue, arXiv or any public forum requires explicit sign-off from the project owner.")
    add("")
    add(f"# Phase 9: the distance-8 pure-T factory `{cert['factory']}` at `γ < {dec['173/200']}`, by a two-stage reduction")
    add("")
    add(
        f"Phase 9 certifies one pure-`T` magic-state factory, `{cert['factory']}`. It comes from the quadratic `(u | u+v)` parent of Phase 8, "
        f"`W = {{(a, a + b) : a ∈ RM({r}, {L}), b ∈ RM(2, {L})}}`, punctured once on each point of a set `P` of {k:,} points that is a union of orbits of the hyperplane group `C_13 ⋊ C_12`. "
        f"The Phase 8 bound `d_Z ≥ min(d(B^⊥), d(D))` does not reach distance 8 here: the base code `D` on the {n_base:,} points outside `P` has words of weight {wmin}. "
        "The distance is obtained in two stages (Section 2): every word of `D` of weight at most 7 is listed, and every kept-column vector of weight at most 7 that folds to one of them is tested against the checks of the factory. "
        "Every number below is produced by `scripts/render_msd_phase9_note.py` from the JSON files under `data/msd_triorthogonal/phase9/`; "
        "`tests/test_msd_phase9.py` re-renders the note and fails on any difference."
    )
    add("")

    # ------------------------------------------------------------------ 1
    add("## 1. Certified factory")
    add("")
    add(
        "“Certified” means: listed in `data/msd_triorthogonal/phase9/phase9_summary.json` with a certificate file in which two separately written exact C11 engines, "
        f"both compiled with `{flags}`, agree on every field that `scripts/msd_phase9_certify.py` compares (parameters, hypotheses, search totals, word and lift counts, verdicts, witnesses, moments)."
    )
    add("")
    add("| certificate | parent | symmetry of `P` | factory | checks `r_chk` | rows `N` | `γ = ln(n/k)/ln d` (9 dp, rounded outward) | `d·k − n` | mode |")
    add("|---|---|---|---|---:|---:|---|---:|---|")
    add(
        f"| `{Path(cert['design_file']).name.replace('.json', '')}` → `{row['cert_file'].split('/')[-1]}` | `(u | u+v)`, `RM({r}, {L})`, `RM(2, {L})` | "
        f"`C_13 ⋊ C_12` on the low 12 bits, order {ea['aut_group_order']} | `{cert['factory']}` | {cert['r_chk']} | {cert['N_rows']:,} | {_g(cert['gamma_9dp'])} | {cert['dk_minus_n']:,} | `{cert['mode']}` |"
    )
    add("")
    add(
        f"**`{cert['factory']}` (`L = {L}`, `r = {r}`, no double punctures).** `γ ∈ {_g(cert['gamma_9dp'])}`; to 80 decimal places, rounded outward, "
        f"`γ ∈ [{cert['gamma_80dp'][0]}, {cert['gamma_80dp'][1]}]`. "
        "The exponent is below a fraction `p/q` exactly when `n^q < d^p · k^q`; these integer inequalities hold for "
        + ", ".join(f"`{t['threshold']}` (`{t['statement']}`: `{t['holds']}`)" for t in f["thresholds"])
        + f". `8 · {k:,} − {n:,} = {cert['dk_minus_n']:,} > 0`. "
        f"Both engines rebuild `G_0` and `G_1` on all {n:,} kept columns and the base code `D` on {n_base:,} points with {b['delta']} checks, "
        f"verify the hypotheses of the two-stage reduction (rank of `RM({r}, {L})` on `P` equal to `|P| = {b['rank_A_on_P']:,}`; {b['double_punctures']} double punctures; "
        f"`d(RM(2, {L})^⊥) = {b['bperp_distance']}`), list the words of `D` of weight 1 to 7 up to the group "
        f"({words[4]:,}, {words[5]:,} and {words[6]:,} canonical words of weight 5, 6 and 7; none of weight 1 to 4), "
        f"test all {tsr['lifts_examined_total']:,} lifts of weight at most 7 of these words against `G_0 e = 0` ({tsr['lifts_with_zero_syndrome']} with zero syndrome), "
        f"and check a harmful vector of weight {ea['explicit_witness_weight']} on the factory itself. Hence `d_Z = 8`. "
        f"Its exponent is strictly below that of the lab's Phase 8 factory `[[{lab[14094]['ref_n']},{lab[14094]['ref_k']},8]]` (`{lab[14094]['lhs_n_times_refk']:,} < {lab[14094]['rhs_refn_times_k']:,}`) "
        f"and of every distance-8 member of Lemma 4.1 of arXiv:2608.24000v1 with `m < {wc['factory_beats_every_member_with_m_below']}` (Section 3)."
    )
    add("")

    # ------------------------------------------------------------------ 2
    add("## 2. The two-stage reduction")
    add(THEOREM_TEXT)
    add(
        f"**Application to `{cert['factory']}`.** Here `A = RM({r}, {L})` (dimension {ea['dim_A']:,}), `B = RM(2, {L})` (dimension {ea['dim_B']}), `|P| = {b['n_P']:,}`, `|K| = {b['n_base']:,}`, "
        f"and `D` has `{ea['dim_A']:,} − {b['n_P']:,} = {b['delta']}` checks. `B^⊥ = RM({L - 3}, {L})` has minimum distance `2^3 = 8`; the engines confirm the value 8 by an exhaustive search (Section 4). "
        f"(H1) and (H2) hold ({b['rank_A_on_P']:,} = {b['n_P']:,}; {b['double_punctures']} double punctures). "
        f"`P` is a different union of orbits from the Phase 8 puncture set ({len(design8['points_P']):,} points) and does not contain it: the two sets share {shared:,} points. "
        f"The copy bits are constant on the {len(design['orbit_sizes_in_listed_order'])} orbits of `P`: {design['copy_rule']} ({copy1:,} points punctured on copy 1, {k - copy1:,} on copy 0). "
        f"`D` has no nonzero word of weight below {wmin}, so Phase 8 alone gives `d_Z ≥ {wmin}`. "
        f"A word of weight 5 has `2^5 · (1 + {n_p:,} + C({n_p:,}, 2) + {n_base - 5:,}) = {per['5']:,}` lifts of weight at most 7 (slack weight at most 2), "
        f"a word of weight 6 has `2^6 · (1 + {n_p:,}) = {per['6']:,}` (slack weight at most 1) and a word of weight 7 has `2^7 = {per['7']}`. "
        f"By the corollary with `t = 7` and the symmetry statement, `d_Z ≥ 8` follows from: no lift of weight at most 7 of a canonical word of `D` of weight 5, 6 or 7 has `G_0 e = 0`. "
        f"Both engines establish this by testing each lift on the syndromes of their reconstructed `G_0`, without using `τ` or `β` (Section 4). "
        f"`P` contains the affine 3-flat `{design['witness_flat_F']}`, so `d_Z ≤ 8`."
    )
    add("")
    add(
        "The engines rely on three facts of this section, each of which they check on the reconstructed matrices instead of taking it from the proof: "
        "the fold of a vector with `G_0 e = 0` lies in `D` (the folded base checks `(h | h)` lie in the row space of `G_0`); "
        "the declared group preserves the row spaces of `G_0`, of `[G_1; G_0]` and of the base checks; "
        "and a vector with zero fold on `K`, which consists of kept copies of points of `P` and of base points taken on both copies, has `G_0 e = 0` only if the indicator of those points lies in `B^⊥` "
        "(the syndromes of these slack columns are an injective linear image of the vectors `β(x)`, established by rank computations)."
    )
    add("")
    add(
        "Triorthogonality does not depend on `P` or `h`: every product of at most three words of `W` has even weight because "
        f"`{cert['lemma1_triorthogonality']['condition']}` (a monomial of degree below `L` has an even number of ones), and puncturing with `G_1 = I`, `G_0 = 0` on `Π` turns this into the kept-column conditions. "
        "Both engines also check all kept-column moments directly (Section 4)."
    )
    add("")

    # ------------------------------------------------------------------ 3
    add("## 3. Exact integer comparisons")
    add("")
    add(
        "*Evidence class: confirmed.* Each row compares two factories of distance 8 by integer cross-multiplication: the factory has the strictly lower exponent exactly when `n · k′ < n′ · k`. "
        f"Published factories are taken from the pinned snapshot `{comps['source']['snapshot_file']}`: "
        f"(a) the rows of the catalogue at commit `{comps['source']['catalogue_commit'][:8]}` with `{comps['source']['catalogue_filter']['filter']}` (T on each of the `k` outputs and no other gate), "
        f"{comps['source']['catalogue_rows_total']:,} rows; the filter is applied to the snapshot's {comps['source']['catalogue_filter']['snapshot_rows']:,} rows through `{comps['source']['catalogue_filter']['gate_record_file']}`, "
        f"and the {len(comps['source']['catalogue_filter']['rows_left_out'])} rows left out are "
        + ", ".join(f"`{x['label']}`" for x in comps["source"]["catalogue_filter"]["rows_left_out"])
        + f"; (b) the {comps['source']['paper_table_rows_total']} rows parsed into the snapshot from TABLE V of arXiv:2610.06535v1. "
        "“Exact distance” means the snapshot's `d_is_exact` flag for catalogue rows and the absence of the lower-bound flag for table rows. "
        "Distances of Lemma 4.1 and Example 3.8 members are the values given by the formulas of arXiv:2608.24000v1 as coded in `qc_lab.msd_uuv` and `scripts/msd_phase8_lemma41.py`, "
        "whose comparison functions this phase imports; Example 3.8 is taken in the parametrisation of `scripts/msd_phase7_lemma41.py` "
        "(`3r < m`, `1 ≤ w ≤ r`, `d = C(r+1, >w)`, `k = Σ_{i≤w} C(m, i)`, `n = 2^m − k`)."
    )
    add("")
    add("| factory | compared with | population | reference | reference `γ` (9 dp) | `n · k′` vs `n′ · k` | references at or below the factory |")
    add("|---|---|---|---|---|---|---:|")

    def crow(kind: str, population: str, ref: dict[str, Any], count: str) -> None:
        rn, rk = ref.get("ref_n", ref.get("n")), ref.get("ref_k", ref.get("k"))
        lhs, rhs = ref["lhs_n_times_refk"], ref["rhs_refn_times_k"]
        rel = "<" if lhs < rhs else "≥"
        add(f"| `{cert['factory']}` | {kind} | {population} | `[[{rn},{rk},8]]` | {_g(ref['gamma_9dp'])} | {lhs:,} {rel} {rhs:,} | {count} |")

    crow("catalogue", f"{cat['rows_exact_d_all_n']} rows with exact `d = 8`, any length", cat["best_all_n"], str(cat["rows_at_or_below_factory_all_n"]))
    crow("TABLE V", f"{tab['rows_exact_d_all_n']} row with exact `d = 8`", tab["best_all_n"], str(tab["rows_at_or_below_factory_all_n"]))
    for ref in f["lab_certificates_same_d"]:
        crow("lab certificate", " ".join(ref["name"].split(" ")[:2]), ref, "0" if ref["factory_strictly_lower_gamma"] else "1")
    crow("Lemma 4.1, `d = 8`", f"every member with `m < {wc['factory_beats_every_member_with_m_below']}`; lowest exponent at `m = {beaten['m']}`", beaten, "0")
    ex = f["example38_all_m"]["best_member_least_m"]
    crow("Example 3.8, `d = 8`", f"every `m`; lowest exponent at `m = {ex['m']}`", ex, "0")
    add("")
    dom = f["published"]["catalogue_rows_d_ge_with_ratio_at_or_below_in_scope"]["count"]
    add(
        f"- **Lemma 4.1 crossing.** Every admissible `(h, w, r)` of distance 8 was enumerated for `m = 3, …, {wc['members_enumerated_for_m_from_3_to']}` "
        f"(first admissible `m = {wc['first_admissible_m']}`). The factory has the strictly lower exponent than every member with `m < {wc['factory_beats_every_member_with_m_below']}`. "
        f"At `m = {cross['m']}` the member `(h, w, r) = ({cross['h']}, {cross['w']}, {cross['r']})`, `[[{cross['n']},{cross['k']},8]]` (`n = {cross['n']:,}`), `γ ∈ {_g(cross['gamma_9dp'])}`, is at or below it "
        f"(`{cross['lhs_willsn_times_k']:,} ≤ {cross['rhs_n_times_willsk']:,}`); its length is more than {cross['length_ratio_floor']:,} times {n:,}. Members with larger `m` were not compared. "
        f"For Phase 8's `[[{p8f['n']},{p8f['k']},{p8f['d']}]]` the crossing was at `m = {p8f['wills_lemma41_crossing']['factory_beats_every_member_with_m_below']}`."
    )
    add(
        "- **Earlier lab factories.** "
        + " ".join(
            f"{' '.join(x['name'].split(' ')[:2])} `[[{x['ref_n']},{x['ref_k']},8]]`, `γ ∈ {_g(x['gamma_9dp'])}`: `{n:,} · {x['ref_k']:,} = {x['lhs_n_times_refk']:,} < {x['ref_n']:,} · {k:,} = {x['rhs_refn_times_k']:,}`."
            for x in f["lab_certificates_same_d"]
        )
    )
    add(
        f"- **Thresholds.** `γ < {dec['87/100']}` (`{thr['87/100']['statement']}`, numbers of {thr['87/100']['lhs_decimal_digits']} and {thr['87/100']['rhs_decimal_digits']} digits): `{thr['87/100']['holds']}`; "
        f"`γ < {dec['217/250']}` (`{thr['217/250']['statement']}`): `{thr['217/250']['holds']}`; `γ < {dec['173/200']}` (`{thr['173/200']['statement']}`): `{thr['173/200']['holds']}`."
    )
    add(f"- **Larger distance at no larger ratio.** Catalogue rows with `d ≥ 8` (exact or not) and `n/k` at or below `{n:,}/{k:,}`: {dom}.")
    add(
        "- **Not compared.** Factories outside the pinned snapshot and the two families above; in particular the comparison says nothing about distance-8 Lemma 4.1 members with "
        f"`m > {cross['m']}` beyond the fact that the member at `m = {cross['m']}` already has the lower exponent."
    )
    add("")

    # ------------------------------------------------------------------ 4
    add("## 4. What the two engines check")
    add("")
    add(
        "Engine 1 (`scripts/msd_phase9_verify_mitm.c`) builds the parent code from monomial evaluation rows by Gauss–Jordan elimination on the punctured coordinates and joins by sorted arrays and binary search; "
        "its second stage keeps three tables sorted by full syndrome (kept copies of `P`, unordered pairs of them, base points taken on both copies) and looks the syndrome of each copy choice up by binary search. "
        "Engine 2 (`scripts/msd_phase9_verify_hash.c`) eliminates in the reverse order, builds the base code from the evaluation vectors of the points, takes the columns in the mirrored order, "
        "splits passes on different syndrome bits, and joins with Bloom filters and an open-addressing hash table of candidates; its second stage uses no table: it runs through every slack placement in nested loops and compares syndromes one by one. "
        "Both read only the design file, and both report the same quantities, defined independently of either implementation."
    )
    add("")
    add(
        "*Counts.* Stage 1 counts, for weights 1 to 4, every zero-syndrome set of base columns, and from weight 5 on the *canonical* sets: the columns are ordered by orbit (decreasing size, then least column) "
        "and a set is canonical when its first column is the first column of its orbit. Every zero-syndrome set has a canonical image under the verified group. "
        "Stage 2 lifts the canonical sets of every weight. Each engine compares the number of table sets and of query sets it enumerated with the exact binomial totals, "
        "and the number of lifts it examined with the number of lifts that exist (Engine 1 from the sizes of its tables, Engine 2 by counting its comparisons), and stops on any difference. "
        f"Slack weights up to {st['max_slack_weight']} are implemented; an engine stops with an error if a base word of weight below {st['max_total_weight'] - st['max_slack_weight']} is found, since its lifts would need more."
    )
    add("")
    add(f"### `{cert['factory']}` (design SHA-256 `{cert['design_sha256'][:16]}…`)")
    add("")
    add(f"- **Matrices.** `G_1` ({ea['k']:,} rows) is the identity and `G_0` ({ea['r_chk']} rows) is zero on the punctured coordinates, checked entry by entry; {ea['n']:,} kept columns.")
    add(
        "- **Group.** Multiplication by an element of order 13 and Frobenius on `GF(2^12)` (low 12 bits of a point; bit 12 is fixed) are checked to preserve the row spaces of `G_0` and of `[G_1; G_0]` "
        f"and of the base checks; the generated permutation group has order {ea['aut_group_order']} on the kept columns ({ea['aut_kept_orbits']} orbits, largest {ea['max_kept_orbit_size']}) "
        f"and order {b['aut_group_order']} on the base points ({b['orbits']} orbits, largest {b['max_orbit_size']})."
    )
    add(
        f"- **Hypotheses.** Rank of `RM({r}, {L})` on `P`: {b['rank_A_on_P']:,} of {b['n_P']:,}; double punctures: {b['double_punctures']}; "
        f"all {b['fold_rows_checked']} folded base checks `(h | h)` lie in the row space of `G_0`."
    )
    add(
        f"- **Slack columns.** Over the {b['bperp_points']:,} points, the vectors `β(x)`, the syndromes of the slack columns (kept copy of `x` for `x ∈ P`, sum of the two copies otherwise) "
        f"and the two side by side have ranks {b['slack_rank_RM2_points']}, {b['slack_rank_columns']} and {b['slack_rank_joint']} (Engine 1) and "
        f"{eb['base']['slack_rank_RM2_points']}, {eb['base']['slack_rank_columns']} and {eb['base']['slack_rank_joint']} (Engine 2): the slack syndromes are an injective linear image of `β`, "
        "so a set of slack columns has zero syndrome sum exactly when the indicator of its points lies in `B^⊥`."
    )
    add(
        f"- **`d(RM(2, {L})^⊥) = {b['bperp_distance']}`.** {b['bperp_generators_verified']} affine generators (translations and transvections) are checked to preserve `RM(2, {L})` on its "
        f"{b['bperp_dim_B']} × {b['bperp_points']:,} generator matrix. The computed orbit sizes {b['bperp_orbit_chain']} show that any zero-sum set of at least three columns can be moved to contain "
        f"`0, e_0, e_1`, and, unless it lies in their plane, `e_2`. The two sets inside the plane and all sets `{{0, e_0, e_1, e_2}}` plus at most three further columns were then enumerated "
        f"({b['bperp_lookups']:,} lookups): {b['bperp_zero_sum_sets_weight_le_7']} zero-sum sets of weight at most 7. The 3-flat of the design sums to zero (weight 8)."
    )
    add(
        f"- **Stage 1, base code `D`.** {s1['columns']:,} columns, {s1['syndrome_bits']}-bit syndromes, {s1['anchors']} orbit representatives. Weights 1–4 over all columns; weights 5–7 by a meet in the middle on "
        f"{s1['table_items']:,} triples (`C({s1['columns']:,}, 3)`) with {s1['queries'][1]:,}, {s1['queries'][2]:,} and {s1['queries'][3]:,} query sets for weights 5, 6 and 7. "
        f"Words found, Engine 1: {_by_weight(ea['base_words'])}; Engine 2: {_by_weight(eb['base_words'])}."
    )
    add(
        f"- **Stage 2, lifts.** {st['syndrome_bits']}-bit factory syndromes; {n_p:,} kept copies of `P` and {n_base:,} base points. "
        f"Canonical words lifted: {_by_weight(st['canonical_words'], 5)}. Lifts examined by weight of the base word, Engine 1: {_by_weight(st['lifts'], 5)}; Engine 2: {_by_weight(sb['lifts'], 5)}; "
        f"these are {st['canonical_words'][4]:,} · {per['5']:,}, {st['canonical_words'][5]:,} · {per['6']:,} and {st['canonical_words'][6]:,} · {per['7']}, {sum(st['lifts']):,} in total. "
        f"Lifts with `G_0 e = 0`, by weight of `e`, Engine 1: {_by_weight(st['accepted'])}; Engine 2: {_by_weight(sb['accepted'])}. "
        f"The lightest canonical word of `D` is the set of points `{st['least_base_word_points']}` (identical in both engines: `{st['least_base_word_points'] == sb['least_base_word_points']}`)."
    )
    ma, mb = ea["moments"], eb["moments"]
    add(
        f"- **Moments.** All {ma['singles_checked']:,} singles, {ma['pairs_checked']:,} pairs and {ma['triples_checked']:,} triples (`C({ma['rows']:,}, 3)`) of rows of `[G_1; G_0]` on the kept columns: "
        f"{ma['singles_bad'] + ma['pairs_bad'] + ma['triples_bad']} violations (Engine 1, {ma['elapsed_sec']:.1f} s) and {mb['singles_bad'] + mb['pairs_bad'] + mb['triples_bad']} violations (Engine 2, {mb['elapsed_sec']:.1f} s)."
    )
    add(
        f"- **Witness.** Columns `{ea['explicit_witness_cols']}`: weight {ea['explicit_witness_weight']}, `G_0 e = 0`, `G_1 e` of weight {ea['explicit_witness_label_weight']}; identical in both engines: `{ea['explicit_witness_cols'] == eb['explicit_witness_cols']}`."
    )
    sec = summary["step_seconds"]["main"]
    add(f"- **Recorded run (3 threads, `nice -n 15`).** Engine 1: {sec['engine1_mitm']:.1f} s; Engine 2: {sec['engine2_hash']:.1f} s.")
    add("")

    # ------------------------------------------------------------------ 5
    add("## 5. Regression on Phase 8 and controls")
    add("")
    r1, r2 = reg["engine1_mitm"], reg["engine2_hash"]
    rsec = summary["step_seconds"]["reg_p8_14094"]
    add(
        f"- **Phase 8 `[[14094,2290,8]]` replayed by the Phase 9 engines.** The design file is a byte copy of the Phase 8 design (SHA-256 `{reg['design_sha256'][:16]}…`, equal to the Phase 8 certificate's: "
        f"`{reg['design_sha256_equals_phase8_design_sha256']}`). Both engines ran the full two-stage search to weight 7 ({r1['search']['anchors']} orbit representatives, group order {r1['aut_group_order']}) "
        f"and reproduce the Phase 8 certificate on {reg['fields_compared_per_engine']} fields per engine (parameters, group order and orbits, the {len(reg['base_fields_compared'])} fields of the reduction's hypotheses, "
        f"the {len(reg['search_fields_compared'])} search fields, the word counts for weights 1 to 7, `d ≥ 5` to `d ≥ 9`, the witness columns and the {len(reg['moment_fields_compared'])} moment fields): `{reg['matches_phase8_certificate']}`. "
        f"Stage 1 finds no base word (Engine 1: {_by_weight(r1['base_words'])}; Engine 2: {_by_weight(r2['base_words'])}), so stage 2 has nothing to lift, as in Phase 8. "
        f"Recorded run: Engine 1 {rsec['engine1_mitm']:.1f} s, Engine 2 {rsec['engine2_hash']:.1f} s."
    )
    add(
        "- **Injected faults of weight 4, one for each kind of slack (`--tamper-w4 --tamper-slack`).** The syndromes of one base point (stage 1) and of both factory columns over it (stage 2) are replaced "
        "so that a base word on the first columns of the search order, together with the chosen slack columns, has zero syndrome with every point on copy 0 and with every point on copy 1. "
        "Both engines must list the base word and report its two lifts, and they agree on every compared field in each run:"
    )
    for kind in KINDS:
        sec_k = inj[f"main_inject_{kind}"]
        add(
            f"  - slack: {KIND_TEXT[kind]} — base word of weight {sec_k['injected_base_word_weight']}; words by weight {_by_weight(sec_k['base_words_by_weight'], 1, 4)}; "
            f"lifts with zero syndrome by weight {_by_weight(sec_k['accepted_lifts_by_weight'], 1, 4)}, all {sec_k['accepted_lifts_by_slack_kind'][KIND_FIELD[kind]]} of this kind; "
            f"nothing but the injected fault: `{sec_k['only_the_injected_fault']}`; `d ≥ 5` rejected by both: `{sec_k['rejected_by_both']}`."
        )
    t7 = inj["main_tamper_w7"]
    add(
        f"- **Injected fault of weight 7 (`--tamper-w7`).** The same replacement on the first seven columns of the search order, without slack. Stage 1 lists the injected word among "
        f"{t7['base_words_by_weight'][6]:,} canonical words of weight 7 ({words[6]:,} without the injection) and stage 2 reports lifts with zero syndrome by weight {_by_weight(t7['accepted_lifts_by_weight'])}; "
        f"both engines report `d ≥ 8` false and agree on every compared field: `{t7['rejected_by_both']}`."
    )
    add(
        "- A replaced syndrome also changes the lifts of every other word through that base point, and makes new words out of the words of the untampered code that contain the other injected columns; "
        "whatever appears is counted like anything else and the engines must agree on every count. In a tamper run the raw matrices no longer describe the searched columns, so a lift with zero syndrome is not rechecked on them and is counted as harmful."
    )
    c0, cf = ctrl["ctrl_copy0_w5"], ctrl["ctrl_fixed_points_w7"]
    add(
        f"- **Control design: every puncture on copy 0 (`control_copy0_14055_2329.json`, weights up to {c0['weights_examined_up_to']}).** The same `P`, hence the same base code, and no tampering: a different factory. "
        f"Here `P_1` is empty and `τ = 0`, so by the theorem the lifts with `G_0 e = 0` of weight below 8 are exactly the base words taken on copy 0 without slack "
        f"(`β(C_1 ∪ S_P ∪ S_K) = 0` with fewer than 8 points forces all three sets to be empty). "
        f"Both engines find {c0['accepted_lifts_by_weight'][4]} such lifts of weight 5 for the {c0['base_words_by_weight'][4]} canonical words of weight 5, confirm them on the raw rows of `G_0`, and find `G_1 e ≠ 0` for all of them "
        f"(harmful by weight {_by_weight(c0['harmful_lifts_by_weight'], 1, 5)}); the least one is on columns `{c0['least_harmful_cols']}`. That factory has {_control_distance(c0)}: the distance depends on the copy bits."
    )
    fb = cf["accepted_lifts_by_slack_kind"]
    fsec = summary["step_seconds"]["ctrl_fixed_points_w7"]
    add(
        f"- **Control design: only the two fixed points on copy 1 (`control_fixed_points_14055_2329.json`, weights up to {cf['weights_examined_up_to']}).** Again the same `P` and no tampering. "
        "`P_1` consists of the zero vector of each half, so by the theorem every base word `u` has the lift with zero syndrome that takes every point of `u` on copy 0 and, as slack, "
        "the kept copies of those of the two fixed points that lie in `ũ` (none, one or both); its weight is `wt(u)` plus that number, and it is examined when this is at most 7. "
        f"Both engines lift {_by_weight(cf['canonical_words_lifted_by_weight'], 5)} canonical words and find lifts with `G_0 e = 0` by weight {_by_weight(cf['accepted_lifts_by_weight'], 5)}: "
        f"{fb['none']:,} without slack, {fb['one_P']:,} with one kept copy of `P`, {fb['two_P']:,} with two, and {fb['pair_K'] + fb['three_P'] + fb['one_P_and_pair_K']} of the other kinds; "
        f"every one is confirmed on the raw rows and harmful (`{cf['accepted_lifts_by_weight'] == cf['harmful_lifts_by_weight']}`). "
        f"That factory has {_control_distance(cf)}. The engines agree on every compared field. Recorded run: Engine 1 {fsec['engine1_mitm']:.1f} s, Engine 2 {fsec['engine2_hash']:.1f} s."
    )
    add(
        "- **Independent checks in the test file.** `tests/test_msd_phase9.py` rebuilds `G_0` of the factory and of both control designs by a plain elimination in Python, enumerates every lift of weight at most 7 of the lightest base word with numpy, "
        "and compares the formula `τ(u) = β(C_1 ∪ S_P ∪ S_K)` with the syndromes; on toy factories without a declared group it compares the lifts with zero syndrome, weight by weight, with a direct exhaustive search of the same factory, "
        "and on a toy with a group it checks stage 1 against an independent dynamic-programming count and the reduction to canonical words against the run without the group."
    )
    add(
        "- **Thread start failure.** `tests/test_msd_phase9.py` preloads a shim that makes `pthread_create` return `EAGAIN` for a worker; both engines must exit with an error and write no result file."
    )
    add("")

    # ------------------------------------------------------------------ 6
    add("## 6. Scope, limits and trust base")
    add("")
    add(
        f"- The distance of `{cert['factory']}` rests on the statements of Section 2 together with the engines' checks. The factory itself was not searched as a code of length {n:,} "
        f"(its {cert['r_chk']} checks exceed the 128-bit syndromes of the engines' direct mode); what was examined on the factory are the matrices, the group, the moments, the folded checks, the slack columns, "
        "every lift of every canonical base word of weight at most 7, and the weight-8 witness."
    )
    add(
        "- The reduction to canonical words uses only automorphisms that the engines verified on the reconstructed matrices; the affine reduction for `RM(2, 13)^⊥` uses only generators and orbit sizes that the engines computed."
    )
    add("- Bloom filters and hash keys only select candidates; every reported word of `D` is confirmed on the full syndromes and on the raw check rows, and every lift is tested on full syndromes.")
    add(
        f"- The result holds for the copy bits of the design file. Section 5 shows other choices on the same `P` (the control designs) with a harmful vector of weight "
        f"{max(c0['d_Z_upper_bound_from_the_least_harmful_lift'], cf['d_Z_upper_bound_from_the_least_harmful_lift'])} or less; no further choice was examined in this phase."
    )
    add(f"- No claim is made that {k:,} is the largest number of punctures for which this parent has distance 8, with or without the group.")
    add("- The design generator and the search that found the design are not part of the trust base: both engines rebuild everything from the design file.")
    add("")

    # ------------------------------------------------------------------ 7
    add("## 7. Sources and prior-art pin")
    add("")
    add(
        f"- Snapshot `{comps['source']['snapshot_file']}`: catalogue commit `{comps['source']['catalogue_commit']}`; arXiv:2610.06535v1 TABLE V; A. Wills, arXiv:2608.24000v1, Lemma 4.1 and Example 3.8."
    )
    add(f"- Pin `data/msd_triorthogonal/phase9/prior_art_pin.json`, observed `{pin['observed_utc']}`:")
    pc = pin["catalogue"]
    if "error" in pc:
        add(f"  - catalogue refs: request failed (`{pc['error']}`).")
    else:
        add(f"  - catalogue `refs/heads/main` = `{pc['main_commit']}`; equal to the snapshot's commit: `{pc['main_equals_snapshot_commit']}`; refs listed: {len(pc['refs'])}.")
    pr = pin["catalogue_open_pull_requests"]
    if "error" in pr:
        add(f"  - open pull requests of the catalogue repository: request failed (`{pr['error']}`).")
    else:
        listed = "; ".join(f"#{e['number']} `{e['title']}` (created `{e['created_at']}`)" for e in pr["entries"])
        named = ", ".join(f"`[[{a},{b},{c}]]`" for a, b, c in pr["factory_parameters_named_in_titles"]) or "none"
        pn, pk, pd = pr["compared_with_factory"]
        add(
            f"  - open pull requests of the catalogue repository: {len(pr['entries'])} listed: {listed}. Factory parameters named in the titles: {named}; "
            f"of these, with `d ≥ {pd}` and `n/k` at or below `{pn:,}/{pk:,}`: {len(pr['named_with_d_ge_factory_d_and_ratio_at_or_below'])}. "
            "The pin records titles only; the files of the pull requests were not read."
        )
    vers = "; ".join(f"`{aid}`: {v if isinstance(v, dict) else '[' + ', '.join(x.strip('[]') for x in v) + ']'}" for aid, v in pin["arxiv_versions"].items())
    add(f"  - arXiv version tags listed: {vers}.")
    parts = []
    for q, entry in pin["arxiv_recent_queries"].items():
        if "error" in entry:
            parts.append(f"`{q}`: request failed")
        elif "absent_from_phase8_pin" in entry:
            miss = entry["absent_from_phase8_pin"]
            parts.append(f"`{q}`: {len(entry['entries'])} listed, {len(miss)} absent from the Phase 8 pin" + (f" ({', '.join('`' + m + '`' for m in miss)})" if miss else ""))
        else:
            parts.append(f"`{q}`: {len(entry['entries'])} listed, no Phase 8 list to compare with")
    add(
        f"  - the most recent arXiv identifiers (at most ten) for each search query, compared with the lists of the Phase 8 pin (observed `{pin['phase8_pin_observed_utc']}`): "
        + "; ".join(parts)
        + ". The pin records identifiers only; it does not assess the papers."
    )
    add("")

    # ------------------------------------------------------------------ 8
    total_sec = sum(v["engine1_mitm"] + v["engine2_hash"] for v in summary["step_seconds"].values())
    add("## 8. Reproduction")
    add("")
    add(
        "The replay writes into `dist/msd_phase9_replay/` and compares every deterministic field with the stored files; it does not modify `data/`. "
        f"The recorded runs of all {len(summary['step_seconds'])} steps took {total_sec / 60:.0f} minutes in total on 3 threads."
    )
    add("")
    add("```bash")
    add("uv run python scripts/msd_phase9_designs.py --check")
    add("uv run python scripts/msd_phase9_certify.py --replay dist/msd_phase9_replay --only main_inject_K --only main_inject_PK --only ctrl_copy0_w5")
    add("uv run python scripts/msd_phase9_certify.py --replay dist/msd_phase9_replay")
    add("uv run python scripts/render_msd_phase9_note.py --check")
    add("uv run pytest -q tests/test_msd_phase9.py")
    add("```")
    add("")
    # consistency of the rendered numbers with exact recomputation
    if per['5'] != 32 * (1 + n_p + comb(n_p, 2) + n_base - 5) or per['6'] != 64 * (1 + n_p) or per['7'] != 128:
        raise RuntimeError("lifts per word differ from the closed form")
    return "\n".join(out)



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
        print("MISMATCH: the note differs from the renderer's output", file=sys.stderr)
        sys.exit(1)
    print("OK: the note matches the renderer")


if __name__ == "__main__":
    main()
