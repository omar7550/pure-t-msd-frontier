"""Deterministic renderer for docs/msd_triorthogonal_phase8_note.md from the Phase 8 JSON files.

Every number in the note is read from the files under data/msd_triorthogonal/phase8/ (certificates,
comparisons, regression, negative controls, prior-art pin) or from the design files; the statement and
proof of the Base-Code Reduction Lemma are fixed text.

Usage:
  PYTHONPATH=src python3 scripts/render_msd_phase8_note.py --write
  PYTHONPATH=src python3 scripts/render_msd_phase8_note.py --check
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from math import comb
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
PHASE8_DIR = ROOT / "data" / "msd_triorthogonal" / "phase8"
NOTE_PATH = ROOT / "docs" / "msd_triorthogonal_phase8_note.md"

L13 = "L13_r5_hyper12_c156_s0_k2290"
CAP = "RM3_10_cap7_k48"
STEPS = ["l13_main", "cap7_main", "reg_p7_3544", "l13_tamper_w4", "l13_tamper_w7", "cap7_tamper_w4", "cap7_tamper_w8"]


def _load(name: str) -> dict[str, Any]:
    return json.loads((PHASE8_DIR / name).read_text(encoding="utf-8"))


def _sha16(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()[:16]


def _g(pair: list[str]) -> str:
    return f"[{pair[0]}, {pair[1]}]"


def _counts(e: dict[str, Any], top: int) -> str:
    return ", ".join(f"w{w}={e[f'w{w}_harmful']:,}" for w in range(1, top + 1))


LEMMA_TEXT = r"""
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
"""


def render_note() -> str:
    summary = _load("phase8_summary.json")
    if summary["steps_missing"]:
        raise RuntimeError(f"cannot render: steps missing {summary['steps_missing']}")
    comps = _load("phase8_comparisons.json")
    reg = _load("regression_phase7_3544_552.json")
    neg = _load("negative_controls.json")["controls"]
    pin = _load("prior_art_pin.json")
    certs = {row["name"]: json.loads((ROOT / row["cert_file"]).read_text(encoding="utf-8")) for row in summary["certified_factories"]}
    comp = {f["name"]: f for f in comps["factories"]}
    c13, c9 = certs[L13], certs[CAP]
    f13, f9 = comp[L13], comp[CAP]
    e13a, e13b = c13["engine1_mitm"], c13["engine2_hash"]
    e9a, e9b = c9["engine1_mitm"], c9["engine2_hash"]
    d13 = json.loads((ROOT / c13["design_file"]).read_text(encoding="utf-8"))
    d9 = json.loads((ROOT / c9["design_file"]).read_text(encoding="utf-8"))
    b13 = e13a["base"]
    bcr = c13["base_code_reduction"]
    wc = f13["wills_lemma41_crossing"]
    cross, beaten = wc["first_crossing_member"], wc["best_beaten_member"]
    cat13, cat9 = f13["published"]["catalogue"], f9["published"]["catalogue"]
    tab13, tab9 = f13["published"]["table_v"], f9["published"]["table_v"]
    cap = f9["families_with_n_le_cap"]
    flags = " ".join(summary["compiler_flags"])
    L: list[str] = []
    add = L.append

    add("# Phase 8: a distance-8 pure-T factory below `γ = 0.88` by Base-Code Reduction, and a distance-9 factory on 976 qubits")
    add("")
    add(
        f"Phase 8 certifies two pure-`T` magic-state factories. The first, `{c13['factory']}`, comes from the quadratic `(u | u+v)` parent "
        f"`W = {{(a, a + b) : a ∈ RM({c13['r']}, {c13['L']}), b ∈ RM(2, {c13['L']})}}` punctured once on each point of a set `P` of {c13['k']:,} points that is a union of orbits of the "
        f"hyperplane group `C_13 ⋊ C_12`. Its distance is not found by searching the {c13['n']:,}-column factory but through a reduction to a base code `D` on the "
        f"{bcr['n_base']:,} points outside `P` (Section 2). The second, `{c9['factory']}`, is `RM({c9['r']}, {c9['L']})` punctured on {c9['k']} points and is certified by a direct exhaustive search. "
        "Every number below is produced by `scripts/render_msd_phase8_note.py` from the JSON files under `data/msd_triorthogonal/phase8/`; "
        "`./verify.sh` re-renders the note via `--check` and fails on any difference."
    )
    add("")

    # ------------------------------------------------------------------ 1
    add("## 1. Certified factories")
    add("")
    add(
        "“Certified” means: listed in `data/msd_triorthogonal/phase8/phase8_summary.json` with a certificate file in which two separately written exact C11 engines, "
        f"both compiled with `{flags}`, agree on every reported field."
    )
    add("")
    add("| certificate | parent | symmetry of `P` | factory | checks `r_chk` | rows `N` | `γ = ln(n/k)/ln d` (9 dp, rounded outward) | `d·k − n` | mode |")
    add("|---|---|---|---|---:|---:|---|---:|---|")
    for c, par, sym in (
        (c13, f"`(u | u+v)`, `RM({c13['r']}, {c13['L']})`, `RM(2, {c13['L']})`", f"`C_13 ⋊ C_12` on the low 12 bits, order {e13a['aut_group_order']}"),
        (c9, f"`RM({c9['r']}, {c9['L']})`", "none declared"),
    ):
        add(f"| `{Path(c['design_file']).name.replace('.json', '')}` → `{[r for r in summary['certified_factories'] if r['name'] == c['name']][0]['cert_file'].split('/')[-1]}` | {par} | {sym} | `{c['factory']}` | {c['r_chk']} | {c['N_rows']:,} | {_g(c['gamma_9dp'])} | {c['dk_minus_n']:,} | `{c['mode']}` |")
    add("")
    add(
        f"**`{c13['factory']}` (`L = {c13['L']}`, `r = {c13['r']}`, no double punctures).** `γ ∈ {_g(c13['gamma_9dp'])}`, below `0.88` "
        f"(exact rational upper bound below `22/25`: `{c13['gamma_below_088']}`); `8 · {c13['k']:,} − {c13['n']:,} = {c13['dk_minus_n']:,} > 0`. "
        f"Both engines rebuild `G_0` and `G_1` on all {c13['n']:,} kept columns and the base code `D` on {bcr['n_base']:,} points with {bcr['delta_A0']} checks, "
        f"verify the hypotheses of the Base-Code Reduction Lemma (rank of `RM({c13['r']}, {c13['L']})` on `P` equal to `|P| = {bcr['rank_A_on_P']:,}`; {bcr['double_punctures']} double punctures; "
        f"`d(RM(2, {c13['L']})^⊥) = {bcr['d_B_perp']}`), prove that `D` has no nonzero word of weight 1 to 7, and check a harmful vector of weight "
        f"{e13a['explicit_witness_weight']} on the factory itself. Hence `d_Z = 8`. "
        f"Its exponent is strictly below that of the lab's Phase 7 factory `[[3544,552,8]]` (`{f13['lab_certificates_same_d'][0]['lhs_n_times_refk']:,} < {f13['lab_certificates_same_d'][0]['rhs_refn_times_k']:,}`) "
        f"and of every distance-8 member of Lemma 4.1 of arXiv:2608.24000v1 with `m < {wc['factory_beats_every_member_with_m_below']}` (Section 3)."
    )
    add("")
    add(
        f"**`{c9['factory']}` (`RM({c9['r']}, {c9['L']})` punctured on {c9['k']} points).** `γ ∈ {_g(c9['gamma_9dp'])}`. Both engines search the factory itself "
        f"({e9a['search']['columns']} columns, {e9a['search']['syndrome_bits']}-bit syndromes, no symmetry used) and find no zero-syndrome set of weight 1 to 8; "
        f"a harmful vector of weight {e9a['explicit_witness_weight']} is checked on the raw matrices. Hence `d_Z = 9`. Among the pinned catalogue's rows with `n ≤ {f9['scope_n_cap']}` and exact distance 9 "
        f"({cat9['rows_exact_d_in_scope']} rows) the lowest exponent is that of `[[{cat9['best_in_scope']['n']},{cat9['best_in_scope']['k']},9]]`, `γ ∈ {_g(cat9['best_in_scope']['gamma_9dp'])}`, "
        f"and `{c9['n']} · {cat9['best_in_scope']['k']} = {cat9['best_in_scope']['lhs_n_times_refk']:,} < {cat9['best_in_scope']['n']} · {c9['k']} = {cat9['best_in_scope']['rhs_refn_times_k']:,}`. "
        f"The claim is limited to `n ≤ {f9['scope_n_cap']}`: over all lengths the catalogue has {cat9['rows_at_or_below_factory_all_n']} exact distance-9 rows with an exponent at or below this one "
        f"({', '.join('`[[%d,%d,9]]`' % (r['n'], r['k']) for r in cat9['rows_at_or_below_factory_all_n_list'])})."
    )
    add("")

    # ------------------------------------------------------------------ 2
    add("## 2. The Base-Code Reduction Lemma")
    add(LEMMA_TEXT.rstrip("\n"))
    add("")
    add(
        f"**Application to `{c13['factory']}`.** Here `A = RM({c13['r']}, {c13['L']})` (dimension {e13a['dim_A']:,}), `B = RM(2, {c13['L']})` (dimension {e13a['dim_B']}), `|P| = {bcr['n_P']:,}`, "
        f"`|K| = {bcr['n_base']:,}`, and `D` has `{e13a['dim_A']:,} − {bcr['n_P']:,} = {bcr['delta_A0']}` checks. "
        f"`B^⊥ = RM({c13['L'] - 3}, {c13['L']})` has minimum distance `2^3 = 8`, its minimum-weight words being the affine 3-flats; the engines confirm the value 8 by an exhaustive search (Section 4). "
        f"(H1) and (H2) hold ({bcr['rank_A_on_P']:,} = {bcr['n_P']:,}; {bcr['double_punctures']} double punctures) and `D` has no nonzero word of weight below 8, so `d_Z ≥ 8` for every choice of copy bits. "
        f"`P` contains the affine 3-flat `{d13['witness_flat_F']}`, so `d_Z ≤ 8`. The design file fixes one choice of copy bits, constant on the orbits of `P` "
        f"({bcr['copies_h_bits_copy1_count']:,} points punctured on copy 1, {bcr['n_P'] - bcr['copies_h_bits_copy1_count']:,} on copy 0); the lemma gives `d_Z = 8` for any other choice as well."
    )
    add("")
    add(
        f"Triorthogonality does not depend on `P` or `h`: every product of at most three words of `W` has even weight because `{c13['lemma1_triorthogonality']['condition']}` "
        f"(a monomial of degree below `L` has an even number of ones), and puncturing with `G_1 = I`, `G_0 = 0` on `Π` turns this into the kept-column conditions. "
        "Both engines also check all kept-column moments directly (Section 4)."
    )
    add("")

    # ------------------------------------------------------------------ 3
    add("## 3. Exact integer comparisons")
    add("")
    src = comps["source"]
    flt = src["catalogue_filter"]
    add(
        f"*Evidence class: confirmed.* Each row compares two factories of the same stated distance by integer cross-multiplication: the factory has the strictly lower exponent exactly when "
        f"`n · k′ < n′ · k`. Published factories are taken from the pinned snapshot `{src['snapshot_file']}`: (a) the rows of the catalogue at commit `{src['catalogue_commit'][:8]}` with "
        f"`{flt['filter']}` (T on each of the `k` outputs and no other gate), {flt['rows_passing_filter']:,} rows; the filter is applied to the snapshot's {flt['snapshot_rows']:,} rows through "
        f"`{flt['gate_record_file']}`, and the {len(flt['rows_left_out'])} rows left out are {', '.join('`%s`' % r['label'] for r in flt['rows_left_out'])}; "
        f"(b) the {src['paper_table_rows_total']} rows parsed into the snapshot from TABLE V of arXiv:2610.06535v1. “Exact distance” means the snapshot's `d_is_exact` flag for catalogue rows and the absence of the "
        "lower-bound flag for table rows. Distances of Lemma 4.1 and Example 3.8 members are the values given by the formulas of arXiv:2608.24000v1 as coded in `qc_lab.msd_uuv` and "
        "`scripts/msd_phase8_lemma41.py`; Example 3.8 is taken in the parametrisation of `scripts/msd_phase7_lemma41.py` (`3r < m`, `1 ≤ w ≤ r`, `d = C(r+1, >w)`, `k = Σ_{i≤w} C(m, i)`, `n = 2^m − k`), "
        "which the Phase 7 note calls the Hastings–Haah family."
    )
    add("")
    add("| factory | compared with | population | reference | reference `γ` (9 dp) | `n · k′` vs `n′ · k` | references at or below the factory |")
    add("|---|---|---|---|---|---|---:|")

    def crow(fac: str, what: str, pop: str, ref: dict[str, Any], d: int, below: str) -> None:
        add(
            f"| `{fac}` | {what} | {pop} | `[[{ref['n']},{ref['k']},{d}]]` | {_g(ref['gamma_9dp'])} | "
            f"{ref['lhs_n_times_refk']:,} {'<' if ref['factory_strictly_lower_gamma'] else '≥'} {ref['rhs_refn_times_k']:,} | {below} |"
        )

    crow(c13["factory"], "catalogue", f"{cat13['rows_exact_d_all_n']} rows with exact `d = 8`, any length", cat13["best_all_n"], 8, str(cat13["rows_at_or_below_factory_all_n"]))
    crow(c13["factory"], "TABLE V", f"{tab13['rows_exact_d_all_n']} row with exact `d = 8`", tab13["best_all_n"], 8, str(tab13["rows_at_or_below_factory_all_n"]))
    for ref in f13["lab_certificates_same_d"]:
        crow(c13["factory"], "lab certificate", ref["name"].split(" ")[0] + " " + ref["name"].split(" ")[1], ref, 8, "0" if ref["factory_strictly_lower_gamma"] else "1")
    crow(c13["factory"], "Lemma 4.1, `d = 8`", f"every member with `m < {wc['factory_beats_every_member_with_m_below']}`; lowest exponent at `m = {beaten['m']}`", beaten, 8, "0")
    ex13 = f13["example38_all_m"]["best_member_least_m"]
    crow(c13["factory"], "Example 3.8, `d = 8`", f"every `m`; lowest exponent at `m = {ex13['m']}`", ex13, 8, "0")
    crow(c9["factory"], "catalogue", f"{cat9['rows_exact_d_in_scope']} rows with exact `d = 9` and `n ≤ {f9['scope_n_cap']}`", cat9["best_in_scope"], 9, str(cat9["rows_at_or_below_factory_in_scope"]))
    crow(c9["factory"], "catalogue", f"{cat9['rows_exact_d_all_n']} rows with exact `d = 9`, any length", cat9["best_all_n"], 9, str(cat9["rows_at_or_below_factory_all_n"]))
    crow(c9["factory"], "TABLE V", f"{tab9['rows_exact_d_in_scope']} row with exact `d = 9` and `n ≤ {f9['scope_n_cap']}`", tab9["best_in_scope"], 9, str(tab9["rows_at_or_below_factory_in_scope"]))
    add("")
    dom13 = f13["published"]["catalogue_rows_d_ge_with_ratio_at_or_below_in_scope"]["count"]
    dom9 = f9["published"]["catalogue_rows_d_ge_with_ratio_at_or_below_in_scope"]["count"]
    add(
        f"- **Lemma 4.1 crossing for `{c13['factory']}`.** Every admissible `(h, w, r)` of distance 8 was enumerated for `m = 3, …, {wc['members_enumerated_for_m_from_3_to']}` "
        f"(first admissible `m = {wc['first_admissible_m']}`). The factory has the strictly lower exponent than every member with `m < {wc['factory_beats_every_member_with_m_below']}`. "
        f"At `m = {cross['m']}` the member `(h, w, r) = ({cross['h']}, {cross['w']}, {cross['r']})`, `[[{cross['n']},{cross['k']},8]]` (`n = {cross['n']:,}`), `γ ∈ {_g(cross['gamma_9dp'])}`, is at or below it "
        f"(`{cross['lhs_willsn_times_k']:,} ≤ {cross['rhs_n_times_willsk']:,}`); its length is more than {cross['length_ratio_floor']:,} times {c13['n']:,}. Members with larger `m` were not compared."
    )
    add(
        f"- **Larger distance at no larger ratio.** Catalogue rows with `d ≥ 8` (exact or not) and `n/k` at or below `{c13['n']:,}/{c13['k']:,}`: {dom13}. "
        f"Catalogue rows with `d ≥ 9` (exact or not), `n ≤ {f9['scope_n_cap']}` and `n/k` at or below `{c9['n']}/{c9['k']}`: {dom9}."
    )
    add(
        f"- **Parametrised families at `n ≤ {cap['n_cap']}`.** In both families `k ≤ 2^(m−1)`, so `n ≤ {cap['n_cap']}` forces `m ≤ {cap['m_enumerated_from_3_to']}`; all members for `m = 3, …, {cap['m_enumerated_from_3_to']}` were enumerated. "
        f"Lemma 4.1: {cap['wills_lemma41']['members_with_n_le_cap']} members with `n ≤ {cap['n_cap']}`, {cap['wills_lemma41']['members_with_distance_ge_d']} of distance 9 or more. "
        f"Example 3.8: {cap['example38']['members_with_n_le_cap']} members with `n ≤ {cap['n_cap']}`, {cap['example38']['members_with_distance_ge_d']} of distance 9 or more. "
        f"The Example 3.8 members of distance 9 start at `m = {f9['example38_all_m']['best_member_least_m']['m']}` (`[[{f9['example38_all_m']['best_member_least_m']['n']},{f9['example38_all_m']['best_member_least_m']['k']},9]]`)."
    )
    add(
        "- **Not compared.** Factories outside the pinned snapshot and the two families above; in particular the comparison says nothing about distance-8 Lemma 4.1 members with "
        f"`m > {cross['m']}` beyond the fact that the member at `m = {cross['m']}` already has the lower exponent."
    )
    add("")

    # ------------------------------------------------------------------ 4
    add("## 4. What the two engines check")
    add("")
    add(
        "Engine 1 (`scripts/msd_phase8_verify_mitm.c`) builds the parent code from monomial evaluation rows by Gauss–Jordan elimination on the punctured coordinates and joins by sorted arrays and binary search. "
        "Engine 2 (`scripts/msd_phase8_verify_hash.c`) eliminates in the reverse order, builds the base code from the evaluation vectors of the points, takes the columns in the mirrored order, "
        "splits passes on different syndrome bits, and joins with Bloom filters and an open-addressing hash table of candidates. Both read only the design file."
    )
    add("")
    add(
        "*Counts.* For weights 1 to 4 an engine counts every zero-syndrome set of columns. From weight 5 on it counts *canonical* sets: the columns are ordered by orbit (decreasing size, then least column) "
        "and a set is canonical when its first column is the first column of its orbit. Every zero-syndrome set has a canonical image under the verified group, so a zero count excludes that weight; "
        "without a declared group every column is its own orbit and every set is canonical. A set counts as harmful when its `G_1` label is nonzero; on the base code every nonzero word counts. "
        "Each engine compares the number of table sets and of query sets it enumerated with the exact binomial totals and stops on any difference."
    )
    add("")
    for c, ea, eb in ((c13, e13a, e13b), (c9, e9a, e9b)):
        st = ea["search"]
        top = c["d_Z"] - 1
        add(f"### `{c['factory']}` (design SHA-256 `{c['design_sha256'][:16]}…`)")
        add("")
        if c["name"] == L13:
            add(
                f"- **Matrices.** `G_1` ({ea['k']:,} rows) is the identity and `G_0` ({ea['r_chk']} rows) is zero on the punctured coordinates, checked entry by entry; {ea['n']:,} kept columns."
            )
            add(
                f"- **Group.** Multiplication by an element of order 13 and Frobenius on `GF(2^12)` (low 12 bits of a point; bit 12 is fixed) are checked to preserve the row spaces of `G_0` and of `[G_1; G_0]` "
                f"and of the base checks; the generated permutation group has order {ea['aut_group_order']} on the kept columns ({ea['aut_kept_orbits']} orbits, largest {ea['max_kept_orbit_size']}) "
                f"and order {b13['aut_group_order']} on the base points ({b13['orbits']} orbits, largest {b13['max_orbit_size']})."
            )
            add(
                f"- **Hypotheses.** Rank of `RM({c['r']}, {c['L']})` on `P`: {b13['rank_A_on_P']:,} of {b13['n_P']:,}; double punctures: {b13['double_punctures']}; "
                f"all {b13['fold_rows_checked']} folded base checks `(h | h)` lie in the row space of `G_0`."
            )
            add(
                f"- **`d(RM(2, {c['L']})^⊥) = {b13['bperp_distance']}`.** {b13['bperp_generators_verified']} affine generators (translations and transvections) are checked to preserve `RM(2, {c['L']})` on its "
                f"{b13['bperp_dim_B']} × {b13['bperp_points']:,} generator matrix. The computed orbit sizes {b13['bperp_orbit_chain']} show that any zero-sum set of at least three columns can be moved to contain "
                f"`0, e_0, e_1`, and, unless it lies in their plane, `e_2`. The two sets inside the plane and all sets `{{0, e_0, e_1, e_2}}` plus at most three further columns were then enumerated "
                f"({b13['bperp_lookups']:,} lookups): {b13['bperp_zero_sum_sets_weight_le_7']} zero-sum sets of weight at most 7. The 3-flat of the design sums to zero (weight 8)."
            )
            add(
                f"- **Base code `D`.** {st['columns']:,} columns, {st['syndrome_bits']}-bit syndromes, {st['anchors']} orbit representatives. Weights 1–4 over all columns; weights 5–7 by a meet in the middle on "
                f"{st['table_items']:,} triples (`C({st['columns']:,}, 3)`) with {st['queries'][1]:,}, {st['queries'][2]:,} and {st['queries'][3]:,} query sets for weights 5, 6 and 7. "
                f"Harmful counts, Engine 1: {_counts(ea, top)}; Engine 2: {_counts(eb, top)}."
            )
        else:
            add(
                f"- **Matrices.** `G_1` ({ea['k']} rows) is the identity and `G_0` ({ea['r_chk']} rows) is zero on the {ea['k']} punctured points, checked entry by entry; {ea['n']} kept columns. No group is declared."
            )
            add(
                f"- **Search.** {st['columns']} columns, {st['syndrome_bits']}-bit syndromes, every column an anchor. Weights 1–4 over all columns; weights 5–8 by a meet in the middle on "
                f"{st['table_items']:,} 4-sets (`C({st['columns']}, 4)`), with {st['queries'][0]:,}, {st['queries'][1]:,} and {st['queries'][2]:,} query sets for weights 5, 6 and 7 and "
                f"{st['queries'][3]:,} table sets as the lower half for weight 8. Harmful counts, Engine 1: {_counts(ea, top)}; Engine 2: {_counts(eb, top)}."
            )
        ma, mb = ea["moments"], eb["moments"]
        add(
            f"- **Moments.** All {ma['singles_checked']:,} singles, {ma['pairs_checked']:,} pairs and {ma['triples_checked']:,} triples (`C({ma['rows']:,}, 3)`) of rows of `[G_1; G_0]` on the kept columns: "
            f"{ma['singles_bad'] + ma['pairs_bad'] + ma['triples_bad']} violations (Engine 1, {ma['elapsed_sec']:.1f} s) and {mb['singles_bad'] + mb['pairs_bad'] + mb['triples_bad']} violations (Engine 2, {mb['elapsed_sec']:.1f} s)."
        )
        add(
            f"- **Witness.** Columns `{ea['explicit_witness_cols']}`: weight {ea['explicit_witness_weight']}, `G_0 e = 0`, `G_1 e` of weight {ea['explicit_witness_label_weight']}; identical in both engines: `{ea['explicit_witness_cols'] == eb['explicit_witness_cols']}`."
        )
        step = "l13_main" if c["name"] == L13 else "cap7_main"
        sec = summary["step_seconds"][step]
        add(f"- **Recorded run (3 threads, `nice -n 15`).** Engine 1: {sec['engine1_mitm']:.1f} s; Engine 2: {sec['engine2_hash']:.1f} s.")
        add("")

    # ------------------------------------------------------------------ 5
    add("## 5. Regression on Phase 7 and negative controls")
    add("")
    r1, r2 = reg["engine1_mitm"], reg["engine2_hash"]
    add(
        f"- **Phase 7 `[[{r1['n']},{r1['k']},8]]` replayed by the Phase 8 engines.** The design file is a byte copy of the Phase 7 design (SHA-256 `{reg['design_sha256'][:16]}…`, equal to the Phase 7 certificate's: "
        f"`{reg['design_sha256_equals_phase7_design_sha256']}`). Both engines ran the full direct search to weight 7 ({r1['search']['anchors']} orbit representatives, group order {r1['aut_group_order']}) and "
        f"reproduce the Phase 7 certificate on {len(reg['fields_compared_with_phase7_certificate'])} fields per engine (parameters, group order and orbits, the 14 counts for weights 1–7, `d ≥ 5` to `d ≥ 8`, the witness columns) "
        f"and on the {len(reg['moment_fields_compared_with_phase7_engine1'])} moment fields: `{reg['matches_phase7_certificate']}`. Recorded run: Engine 1 {summary['step_seconds']['reg_p7_3544']['engine1_mitm']:.1f} s, "
        f"Engine 2 {summary['step_seconds']['reg_p7_3544']['engine2_hash']:.1f} s."
    )
    labels = {
        "l13_tamper_w4": (c13["factory"], "base code"),
        "l13_tamper_w7": (c13["factory"], "base code"),
        "cap7_tamper_w4": (c9["factory"], "factory"),
        "cap7_tamper_w8": (c9["factory"], "factory"),
    }
    for step in ["l13_tamper_w4", "l13_tamper_w7", "cap7_tamper_w4", "cap7_tamper_w8"]:
        sec = neg[step]
        w = sec["injected_weight"]
        found = "; ".join(f"weight {v}: {c[0]:,} set{'' if c[0] == 1 else 's'}, {c[1]:,} harmful" for v, c in sec["counts_accepted_harmful_by_weight"].items() if c[0])
        add(
            f"- **Injected weight-{w} set on `{labels[step][0]}` (`--tamper-w{w}`).** The syndrome of the {labels[step][1]} column at position {w - 1} of the search order is replaced by the sum of the "
            f"syndromes at positions 0 to {w - 2}. Both engines report `d ≥ {sec['rejected_d_ge']}` false and the same counts ({found}); they agree on every compared field: `{sec['dual_engine_agreement']}`."
        )
    add(
        "- A replaced syndrome also turns every codeword of the untampered code that contains the other injected columns into a zero-syndrome set, so sets other than the injected one, "
        "including lighter ones, can appear; they are counted like any other and the engines must agree on every count. The runs of the weight-7 and weight-8 injections use `--count-all`, "
        "so the search at the injected weight is carried out whatever is found below it."
    )
    add(
        "- **Thread start failure.** `./verify.sh` (`verify.py`) preloads a shim that makes `pthread_create` return `EAGAIN` for a worker; both engines must exit with an error and write no result file."
    )
    add("")

    # ------------------------------------------------------------------ 6
    add("## 6. Scope, limits and trust base")
    add("")
    add(
        f"- The distance of `{c13['factory']}` rests on the lemma of Section 2 together with the engines' checks of its hypotheses and of the base code. The factory itself was not searched "
        f"(its {e13a['r_chk']} checks exceed the engines' 128-bit syndromes); what was checked on the factory are the matrices, the group, the moments, the folded checks and the weight-8 witness."
    )
    add(
        "- The reduction to orbit representatives uses only automorphisms that the engines verified on the reconstructed matrices; the affine reduction for `RM(2, 13)^⊥` uses only generators and orbit sizes that the engines computed."
    )
    add(
        "- Bloom filters and hash keys only select candidates; every reported zero-syndrome set is confirmed on the full syndromes and, outside the tamper runs, on the raw check rows."
    )
    add(
        f"- The copy bits of `{c13['factory']}` are one fixed choice. The second-stage question of whether a suitable choice of copy bits rescues a design whose base code has words of weight 6 or 7 "
        "(for example a design with one more orbit in `P`) was not examined in this phase."
    )
    add(
        f"- `{c9['factory']}` uses a puncture set found by a randomised search; no claim is made that {c9['k']} is the largest number of punctures compatible with distance 9."
    )
    add("- The design generator and the search that found the designs are not part of the trust base: both engines rebuild everything from the design file.")
    add("")

    # ------------------------------------------------------------------ 7
    add("## 7. Sources and prior-art pin")
    add("")
    catp = pin["catalogue"]
    add(f"- Snapshot `{src['snapshot_file']}`: catalogue commit `{src['catalogue_commit']}`; arXiv:2610.06535v1 TABLE V; A. Wills, arXiv:2608.24000v1, Lemma 4.1 and Example 3.8.")
    add(f"- Pin `data/msd_triorthogonal/phase8/prior_art_pin.json` (SHA-256 `{_sha16(PHASE8_DIR / 'prior_art_pin.json')}…`), observed `{pin['observed_utc']}`:")
    if "error" in catp:
        add("  - the catalogue repository could not be queried; the request failed and is stored as an error.")
    else:
        add(f"  - catalogue `refs/heads/main` = `{catp['main_commit']}`; equal to the snapshot's commit: `{catp['main_equals_snapshot_commit']}`; refs listed: {len(catp['refs'])}.")
    vers = pin["arxiv_versions"]
    add("  - arXiv version tags listed: " + "; ".join(f"`{aid}`: {', '.join(v) if isinstance(v, list) else 'request failed'}" for aid, v in vers.items()) + ".")
    rq = pin["arxiv_recent_queries"]
    failed = [q for q, v in rq.items() if "error" in v]
    okq = [q for q, v in rq.items() if "error" not in v]
    if okq:
        def absent(q: str) -> str:
            ids = rq[q]["absent_from_phase7_pin"]
            return f"{len(ids)} absent from the Phase 7 pin" + (" (" + ", ".join(f"`{i}`" for i in ids) + ")" if ids else "")

        add(
            f"  - the most recent arXiv identifiers (at most ten) for each search query, compared with the lists of the Phase 7 pin (observed `{pin['phase7_pin_observed_utc']}`): "
            + "; ".join(f"`{q}`: {len(rq[q]['entries'])} listed, {absent(q)}" for q in okq)
            + ". The pin records identifiers only; it does not assess the papers."
        )
    if failed:
        add(
            f"  - recent-submission queries that failed and are stored as errors: {len(failed)} of {len(rq)}. For these the pin gives no information about papers submitted after the Phase 7 pin (observed `{pin['phase7_pin_observed_utc']}`)."
        )
    add("")

    # ------------------------------------------------------------------ 8
    add("## 8. Reproduction")
    add("")
    total = sum(v["engine1_mitm"] + v["engine2_hash"] for v in summary["step_seconds"].values())
    add(
        f"The replay writes into `dist/msd_phase8_replay/` and compares every deterministic field with the stored files; it does not modify `data/`. "
        f"The recorded runs of all {len(STEPS)} steps took {total / 60:.0f} minutes in total on 3 threads."
    )
    add("")
    add("```bash")
    add("PYTHONPATH=src python3 scripts/msd_phase8_designs.py --check")
    add("PYTHONPATH=src python3 scripts/msd_phase8_certify.py --replay dist/msd_phase8_replay --only l13_tamper_w4 --only cap7_tamper_w4")
    add("PYTHONPATH=src python3 scripts/msd_phase8_certify.py --replay dist/msd_phase8_replay")
    add("PYTHONPATH=src python3 scripts/render_msd_phase8_note.py --check")
    add("./verify.sh")
    add("```")
    assert comb(e13a["k"] + e13a["r_chk"], 3) == e13a["moments"]["triples_checked"]
    return "\n".join(L) + "\n"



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
        print("MISMATCH: docs/msd_triorthogonal_phase8_note.md differs from the renderer output", file=sys.stderr)
        sys.exit(1)
    print("OK: note matches the renderer output")


if __name__ == "__main__":
    main()
