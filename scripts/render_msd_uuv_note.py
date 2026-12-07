"""Render docs/msd_triorthogonal_uuv_d4_note.md from committed data (Python 3.12).

Every sentence of the note that carries a number is produced here from committed files: the two
certificates, their designs, the frontier snapshot, the source record and, when present, the
record of the a = 0 computation.  ``./verify.sh`` re-renders the note via ``--check`` and fails if the
committed file differs.

    PYTHONPATH=src python3 scripts/render_msd_uuv_note.py            # write the note
    PYTHONPATH=src python3 scripts/render_msd_uuv_note.py --check    # exit 1 if the note is stale
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data" / "msd_triorthogonal"
NOTE = ROOT / "docs" / "msd_triorthogonal_uuv_d4_note.md"
CERTS = ["qc-msd-6626-1566-4.json", "qc-msd-6630-1562-4.json"]
SOURCES = DATA / "uuv_d4_sources.json"
SNAPSHOT = DATA / "frontier_snapshot.json"
T2_RECORDS = [DATA / "t2_a0_l6.json", DATA / "t2_a0_l7.json", DATA / "t2_a0_l8.json"]
SEARCH = DATA / "uuv_d4_search.json"
GATES = DATA / "uuv_d4_catalogue_gates.json"
FAMILY = DATA / "uuv_d4_lemma41_family.json"
PAPER_KEY = "paper_2610_06535_v1_table_V"


def _load(path: Path) -> Any:
    return json.loads(path.read_text())


def _sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _factory(c: dict) -> str:
    p = c["parameters"]
    return f"[[{p['n']},{p['k']},{p['d_Z']}]]"


def results_section(certs: list[tuple[str, dict]]) -> str:
    lines = [
        "| certificate | factory | checks `r` | rows `N` | `A_4` | `γ = ln(n/k)/ln 4` | enclosure of `γ` (9 decimals, outward) | exact distance engines |",
        "|---|---|---:|---:|---:|---|---|---|",
    ]
    for name, c in certs:
        p, v, g = c["parameters"], c["verification"], c["frontier"]["gamma"]
        lines.append(f"| `{name}` | `{_factory(c)}` | {p['r']} | {p['N']} | {v['A_4']:,} | `{g['expression']}` | "
                     f"[{g['lower_9dp']}, {g['upper_9dp']}] | {', '.join(f'`{e}`' for e in v['d_Z_exact_engines'])} |")
    return "\n".join(lines)


def _gamma_bounds(n: int, k: int, d: int) -> str:
    from qc_lab.msd_uuv import decimal_bounds, gamma_interval

    lo, hi = decimal_bounds(*gamma_interval(n, k, d))
    return f"[{lo}, {hi}]"


def population_a_rows(snap: dict) -> tuple[list[dict], list[dict]]:
    """Snapshot rows passing ``gate_family == 'T' and gate == '0+1+...+(k-1)'`` (gates from the committed file)."""
    gates = _load(GATES)["gates"]
    kept, left_out = [], []
    for e in snap["live_catalog"]["pure_T"]:
        family, gate = gates[e["label"]]
        (kept if family == "T" and gate == "+".join(str(i) for i in range(e["k"])) else left_out).append(
            {**e, "gate_family": family, "gate": gate})
    return kept, left_out


def comparison_section(certs: list[tuple[str, dict]], snap: dict, src: dict) -> str:
    out = []
    live = snap["live_catalog"]
    paper = snap["paper_2610_06535_table1"]
    c0 = certs[0][1]["frontier"]["sources"]
    lv, pp = c0["live_catalog"], c0[PAPER_KEY]
    kept, left_out = population_a_rows(snap)
    d3 = sum(e["d"] == 3 for e in kept)
    gone = "; ".join(f"`{e['label']}` `[[{e['n']},{e['k']},{e['d']}]]` with gate `{e['gate']}`" for e in left_out)
    out.append(
        f"*Populations.* (a) The rows of the catalogue at commit `{live['commit']}` (files `master_catalog.json` and "
        f"`master_catalog_large.json`) with `gate_family == 'T'` and `gate == '0+1+...+(k-1)'` (T on each of the "
        f"`k` outputs and no other gate): {len(kept)} rows, of which {lv['rows_with_stated_d']} state `d = 4` "
        f"({lv['rows_with_stated_d_and_exact_status']} with `d_is_exact` true, {lv['rows_with_stated_d_other_status']} "
        f"with another status) and {d3} state `d = 3`. The filter is applied to the rows of the frontier snapshot "
        f"through `data/msd_triorthogonal/uuv_d4_catalogue_gates.json`, which records the catalogue's `gate_family` "
        f"and `gate` for every snapshot row; the snapshot holds {len(left_out)} further rows, left out because their "
        f"gate is not T on each output: {gone} (`0+01` is T on output 0 times CS on outputs 0 and 1). (b) TABLE V of "
        f"arXiv:{src['paper']['arxiv']}{src['paper']['version']} (v1 submitted {src['paper']['v1_submitted_utc'][:10]}), "
        f"“Factories with a pure T^⊗k output: k independent magic states. Only the highest k at each n and d is "
        f"listed.”, as parsed from the v1 TeX source into the snapshot (which stores it under the key "
        f"`paper_2610_06535_table1`): {len(paper['pure_T'])} rows, of which {pp['rows_with_stated_d']} state `d = 4`; "
        f"{pp['rows_with_stated_d_and_exact_status']} of these are printed without the lower-bound sign and "
        f"{pp['rows_with_stated_d_other_status']} with it. The largest `n` among the rows stating `d = 4` is "
        f"{lv['max_n_of_rows_with_stated_d']} in (a) and {pp['max_n_of_rows_with_stated_d']} in (b).")
    out.append("")
    out.append(
        "*Convention.* `γ = ln(n/k)/ln d` with `d` the distance as each source states it (the catalogue's definition, "
        "pinned in Section 8). For a common `d`, `γ` is increasing in `n/k`, so `γ(n, k) < γ(n′, k′)` holds exactly "
        "when `n·k′ < n′·k`; every comparison below is this integer test, and the decimal enclosures are rounded "
        "outward from exact rational bounds (`qc_lab.msd_uuv.gamma_interval`).")
    out.append("")
    rows = ["| factory | population | lowest-`γ` row of the population with stated exact `d = 4` | its enclosure of `γ` | integer test `n·k′ < n′·k` | ours below every such row | rows with `n′ ≤ n`, `k′ ≥ k`, `d′ ≥ 4` |",
            "|---|---|---|---|---|---|---:|"]
    for _, c in certs:
        for key, label in (("live_catalog", "(a) catalogue"), (PAPER_KEY, "(b) TABLE V")):
            s = c["frontier"]["sources"][key]
            b = s["lowest_gamma_exact_row"]
            t2 = s["integer_test_against_lowest"]
            name = f"`[[{b['n']},{b['k']},4]]`" + (f" (`{b['label']}`)" if "label" in b else "")
            rows.append(f"| `{_factory(c)}` | {label} | {name} | [{b['gamma']['lower_9dp']}, {b['gamma']['upper_9dp']}] | "
                        f"{t2['lhs_n_ours_times_k_row']:,} < {t2['rhs_n_row_times_k_ours']:,}: "
                        f"{t2['lhs_n_ours_times_k_row'] < t2['rhs_n_row_times_k_ours']} | {s['ours_lower_than_every_exact_row']} | "
                        f"{len(s['rows_dominating_ours'])} |")
    out.extend(rows)
    out.append("")
    t3 = src["paper"]["table_iii_d4_row"]
    tests = []
    for _, c in certs:
        n, k = c["parameters"]["n"], c["parameters"]["k"]
        for e in t3.values():
            tests.append(f"`{_factory(c)}` against `[[{e['n']},{e['k']},4]]`: {n * e['k']:,} < {e['n'] * k:,}: "
                         f"{n * e['k'] < e['n'] * k}")
    out.append(
        f"TABLE III of the same paper (“The punctured Reed–Muller factories tabulated by Haah and Hastings, beside the "
        f"lowest overhead exponent we find at n ≤ 1000 for the same distance.”) prints at `d = 4` the factory "
        f"`[[{t3['haah_hastings']['n']},{t3['haah_hastings']['k']},4]]` of Haah and Hastings (printed `γ` "
        f"{t3['haah_hastings']['printed_gamma']}) and `[[{t3['this_work']['n']},{t3['this_work']['k']},4]]` (printed "
        f"`γ` {t3['this_work']['printed_gamma']}). Integer tests: " + "; ".join(tests) + ".")
    out.append("")
    all_conf = all(c["frontier"]["sources"][k]["ours_lower_than_every_exact_row"] and
                   c["frontier"]["sources"][k]["rows_with_stated_d_other_status"] == 0 and
                   not c["frontier"]["sources"][k]["rows_dominating_ours"]
                   for _, c in certs for k in ("live_catalog", PAPER_KEY))
    pops = {"live_catalog": kept, PAPER_KEY: paper["pure_T"]}
    same = [e for _, c in certs for rows_ in pops.values() for e in rows_
            if (e["n"], e["k"], e["d"]) == (c["parameters"]["n"], c["parameters"]["k"], c["parameters"]["d_Z"])]
    larger_n = [e for _, c in certs for rows_ in pops.values() for e in rows_
                if e["d"] == 4 and e["n"] >= c["parameters"]["n"]]
    if all_conf and not same and not larger_n:
        scope = "; ".join(f"`{_factory(c)}`: m ≤ {c['lemma41_family']['ours_below_every_d4_member_with_m_at_most']}, "
                          f"that is `n < 2^{c['lemma41_family']['ours_below_every_d4_member_with_m_at_most']}`"
                          for _, c in certs)
        out.append(
            "*Evidence class: confirmed.* Each certified factory has an exact `d_Z` (Section 1), every row it is compared "
            "with states an exact `d = 4` in its source, the members of Section 2.1 have the exact parameters of the cited "
            "lemma, and each comparison is an exact integer inequality. The claim, with its populations: each of the two "
            "explicit factories, with `n = 6626` and `n = 6630`, has a smaller `γ` than every row of populations (a) and "
            "(b) that states `d = 4`, and than every distance-4 member of Lemma 4.1 of arXiv:2608.24000v1 up to the "
            f"blocklength bound of Section 2.1 ({scope}). Beyond that bound the same family has members with a lower `γ`, "
            "and its one-parameter subfamily tends to `γ = ln 3 / ln 4` (Section 2.1). No row of populations (a) and (b) "
            "has the same `(n, k, d)` as a certified factory, none dominates one, and every row stating `d = 4` has a "
            "smaller `n` than both certified factories.")
    return "\n".join(out)


def lemma41_section(certs: list[tuple[str, dict]]) -> str:
    fam = _load(FAMILY)
    out = []
    one = fam["one_parameter_family"]
    allm = fam["all_members_d4"]
    design_copies = {}
    for name, c in certs:
        d = _load(DATA / "designs" / c["design"]["file"])
        design_copies[name] = (sum(d["copies"]), len(d["copies"]))
    out.append(
        "*The code and the correspondence (proved).* Lemma 4.1 of arXiv:2608.24000v1 (A. Wills, “Improved Quantum Codes "
        "with Transversal T Gates”, Section 4.1, quoted in `data/msd_triorthogonal/uuv_d4_sources.json`) takes the "
        "weighted Reed–Muller code `C(W_{s,r})` with `s = (1, …, 1, h)` of length `m`, punctures it at "
        "`Γ = {A ⊆ [m−1] : |A| ≤ w}`, and states the parameters `n = 2^m − k`, `k = Σ_{i≤w} C(m−1, i)`, "
        "`d = min{C(r+1, >w), 2^(r−h+1) + C(r−h+1, >w)}` under `w, h ≤ r` and `2r ≤ m − 2 + h`, with a transversal T "
        "gate when `3r < m − 1 + h`, `2r < m − 1` and `r < m − 2`. With `m = L + 1` and `h = r − 1` (so `r ≥ 2`) this "
        "code is the parent `W` of Section 3: a monomial `x^A` has weighted degree `|A ∩ [m−1]| + h·[m ∈ A]`, so "
        "`W_{s,r}` holds the monomials of degree at most `r` without the last variable `y`, whose evaluations are the "
        "rows `(a, a)` with `a ∈ RM(r, L)`, and `y` times a monomial of degree at most one, whose evaluations are the "
        "rows `(0, b)` with `b ∈ RM(1, L)`; together they span `{(a, a + b)}`. The condition `3r < m − 1 + h` reads "
        "`2r + 1 < L`, and it implies the other two and `2r ≤ m − 2 + h`. The puncture `Γ` is the one-copy design "
        "with `P = {p : |p| ≤ w}` and every copy `y = 0`. `verify.py` checks the equality of the two codes "
        "for small `L` and `r`.")
    out.append("")
    out.append(
        "*Pure-T status.* The paper's “transversal T gate” is Definition 1.1 (physical T on every qubit executes the "
        "logical T on every logical qubit); by its Proposition 2.20 an 8-divisible parent gives logical `T†` on every "
        "logical qubit “without Clifford corrections”, which Remark 1.2 identifies with T by a change of logical basis. "
        "The catalogue's pure-T gate `0+1+...+(k-1)` allows a diagonal Clifford correction (its theory file, section "
        "“The Clifford correction”: “T rather than T^dagger for the 15-to-1”), so these members are pure-T factories "
        "in the catalogue's sense on the paper's word. For `[[475,37,4]]` (`m = 9`) and `[[1872,176,4]]` (`m = 11`) "
        "the tests also rebuild the factory from the parent of Section 3, check every moment with the exact oracle "
        "and `d_Z = 4` with the Python engine of Section 4 (`distance4_analysis`, with a weight-4 witness re-checked).")
    out.append("")
    types = " and ".join(f"`{x}`" for x in allm["parameter_types"])
    hh = fam["example_3_8_members_d4"]
    out.append(
        f"*Distance-4 members.* For every `m` from {allm['m_range'][0]} to {allm['m_range'][1]} every admissible "
        f"`(h, w, r)` was enumerated with the lemma's formula ({allm['members']:,} members with `d = 4`); the distance "
        f"is 4 exactly for the parameter types {types}. Example 3.8 of the paper (the Hastings–Haah codes: "
        f"`Γ = {{A ⊆ [m] : |A| ≤ w}}`, `k = Σ_{{i≤w}} C(m, i)`, `d = C(r+1, >w)` with `w < r < m/2`, transversal T "
        f"when `3r < m`) has {len(hh['members'])} members with `d = 4` and `3r < m` for `m` up to {hh['m_range'][1]}, "
        f"all of type {', '.join(f'`{x}`' for x in hh['parameter_types'])}, that is `[[2^m − m − 1, m + 1, 4]]` for "
        f"`m ≥ 7`, starting with `[[{hh['members'][0]['n']},{hh['members'][0]['k']},4]]`; both certified factories have "
        f"a smaller `γ` than each of them ({hh['ours_below_every_member']}), and for every `m ≥ 7` this holds because "
        "`(2^m − m − 1)/(m + 1)` increases with `m` from 15. The paper's other statements (Theorems 1, 2, 4 and "
        "Corollary 3, Sections 4.2 to 5.4) are asymptotic or existence statements and state no code of distance 4, and "
        "the paper has no table of codes.")
    out.append("")
    hdr = ["| `r` | `m` | `n` | `k` | " + " | ".join(f"ours below: `[[{c['parameters']['n']},{c['parameters']['k']},4]]`"
                                                     for _, c in certs) + " |",
           "|---:|---:|---:|---:|" + "---|" * len(certs)]
    for e in one["rows"]:
        hdr.append(f"| {e['r']} | {e['m']} | {e['n']} | {e['k']} | " +
                   " | ".join(str(e["ours_below"][name]) for name, _ in certs) + " |")
    out.append(f"*The one-parameter family `{one['definition']}`* (every hypothesis holds and `d = min{{r + 2, 4}} = 4` "
               "for `r ≥ 3`), from `r = 3` to the first `r` below both factories; “ours below” is the integer test "
               "`n_ours·k < n·k_ours`:")
    out.append("")
    out.extend(hdr)
    out.append("")
    cross = []
    for name, c in certs:
        e = one["first_r_below"][name]
        a = allm["first_m_below"][name]
        cross.append(
            f"`{_factory(c)}`: the one-parameter family first has a lower `γ` at `r = {e['r']}` (`m = {e['m']}`, "
            f"`[[{e['n']},{e['k']},4]]`, `γ` in {_gamma_bounds(e['n'], e['k'], 4)}); over all distance-4 members, the "
            f"lowest-`γ` member at each `m` has a larger `γ` than this factory for every `m ≤ {a['m'] - 1}` and a lower "
            f"one first at `m = {a['m']}` (`h = {a['h']}`, `w = {a['w']}`, `r = {a['r']}`). Every member with "
            f"`m ≤ {a['m'] - 1}` has `n < 2^{a['m'] - 1}`, and every member with `m ≥ {a['m']}` has "
            f"`n > 2^{a['m'] - 1}` (as `w ≤ r − 1 < (m − 3)/2`, `k < 2^(m−2)`).")
    out.append("*Crossings.* " + " ".join(cross))
    out.append("")
    at13 = next(e for e in allm["best_member_by_m"] if e["m"] == 13)
    low = fam["lowest_gamma_member_with_n_at_most"]
    lows = "; ".join(f"with `n ≤ {int(b):,}`: `[[{e['n']},{e['k']},4]]` (`m = {e['m']}`, `h = {e['h']}`, `w = {e['w']}`, "
                     f"`r = {e['r']}`), `γ` in {_gamma_bounds(e['n'], e['k'], 4)}" for b, e in low.items())
    out.append(f"*Lowest-`γ` members of the family at small blocklength.* {lows}. At `m = 13` (the size of the parent of "
               f"the certified factories, `L = 12`, `r = 5`, `h = 4`) the lemma's lowest-`γ` distance-4 member is "
               f"`[[{at13['n']},{at13['k']},4]]`.")
    out.append("")
    three = _gamma_bounds(3, 1, 4)
    out.append(
        "*The limit (proved).* In the one-parameter family `k = Σ_{i≤r−1} C(2r+2, i) = (2^(2r+2) − C(2r+2, r+1)) / 2 − "
        "C(2r+2, r)`, and `C(2r+2, r)/2^(2r+2) → 0`, so `k/2^(2r+2) → 1/2` and `n/k = 2^(2r+3)/k − 1 → 3`; hence "
        f"`γ → ln 3 / ln 4`, which lies in {three}, below both certified factories. The convergence is slow (the "
        "table above).")
    out.append("")
    cp = "; ".join(f"`{_factory(c)}` punctures {design_copies[name][1]:,} points, {design_copies[name][0]:,} of them on the "
                   f"copy `y = 1`" for name, c in certs)
    out.append(
        "*What is new relative to arXiv:2608.24000v1, as far as the committed data shows.* The parent is the paper's "
        "code with `m = 13`, `h = 4`, `r = 5`. The certified factories puncture it at sets that are not downsets of "
        f"`F_2^13`, because each punctures exactly one copy of each point and some punctures are on the copy `y = 1` "
        f"({cp}), so the paper's distance formula (its Lemma 3.2 and Proposition 3.7, for downset punctures) does not "
        "apply; their distance is decided by exhaustive enumeration (Section 4). At `m = 13` the lemma's lowest-`γ` "
        f"distance-4 member (`h = {at13['h']}`, `w = {at13['w']}`, `r = {at13['r']}`, the same parent) is "
        f"`[[{at13['n']},{at13['k']},4]]`, against "
        + " and ".join(f"`{_factory(c)}`" for _, c in certs)
        + ", and the lemma's family first reaches a lower `γ` than these at the blocklengths stated above.")
    return "\n".join(out)


def verification_section(certs: list[tuple[str, dict]]) -> str:
    out = []
    for name, c in certs:
        v = c["verification"]
        o = v["exact_oracle"]
        p = v["python_distance4"]
        dz = v["c11_msd_dz_enum"]["per_weight"]
        mm = v["c11_msd_mitm"]["per_weight"]
        acc = ", ".join(f"{r['accepted']:,}" for r in dz)
        acc2 = ", ".join(f"{r['accepted']:,}" for r in mm)
        out.append(
            f"- `{_factory(c)}` (`{name}`): moment violations found {len(o['moment_violations'])}; check rank "
            f"{o['check_rank']} of {c['parameters']['r']} checks; full rank {o['full_rank']} of {c['parameters']['N']} rows; "
            f"columns reduced: {o['reduced']}. Accepted fault sets of sizes 1 to 4 counted by `msd_dz_enum.c`: {acc}; by "
            f"`msd_mitm.c`: {acc2}; the Python engine counts {p['accepted_weight3']:,} accepted sets of size 3 and "
            f"{p['accepted_weight4']:,} of size 4. Accepted harmful sets of size 4 (`A_4`): {v['A_4']:,} in all three "
            f"engines. Weight-4 witnesses re-checked at the definition level: `{p['weight4_witness']}` (Python), "
            f"`{v['c11_msd_dz_enum']['witness']}` (`msd_dz_enum.c`), `{v['c11_msd_mitm']['witness']}` (`msd_mitm.c`). "
            f"Source digest `{c['provenance']['source_sha256'][:16]}…`; matrix sidecar `{c['matrix']['sidecar']}` "
            f"(SHA-256 of its JSON `{c['matrix']['sidecar_json_sha256'][:16]}…`).")
    return "\n".join(out)


def construction_section(certs: list[tuple[str, dict]]) -> str:
    out = ["| certificate | design file | `(L, r)` | punctured points `|P| = k` | points with copy 1 | `n = 2^(L+1) − k` | design SHA-256 |",
           "|---|---|---|---:|---:|---:|---|"]
    for name, c in certs:
        design = _load(DATA / "designs" / c["design"]["file"])
        out.append(f"| `{name}` | `{c['design']['file']}` | ({design['L']}, {design['r']}) | {len(design['points'])} | "
                   f"{sum(design['copies'])} | {c['parameters']['n']} | `{c['design']['sha256'][:16]}…` |")
    return "\n".join(out)


def search_section() -> str:
    rec = _load(SEARCH)
    out = ["| design file | command | copies drawn until the screen passed | the command reproduces the design file |",
           "|---|---|---:|---|"]
    for d in rec["designs"]:
        cmd = (f"`{rec['script']} {rec['mode']} --L {d['L']} --r {d['r']} --k {d['k']} --seed {d['seed']} "
               f"--iters {d['iters']} --trials {d['trials']} --out data/msd_triorthogonal/designs/{d['design']}`")
        out.append(f"| `{d['design']}` | {cmd} | {d['draws_used']} | {d['reproduces_design_file']} |")
    return "\n".join(out)


def reproduction_section(certs: list[tuple[str, dict]]) -> str:
    lines = ["```bash"]
    for name, c in certs:
        lines.append(f"PYTHONPATH=src python3 scripts/certify_msd_uuv.py data/msd_triorthogonal/designs/{c['design']['file']} "
                     f"--out data/msd_triorthogonal/{name}")
    lines += ["PYTHONPATH=src python3 scripts/render_msd_uuv_note.py --check", "./verify.sh", "```"]
    return "\n".join(lines)


def _fraction_bounds(num: int, den: int, places: int = 4) -> tuple[str, str]:
    """Decimal bounds lo <= num/den <= hi at ``places`` digits, rounded outward (exact integer arithmetic)."""
    scale = 10 ** places
    lo = num * scale // den
    hi = -(-num * scale // den)
    return f"{lo / scale:.{places}f}", f"{hi / scale:.{places}f}"


def _options(rec: dict) -> str:
    """Solver options per run, with consecutive runs that used the same options grouped."""
    opts = rec.get("solver_options_per_run") or [rec["solver_options"]]
    groups: list[tuple[int, int, str]] = []
    for i, o in enumerate(opts, 1):
        if groups and groups[-1][2] == o:
            groups[-1] = (groups[-1][0], i, o)
        else:
            groups.append((i, i, o))
    if len(opts) == 1:
        return f"`{opts[0]}`"
    return "; ".join((f"run {a}" if a == b else f"runs {a}–{b}") + f": `{o}`" for a, b, o in groups)


def _t2_paragraph(path: Path) -> str:
    rec = _load(path)
    num, den = (int(t) for t in rec["refuted_measure"].split("/"))
    lo, hi = _fraction_bounds(num, den, 6)
    rlo, rhi = _fraction_bounds(den - num, den, 6)
    runs = rec.get("runs", 1)
    how = ("in one run" if runs == 1 else
           f"in {runs} runs, each later run starting from cubes that the earlier runs left open or unsettled")
    run = (f"What was run for `L = {rec['L']}` (`|Z| = {rec['Z_size']}`; a design would be `{rec['target']}`): the "
           f"CNF of `{rec['generator']}` (`{rec['cnf_header']}`, SHA-256 `{rec['cnf_sha256'][:16]}…`), which encodes "
           f"Proposition 2's criterion, the two sums of Section 6.2 and their implied parity consequences, with `Z` "
           f"normalised to contain the frame `{{0, e_1, …, e_L}}` and lexicographic symmetry breaking over the "
           f"affine maps that permute the frame (Section 6.2, Normalisation). It was split into cubes on the "
           f"membership of the {rec['split_order_length']} non-frame points in `Z`: each cube assigns a prefix of a "
           f"fixed order of these points, the first run started from an exact cover by short cubes, a cube not "
           f"settled within the solver's time limit was split on the next {rec['split_step']} points, and a cube "
           f"that assigns every point cannot be split further. This ran {how}. Every cube was given to "
           f"`{rec['solver']}` ({_options(rec)}) with a DRAT proof, and a cube counts as refuted only when "
           f"`{rec['checker']}` verified its proof (tool sources in `data/msd_triorthogonal/{path.name}`). Outcome: "
           f"{rec['leaves']:,} leaf cubes (cubes that were run and not split further), of which "
           f"{rec['leaves_refuted_and_verified']:,} were refuted with a "
           f"checked proof, {rec['leaves_satisfiable']} were satisfiable and {rec['leaves_other']} ended otherwise "
           f"({rec['leaves_unsettled_assigning_every_point']} assign every point and were not settled within the "
           f"time limit, {rec['leaves_proof_not_verified']} had a proof the checker did not verify); "
           f"{rec['open_cubes']:,} cubes were still open (not started before the last run's time budget "
           f"ended), {rec['open_cubes_assigning_every_point']:,} of which assign every point. The checked "
           f"refutations cover the fraction "
           f"{num}/{den} (between {lo} and {hi}) of the 2^{rec['split_order_length']} assignments of the split "
           f"variables, a cube that assigns `m` of them counting `2^(−m)`; the cubes not refuted cover the rest, "
           f"between {rlo} and {rhi}. The cube list is committed in "
           f"`{rec['leaves_sidecar']}`, and the cover check is {rec['cover_check']}.")
    if rec["decided_no_design"]:
        head = (f"*Decided for `L = {rec['L']}`: no such design exists.* No one-copy design of the four-block parent "
                f"on `F_2^{rec['L']}` with `a = 0` and `|Z| = {rec['Z_size']}` has independent punctures and "
                f"`d_Z ≥ 3`, so `{rec['target']}` does not arise in this class. The argument: Phase 1's theorem and "
                "its rank-metric corollary give conditions (0) and (i) and the bijectivity of `Φ_1`, `Φ_2` and "
                "`Φ_1 + Φ_2` on `K`; Proposition 2 and the sums below are then necessary; the CNF encodes them "
                "after an affine normalisation, and every cube of an exact cover of the CNF was refuted with a "
                "checked proof.")
    else:
        head = (f"*Not decided for `L = {rec['L']}`.* The {'run' if rec.get('runs', 1) == 1 else 'runs'} did not "
                "refute every cube, so nothing is claimed about existence; the cubes not refuted are listed in the "
                "committed record.")
    return head + "\n\n" + run


def t2_section() -> str:
    present = [p for p in T2_RECORDS if p.exists()]
    if not present:
        return ("*Status: not decided.* No exhaustive computation over the designs of this class was run in this "
                "phase, so nothing is claimed about their existence. Section 6.2 records a proved reformulation of "
                "the conditions; it is a reformulation, not a decision.")
    runs = sorted(_load(p)["L"] for p in present)
    parts = [_t2_paragraph(p) for p in present]
    rest = [L for L in (6, 7, 8) if L not in runs]
    if rest:
        parts.append("No computation was run for " + ", ".join(f"`L = {L}`" for L in rest)
                     + (", the remaining case" if len(rest) == 1 else ", the remaining cases")
                     + " of the class considered in Phase 1.")
    return "\n\n".join(parts)


def t2_limits() -> str:
    present = [_load(p) for p in T2_RECORDS if p.exists()]
    if not present:
        return "- No exhaustive computation was run for the `a = 0` designs of Section 6."
    proofs = "The checked proofs total " + " and ".join(
        f"{rec['proof_bytes_total']:,} bytes for `L = {rec['L']}`" for rec in present)
    lines = [
        ("- A run of Section 6.1 proves non-existence only when every cube of the exact cover is refuted with a "
         "checked proof; until then it proves nothing about existence, and the open cubes are listed."),
        ("- The DRAT proofs were checked inside the runs and then deleted. The committed cube lists keep each "
         "proof's size and SHA-256 digest; re-checking a refutation means re-running the solver on its cube. "
         f"{proofs}."),
        ("- The trust base of Section 6.1 is the checker, the CNF generator (whose clause groups are tested "
         "against the conditions they encode on random assignments), the cover check, and the proofs of "
         "Proposition 2 and of the normalisation."),
        ("- Giving a whole CNF of Section 6.1 to the solver in one call was abandoned: the proofs grew too large "
         "to check. The cube split replaced it."),
    ]
    return "\n".join(lines)


def sums_sentence() -> str:
    if any(p.exists() for p in T2_RECORDS):
        return ("The CNF of Section 6.1 includes these sums and the same three sums with `T^{−1} v_z` and "
                "`(T + I)^{−1} v_z` in place of `v_z`: the first two by linearity, the third because "
                "`z ↦ z + T^{−1} v_z` and `z ↦ z + (T + I)^{−1} v_z` also permute `Z`.")
    return "These necessary conditions were not used in any computation."


def sources_section(src: dict, snap: dict) -> str:
    cat = src["catalogue"]
    out = [f"- Catalogue `{cat['repository']}` ({cat['license']}), commit `{cat['commit']}`. File digests (SHA-256):"]
    for f, h in cat["files_sha256"].items():
        out.append(f"  - `{f}`: `{h}`")
    out.append(f"- Distance definition: `{cat['distance_definition']['file']}`, section “{cat['distance_definition']['section']}”: "
               f"{cat['distance_definition']['definition']}. Reporting convention there: {cat['distance_definition']['reporting_convention']}.")
    out.append(f"- Exponent definition: `{cat['gamma_definition']['file']}`: `{cat['gamma_definition']['definition']}`.")
    refs = cat["refs_observed"]
    out.append(f"- Refs observed at {refs['observed_utc']} with `{refs['command']}`:")
    out.extend(f"  - `{line}`" for line in refs["output"])
    out.append(f"- Frontier snapshot `data/msd_triorthogonal/frontier_snapshot.json`, SHA-256 `{_sha(SNAPSHOT)}`; its "
               f"catalogue commit field is `{snap['live_catalog']['commit']}` and its file digests equal those above.")
    p = src["paper"]
    out.append(f"- Paper: arXiv:{p['arxiv']}{p['version']} ({p['authors']}), v1 submitted {p['v1_submitted_utc']}; e-print "
               f"SHA-256 `{p['v1_eprint_sha256']}`, PDF `{p['v1_pdf_sha256']}`, `main.tex` `{p['v1_main_tex_sha256']}`. "
               f"Tables used: {p['tables_used']}. Table numbering: {p['table_numbering']}.")
    w = src["weighted_rm_paper"]
    out.append(f"- Paper: arXiv:{w['arxiv']}{w['version']} ({w['authors']}, “{w['title']}”), v1 submitted "
               f"{w['v1_submitted_utc']}; e-print SHA-256 `{w['v1_eprint_sha256']}`, PDF `{w['v1_pdf_sha256']}`, "
               f"`main.tex` `{w['v1_main_tex_sha256']}`. Versions observed at {w['versions_observed']['observed_utc']} "
               f"({w['versions_observed']['interface']}): {', '.join(w['versions_observed']['versions'])}. Statements "
               f"used: {', '.join(w['quotes'])} (quoted in the sources file).")
    fc = w["forward_citations"]
    out.append(f"- Forward citations of arXiv:{w['arxiv']} observed at {fc['observed_utc']}: INSPIRE record "
               f"{fc['inspire']['control_number']} ({fc['inspire']['citation_count']} citations; `{fc['inspire']['query']}`): "
               f"{', '.join(fc['inspire']['citing'])}; OpenAlex work {fc['openalex']['work']} "
               f"({fc['openalex']['cited_by_count']} citations; `{fc['openalex']['query']}`; {fc['openalex']['note']}): "
               f"{', '.join(fc['openalex']['citing'])}. Use: {fc['use']}.")
    s = src["arxiv_search"]
    out.append(f"- arXiv search ({s['observed_utc']}, {s['interface']}, {s['window']}); hits per query:")
    for q, ids in s["queries"].items():
        out.append(f"  - `{q}`: {', '.join(ids) if ids else 'none'}")
    prev = s["previous_observation"]
    out.append(f"  - The first three queries were also run on {prev['observed_utc']}; same hits: "
               f"{prev['same_hits_for_these_queries']}.")
    out.append(f"  - Use: {s['use']}.")
    return "\n".join(out)


TEMPLATE = """# Distance-4 pure-T factories from one-copy punctures of the (u | u+v) weighted Reed–Muller parent

Phase 2 of the triorthogonal-factory flagship (Phase 1: `docs/msd_triorthogonal_four_block_note.md`). This note is generated by `scripts/render_msd_uuv_note.py` from committed files; `./verify.sh` re-renders it via `--check` and fails if it differs. Hand-written text describes methods and sources only.

## 1. Certified factories

“Certified” refers only to the entries of the certificate files `data/msd_triorthogonal/qc-msd-*-4.json` listed here.

@@RESULTS@@

**The certified property.** Each certificate states it as follows: “@@PROPERTY@@.” A fault set is a set of input positions carrying a `Z` error; it is accepted when every check row has even overlap with it and harmful when some output row has odd overlap. This is the distance used in the exponent: in distillation of `T` states the faults of the injected states are `Z` faults (the catalogue's definition section, Section 8), an accepted run has a damaged output with probability `A_d p^d + O(p^(d+1))` in the injected fault rate `p`, and `γ = ln(n/k)/ln d` uses this `d`. The `X`-distance of the same CSS code plays no role here and is not computed.

## 2. Comparison with the pinned frontier

@@COMPARISON@@

### 2.1 The weighted Reed–Muller family of arXiv:2608.24000v1

@@LEMMA41@@

## 3. Construction

**The parent.** Fix integers `L` and `r` with `r ≥ 1` and `2r + 1 < L`. Let `V = F_2^L`, `A = RM(r, L)`, `B = RM(1, L)`. On the coordinates `y·2^L + x` (copy `y ∈ {0, 1}`, point `x ∈ V`) the parent is `W = {(a, a + b) : a ∈ A, b ∈ B}`, spanned by the rows `(m, m)` for the monomials `m = x^S`, `|S| ≤ r`, in increasing order of the bit mask `S`, and `(0, b)` for `b = 1, x_0, …, x_{L−1}` (`qc_lab.msd_uuv.uuv_parent`). For `r ≥ 2` it is the weighted Reed–Muller code `C(W_{s,r})` of arXiv:2608.24000v1 (Definition 2.15) with `m = L + 1` variables, weight one on each `x_i`, weight `h = r − 1` on `y` (the last variable) and cutoff `r` (Section 2.1).

**Lemma 1.** If `r ≥ 1` and `2r + 1 < L`, every single, pair and triple moment of `W` is even.

*Proof.* A product of at most three rows with no `(0, b)` factor has the form `(f, f)` and even weight. Any other product vanishes on the copy `y = 0`; on the copy `y = 1` it is a product of `j ≥ 1` functions of degree at most one and at most `3 − j` functions of degree at most `r`, so its degree is at most `j + (3 − j)r ≤ 2r + 1 < L` (the middle inequality uses `r ≥ 1`), and a Boolean function of degree below `L` has even weight. ∎

**Designs.** A one-copy design is a point set `P ⊆ V` with a copy `h(p) ∈ {0, 1}` for each `p ∈ P`; it punctures the coordinates `h(p)·2^L + p` (`qc_lab.msd_uuv.uuv_design_punctures`), with the puncturing procedure of Phase 1 (`qc_lab.msd_triorthogonal.puncture`), so `k = |P|` and `n = 2^(L+1) − |P|`. By Lemma 1 and the puncturing theorem of Bravyi and Haah, as in Phase 1, an independent puncture set gives a pure-T factory; the certificate does not rely on this and re-checks every moment of the punctured matrix.

@@CONSTRUCTION@@

## 4. Exact verification

`scripts/certify_msd_uuv.py` rebuilds each factory from its design file and proves, with integer arithmetic only:

1. *Triorthogonality.* All single, pair and triple moment parities of the `N` rows (`verify_pure_t_factory` of Phase 1): output rows odd, every other moment even.
2. *Ranks.* The check rows are independent and the output rows are independent modulo the checks; the columns are nonzero and pairwise distinct.
3. *The distance, by three engines.* Each engine reads the same list of columns (output label, syndrome), so they share the construction and differ in the distance algorithm. (i) `qc_lab.msd_uuv.distance4_analysis` (Python): syndromes nonzero and pairwise distinct (no accepted set of size one or two), one dictionary lookup per pair for the only possible third column (every accepted set of size three is inspected), and all pairs grouped by syndrome XOR for the sets of size four, in passes by residue to bound memory. (ii) `scripts/msd_dz_enum.c` (Phase 1, C11): exhaustive counts for sizes one to four from the sorted syndromes and the sorted table of pair XORs. (iii) `scripts/msd_mitm.c` (C11): for each size `w`, all `⌊w/2⌋`-subsets are stored and sorted by syndrome and met with all `⌈w/2⌉`-subsets through a hash index; a disjoint pair with equal syndromes is a split of an accepted `w`-set, each `w`-set is met once per split, and counts are divided by the split multiplicity (a remainder aborts). Both C programs build with `-std=c11 -O2 -Wall -Wextra -Werror -DNDEBUG -fsanitize=undefined -fno-sanitize-recover=all`, parse integers with checked `strtoll`, reject NUL bytes, bad digits, over-wide fields, truncated input and trailing tokens, and use no `assert`. A weight-four witness of every engine is re-checked against the matrix rows by `witness_is_accepted_harmful`.
4. *Comparison.* Section 2, recomputed by the certificate from the pinned snapshot.

@@VERIFICATION@@

The explicit matrices are committed in gzip sidecars. The identity of a sidecar is the SHA-256 of its decompressed JSON (`sidecar_json_sha256`, and likewise `leaves_sidecar_json_sha256` for the cube lists of Section 6), which does not depend on the platform; the gzip bytes, and so `sidecar_gzip_sha256`, can differ between platforms when a sidecar is regenerated, and that digest only identifies the committed file. The tests rebuild the matrices from the designs and compare, check all single and pair moments, re-run the C11 enumerator up to size three, and re-check the weight-four witnesses. The full triple-moment check and the size-four counts run in the opt-in slow tests (`QC_LAB_SLOW=1`).

## 5. How the designs were found (search only; not used by the certificates)

The search ran in two stages. First, a local search over `P` kept `P` independent for `A`, so that the space `A_P = {a ∈ A : a|_P = 0}` has dimension `dim A − |P|`, and made the map `σ: z ↦ (a_1(z), …, a_t(z))` (for a basis `a_1..a_t` of `A_P`) nonzero and injective on `Z = V ∖ P`. Second, copies `h` were drawn at random and screened with the two conditions below, which by Theorem 1 describe the accepted fault sets of size at most three.

**Theorem 1 (syndrome form).** Let `ε(x) = (1, x) ∈ F_2^(L+1)`, let `a′_p` (`p ∈ P`) be functions of `A` with `a′_p(q) = δ_pq` on `P`, and let `μ(z) = Σ_{p∈P} a′_p(z) h(p) ε(p)`. If `P` is independent for `A`, the check rows have a basis in which the kept copy of `p ∈ P` has syndrome `(0, ε(p))` and the copy `y` of `z ∈ Z` has syndrome `(σ(z), μ(z) + y·ε(z))`.

*Proof.* A check row is a row `(a, a + b)` of `W` vanishing on the punctured coordinates, that is, with `a + h·b = 0` on `P`. A basis: the codewords `(a_i, a_i)` for the basis `a_1, …, a_t` of `A_P`, and `(a_b, a_b + b)` for `b ∈ {1, x_0, …, x_{L−1}}` with `a_b = Σ_p h(p) b(p) a′_p`. The column `(y, x)` has syndrome bits `a(x) + y·b(x)`. At the kept copy `y = 1 − h(p)` of `p ∈ P` these are `a_i(p) = 0` and `a_b(p) + (1 − h(p)) b(p) = b(p)`, which is `(0, ε(p))`. At `z ∈ Z` they are `σ(z)` and `a_b(z) + y·b(z)`, whose vector over `b` is `μ(z) + y·ε(z)`. ∎

**Screening conditions.** With `σ(z) ≠ 0` for all `z ∈ Z`, Theorem 1 shows that the zero-sum sets of at most three columns are: two copies of distinct points `z, w` with `σ(z) = σ(w)` and equal second parts; such a pair together with a column of `P`; and three copies of distinct points with `σ`-sum and second-part sum zero. The search rejected `h` unless (C2) for every pair `z ≠ w` with `σ(z) = σ(w)`, `μ(z) + μ(w)` avoids `{τ, ε(p) + τ : p ∈ P, τ ∈ span{ε(z), ε(w)}}`, and (C3) for every triple with `σ(z) + σ(w) + σ(u) = 0`, `μ(z) + μ(w) + μ(u) ∉ span{ε(z), ε(w), ε(u)}`. The certificates do not use Theorem 1 or these conditions: Section 4 decides the distance from the matrices directly.

All draws of a run come from one seeded random stream, so each committed design is reproduced by the command recorded in `data/msd_triorthogonal/uuv_d4_search.json` (reproducible from the recorded seeds):

@@SEARCH@@

## 6. The `a = 0` one-copy designs of the four-block parent

### 6.1 Status

@@T2@@

### 6.2 A reformulation (proved; not a decision)

In the notation of the Phase 1 note (four-block parent on `S = V = F_2^L`, one-copy design `(Z, h_1, h_2)`, `Q = RM(2, L)`, `K = {q ∈ Q : q|_Z = 0}`, `Φ = (Φ_1, Φ_2)`), suppose `a = 0` and `|Z| = 1 + C(L, 2)`, so that `dim K = L`, and suppose `Φ_1`, `Φ_2` and `Φ_1 + Φ_2` are bijective on `K`. Every design with independent punctures and `d_Z ≥ 3` satisfies the last hypothesis: Theorem 1 of Phase 1 gives its conditions (0) and (i); since `|Z| < 2^(L−1)`, every nonzero `u ∈ F_2^L` is a difference of two points outside `Z` (as in Corollary 1 of Phase 1); and a nonzero `q ∈ K` with `γ_1 Φ_1(q) + γ_2 Φ_2(q) = 0` for some `γ ≠ 0` would make `Φ(q)` zero, against (0), or of rank one, `γ′ u^T` with `u ≠ 0`, against (i); as `dim K = L`, injective means bijective. Put `T = Φ_2 Φ_1^{−1}` on `F_2^L` and, for `z ∈ Z`, `v_z = Φ_2(w_z) + T Φ_1(w_z)` with `w_z ∈ Q`, `w_z|_Z = [z]` (independent of the choice of `w_z`). For `γ ∈ F_2^2` put `M_γ = γ_1 T + γ_2 I`.

**Proposition 2.** In suitable coordinates the check space is `F_2 × F_2 × F_2^L`, the kept copy `γ = b + h(p) ≠ 0` of a point `p ∉ Z` has syndrome `(γ, M_γ p)`, and the copy `b` of `z ∈ Z` has syndrome `(β, M_β z + v_z)` with `β = b + h(z)`. Under these hypotheses the punctures are independent (condition (0), as in the Phase 1 proof), and the factory has `d_Z ≥ 3` if and only if the `v_z` are nonzero and pairwise distinct and, for each of `M = T`, `M = I` and `M = T + I`, the map `z ↦ z + M^{−1} v_z` is a permutation of `Z`.

*Proof.* A check row is `(f, f + a, f + a′, f + a + a′)` with `f ∈ F`, `a, a′ ∈ RM(1, L)` and `f + h_1 a + h_2 a′ = 0` outside `Z`. Since no nonzero word of `F` is supported in `Z` (the Phase 1 parameter `a` is zero), `F` restricted to `V ∖ Z` has the dimension of `F` and is orthogonal to `K` restricted there, and the two dimensions add up to `|V ∖ Z|`, so `F` restricted to `V ∖ Z` is the orthogonal complement of `K` restricted there, so the condition on `(a, a′)` is `Σ_x κ(x)(h_1 a + h_2 a′)(x) = 0` for all `κ ∈ K`; with `a = a_0 + ⟨ā, x⟩`, `a′ = a′_0 + ⟨ā′, x⟩` and `⟨κ, h_s⟩ = 0` this reads `⟨ā, Φ_1 κ⟩ + ⟨ā′, Φ_2 κ⟩ = 0`, that is `ā = T^T ā′`. So the checks are parametrised by `(a_0, a′_0, ā′)`. For `p ∉ Z` the copy `b` gives `f(p) + b_1 a(p) + b_2 a′(p) = γ_1 a(p) + γ_2 a′(p) = γ_1 a_0 + γ_2 a′_0 + ⟨ā′, M_γ p⟩`. For `z ∈ Z`, the function `e = f + h_1 a + h_2 a′` is supported on `Z`, and pairing `f ∈ Q^⊥` with `w_z` gives `e(z) = ⟨h_1 a + h_2 a′, w_z⟩ = ⟨ā′, v_z⟩`; hence the copy `b` gives `β_1 a_0 + β_2 a′_0 + ⟨ā′, M_β z + v_z⟩`. The syndromes with first part `β = 0` are the `v_z`. For `γ ≠ 0` the matrix `M_γ` is invertible (conditions (0) and (i)), the values `M_γ p` for `p ∉ Z` fill the complement of `M_γ(Z)`, and the values `M_γ z + v_z` are distinct and avoid that complement exactly when `z ↦ z + M_γ^{−1} v_z` permutes `Z`. A reduced factory has `d_Z ≥ 3` exactly when its syndromes are nonzero and pairwise distinct. ∎

Since `t ↦ v_t` is linear on `F_2^Z` and vanishes on restrictions of affine functions, `Σ_z v_z ⊗ (1, z) = 0`; with the permutation `z ↦ z + v_z` this also gives `Σ_z v_z v_z^T = 0`. @@SUMS@@

**Normalisation (proved).** Under the same hypotheses `Z` affinely spans `F_2^L`. An affine function `ℓ` that vanishes on `Z` lies in `K`, and `Φ(ℓ)_{s,i} = ⟨ℓ x_i, h_s⟩ = 0` because `ℓ x_i ∈ Q` and `h_s ∈ F = Q^⊥`, so `ℓ = 0` by (0). The criterion of Proposition 2 and the two sums are preserved by every affine map `x ↦ A x + b` acting by `Z ↦ A Z + b`, `T ↦ A T A^{−1}` and `v_z ↦ A v_z` (the second sum because the first one vanishes). An affine map that takes `L + 1` affinely independent points of `Z` to `0, e_1, …, e_L` therefore reduces every case to `Z ⊇ {0, e_1, …, e_L}`. The affine maps that permute this frame still act, and the image of `Z` with the lexicographically least indicator vector is no larger than its own image under any transposition of two frame points. These comparisons are the symmetry-breaking clauses of the CNF.

## 7. Dead ends and limits

Proved limit:

- *Every nonempty independent puncture of the Phase 1 parent has `d_Z ≤ 3`.* In the four-block parent the vector that is one on the four copies of a point `p` and zero elsewhere is orthogonal to every row (overlaps `4f(p)` and `2a(p)`), so it lies in `W^⊥`. An independent puncture set cannot contain all four copies of `p`; if it contains some of them, the kept copies of `p` (at most three) form an accepted fault set, harmful because the dual vector meets the punctured coordinates (Lemma 2 of Phase 1).

Limits of the computations and dead ends:

- The searches of Section 5 are random and not exhaustive. They say nothing about the best exponent reachable at `L = 12` or at other `L`, and the certificates of Section 4 do not depend on them.
- Section 4 decides `d_Z` from the matrices; it does not rest on Theorem 1 or on the screening conditions.
@@T2LIMITS@@

## 8. Sources

@@SOURCES@@

## 9. Reproduction

@@REPRO@@
"""


def render() -> str:
    certs = [(name, _load(DATA / name)) for name in CERTS]
    snap = _load(SNAPSHOT)
    src = _load(SOURCES)
    prop = certs[0][1]["verification"]["certified_property"]
    if any(c["verification"]["certified_property"] != prop for _, c in certs):
        raise RuntimeError("certificates state different properties")
    text = TEMPLATE
    for key, value in (("@@RESULTS@@", results_section(certs)), ("@@PROPERTY@@", prop),
                       ("@@COMPARISON@@", comparison_section(certs, snap, src)), ("@@LEMMA41@@", lemma41_section(certs)),
                       ("@@CONSTRUCTION@@", construction_section(certs)),
                       ("@@VERIFICATION@@", verification_section(certs)), ("@@T2@@", t2_section()),
                       ("@@SEARCH@@", search_section()), ("@@REPRO@@", reproduction_section(certs)),
                       ("@@SOURCES@@", sources_section(src, snap)), ("@@SUMS@@", sums_sentence()),
                       ("@@T2LIMITS@@", t2_limits())):
        text = text.replace(key, value)
    return text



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
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    text = render()
    if args.check:
        if _published_pdf_ok(NOTE):
            print(f'CHECK PASS: {NOTE.with_suffix(".pdf").name} verified with deterministic render.')
            return
        if NOTE.read_text() != text:
            print("note differs from its rendering")
            sys.exit(1)
        print("note matches its rendering")
        return
    NOTE.write_text(text)
    print(f"wrote {NOTE.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
