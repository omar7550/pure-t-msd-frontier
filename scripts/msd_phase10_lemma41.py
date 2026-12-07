"""Exact integer comparisons of the Phase 10 n <= 1000 pure-T factories with published factories.

References compared (every comparison is an integer cross-multiplication n * k' versus n' * k at a
common distance; no floating point is used for a verdict):

  1. The rows of the pinned catalogue snapshot ``data/msd_triorthogonal/frontier_snapshot.json``
     (``live_catalog.pure_T``, catalogue commit 7f738166) that pass the pure-T filter
     ``gate_family == 'T' and gate == '0+1+...+(k-1)'``, applied through the gate record
     ``data/msd_triorthogonal/uuv_d4_catalogue_gates.json``, and the rows of the pinned paper table
     (``paper_2610_06535_table1.pure_T``, arXiv:2610.06535v1 TABLE V).
  2. Open pull request #3 on ``shubhamj810/magic-state-factory-repo`` ([[979, 45, 9]] and
     [[1008, 16, 11]] as named in the pull-request title).
  3. Earlier lab certificates: Phase 8 [[976, 48, 9]] at d = 9, and Phase 9 [[14055, 2329, 8]],
     Phase 8 [[14094, 2290, 8]], Phase 7 [[3544, 552, 8]], Phase 6 [[3589, 507, 8]] at d = 8.
  4. A. Wills, arXiv:2608.24000v1, Lemma 4.1 and Example 3.8 (both capped at n <= 1000 and
     all-m / crossing analysis).
  5. Exact Pigeonhole No-Go bound for punctured RM(3, 10) at distance d_Z >= 11:
     C(20, 3) = 1140 > 1024 = 2^10 forces k <= 19 and n = 1024 - k >= 1005 > 1000.
"""

from __future__ import annotations

import hashlib
import json
from math import comb
from pathlib import Path
from typing import Any

from qc_lab.msd_uuv import (
    binom_above,
    decimal_bounds,
    gamma_interval,
    lemma41_admissible,
    lemma41_distance,
    lemma41_member,
    same_distance_gamma_order,
)

CATALOGUE_COMMIT = "7f738166c013444c401f7afde04294f8627afc4e"
M_SEARCH_LIMIT = 160
GAMMA_TERMS_9DP = 250
GAMMA_TERMS_80DP = 1500


def gamma_9dp(n: int, k: int, d: int) -> list[str]:
    lo, hi = gamma_interval(n, k, d, terms=GAMMA_TERMS_9DP)
    return list(decimal_bounds(lo, hi, 9))


def gamma_80dp(n: int, k: int, d: int) -> list[str]:
    lo, hi = gamma_interval(n, k, d, terms=GAMMA_TERMS_80DP)
    return list(decimal_bounds(lo, hi, 80))


def lemma41_all_members(m: int) -> list[dict[str, int]]:
    out = []
    for r in range(1, m):
        for h in range(1, r + 1):
            for w in range(1, r + 1):
                if lemma41_admissible(m, h, w, r):
                    out.append(lemma41_member(m, h, w, r))
    return out


def lemma41_members_d(m: int, d: int) -> list[dict[str, int]]:
    out = []
    for r in range(1, m):
        for h in range(1, r + 1):
            for w in range(1, r + 1):
                if lemma41_distance(h, w, r) == d and lemma41_admissible(m, h, w, r):
                    out.append(lemma41_member(m, h, w, r))
    return out


def example38_all_members(m: int) -> list[dict[str, int]]:
    out = []
    for r in range(1, m):
        if 3 * r >= m:
            break
        for w in range(1, r):
            k = sum(comb(m, i) for i in range(w + 1))
            out.append({"m": m, "r": r, "w": w, "n": 2**m - k, "k": k, "d": binom_above(r + 1, w)})
    return out


def best_by_ratio(rows: list[dict[str, Any]]) -> dict[str, Any] | None:
    best = None
    for row in rows:
        if best is None or same_distance_gamma_order(row["n"], row["k"], best["n"], best["k"]) < 0:
            best = row
    return best


def cross(n: int, k: int, ref: dict[str, Any]) -> dict[str, Any]:
    return {
        "ref_n": ref["n"],
        "ref_k": ref["k"],
        "lhs_n_times_refk": n * ref["k"],
        "rhs_refn_times_k": ref["n"] * k,
        "factory_strictly_lower_gamma": n * ref["k"] < ref["n"] * k,
    }


def _ref_row(row: dict[str, Any], d: int, extra: tuple[str, ...] = ()) -> dict[str, Any]:
    out = {"n": row["n"], "k": row["k"], "d": d, "gamma_9dp": gamma_9dp(row["n"], row["k"], d)}
    for key in extra:
        if key in row:
            out[key] = row[key]
    return out


def compare_catalogue(
    n: int, k: int, d: int, cat: list[dict[str, Any]], tab: list[dict[str, Any]], n_cap: int | None
) -> dict[str, Any]:
    c_all = [r for r in cat if r["d"] == d and r.get("d_is_exact", False)]
    t_all = [r for r in tab if r["d"] == d and not r.get("d_lower_bound_only", False)]
    out: dict[str, Any] = {}
    for tag, rows in (("catalogue", c_all), ("table_v", t_all)):
        scoped = [r for r in rows if n_cap is None or r["n"] <= n_cap]
        best = best_by_ratio(scoped)
        best_any = best_by_ratio(rows)
        at_or_below_scoped = [r for r in scoped if same_distance_gamma_order(r["n"], r["k"], n, k) <= 0]
        at_or_below_all = [r for r in rows if same_distance_gamma_order(r["n"], r["k"], n, k) <= 0]
        entry: dict[str, Any] = {
            "rows_exact_d_all_n": len(rows),
            "rows_exact_d_in_scope": len(scoped),
            "scope_n_cap": n_cap,
            "rows_at_or_below_factory_in_scope": len(at_or_below_scoped),
            "rows_at_or_below_factory_in_scope_list": [_ref_row(r, d, ("label",)) for r in at_or_below_scoped],
            "rows_at_or_below_factory_all_n": len(at_or_below_all),
            "rows_at_or_below_factory_all_n_list": [_ref_row(r, d, ("label",)) for r in at_or_below_all],
        }
        if best is not None:
            entry["best_in_scope"] = {**_ref_row(best, d, ("label",)), **cross(n, k, best)}
        if best_any is not None:
            entry["best_all_n"] = {**_ref_row(best_any, d, ("label",)), **cross(n, k, best_any)}
        out[tag] = entry

    dom = [r for r in cat if r["d"] >= d and (n_cap is None or r["n"] <= n_cap) and r["n"] * k <= n * r["k"]]
    out["catalogue_rows_d_ge_with_ratio_at_or_below_in_scope"] = {
        "count": len(dom),
        "rows": [
            {
                "n": r["n"],
                "k": r["k"],
                "d": r["d"],
                "d_is_exact": bool(r.get("d_is_exact", False)),
                "label": r.get("label"),
                "gamma_9dp": gamma_9dp(r["n"], r["k"], r["d"]),
            }
            for r in dom
        ],
    }
    return out


def compare_wills_crossing(n: int, k: int, d: int) -> dict[str, Any]:
    best_beaten = None
    first_admissible = None
    for m in range(3, M_SEARCH_LIMIT + 1):
        members = lemma41_members_d(m, d)
        if not members:
            continue
        if first_admissible is None:
            first_admissible = m
        best = best_by_ratio(members)
        if best is None:
            raise RuntimeError(f"empty best_by_ratio for non-empty Lemma 4.1 members at m={m}, d={d}")
        if same_distance_gamma_order(best["n"], best["k"], n, k) <= 0:
            return {
                "distance": d,
                "first_admissible_m": first_admissible,
                "factory_beats_every_member_with_m_below": m,
                "members_enumerated_for_m_from_3_to": m,
                "best_beaten_member": (
                    None
                    if best_beaten is None
                    else {**best_beaten, "gamma_9dp": gamma_9dp(best_beaten["n"], best_beaten["k"], d), **cross(n, k, best_beaten)}
                ),
                "first_crossing_member": {
                    **best,
                    "gamma_9dp": gamma_9dp(best["n"], best["k"], d),
                    "lhs_willsn_times_k": best["n"] * k,
                    "rhs_n_times_willsk": n * best["k"],
                    "wills_at_or_below_factory": best["n"] * k <= n * best["k"],
                    "length_ratio_floor": best["n"] // n,
                },
            }
        if best_beaten is None or same_distance_gamma_order(best["n"], best["k"], best_beaten["n"], best_beaten["k"]) < 0:
            best_beaten = best
    return {
        "distance": d,
        "first_admissible_m": first_admissible,
        "no_admissible_member_up_to_m": M_SEARCH_LIMIT,
    }


def compare_families_capped(n: int, k: int, d: int, n_cap: int) -> dict[str, Any]:
    m_max = 1
    while 2**m_max <= n_cap:
        m_max += 1
    out: dict[str, Any] = {"n_cap": n_cap, "m_enumerated_from_3_to": m_max}
    for tag, fn in (("wills_lemma41", lemma41_all_members), ("example38", example38_all_members)):
        members = [mem for m in range(3, m_max + 1) for mem in fn(m) if mem["n"] <= n_cap]
        same_d = [mem for mem in members if mem["d"] == d]
        ge_d = [mem for mem in members if mem["d"] >= d]
        best_same = best_by_ratio(same_d)
        dominating = [mem for mem in ge_d if mem["n"] * k <= n * mem["k"]]
        entry: dict[str, Any] = {
            "members_with_n_le_cap": len(members),
            "members_with_distance_d": len(same_d),
            "members_with_distance_ge_d": len(ge_d),
            "members_with_distance_ge_d_and_ratio_at_or_below_factory": len(dominating),
        }
        if best_same is not None:
            entry["best_member_with_distance_d"] = {
                **best_same,
                "gamma_9dp": gamma_9dp(best_same["n"], best_same["k"], d),
                **cross(n, k, best_same),
            }
        out[tag] = entry
    return out


def compare_example38_all_m(n: int, k: int, d: int) -> dict[str, Any]:
    hits = [(r, w) for r in range(1, 40) for w in range(1, r) if binom_above(r + 1, w) == d]
    members = []
    for r, w in hits:
        m0 = 3 * r + 1
        seq = []
        for m in (m0, m0 + 1, m0 + 2):
            kk = sum(comb(m, i) for i in range(w + 1))
            seq.append({"m": m, "r": r, "w": w, "n": 2**m - kk, "k": kk, "d": d})
        if not (seq[0]["n"] * seq[1]["k"] < seq[1]["n"] * seq[0]["k"] and seq[1]["n"] * seq[2]["k"] < seq[2]["n"] * seq[1]["k"]):
            raise RuntimeError("Example 3.8 ratio is not increasing in m")
        members.append(seq[0])
    best = best_by_ratio(members)
    if best is None:
        return {"distance": d, "parameter_pairs_r_w": [], "members_exist": False}
    return {
        "distance": d,
        "parameter_pairs_r_w": [list(p) for p in hits],
        "members_exist": True,
        "best_member_least_m": {**best, "gamma_9dp": gamma_9dp(best["n"], best["k"], d), **cross(n, k, best)},
    }


def pure_t_rows(snapshot_path: Path, gates_path: Path) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, Any]]:
    raw = snapshot_path.read_bytes()
    snap = json.loads(raw)
    gates_doc = json.loads(gates_path.read_text(encoding="utf-8"))
    if gates_doc["snapshot_sha256"] != hashlib.sha256(raw).hexdigest() or gates_doc["catalogue_commit"] != snap["live_catalog"]["commit"]:
        raise RuntimeError("the gate record does not belong to this snapshot")
    gates = gates_doc["gates"]
    rows = snap["live_catalog"]["pure_T"]
    keep, left_out = [], []
    for row in rows:
        fam, gate = gates[row["label"]]
        if fam == "T" and gate == "+".join(str(i) for i in range(row["k"])):
            keep.append(row)
        else:
            left_out.append({"label": row["label"], "n": row["n"], "k": row["k"], "d": row["d"], "gate": gate})
    record = {
        "filter": "gate_family == 'T' and gate == '0+1+...+(k-1)'",
        "gate_record_file": "data/msd_triorthogonal/uuv_d4_catalogue_gates.json",
        "snapshot_rows": len(rows),
        "rows_passing_filter": len(keep),
        "rows_left_out": left_out,
    }
    return keep, snap["paper_2610_06535_table1"]["pure_T"], record


def pigeonhole_rm3_l10_d11_nogo() -> dict[str, Any]:
    """Exact Pigeonhole obstruction for punctured RM(3, 10) at distance d_Z >= 11."""
    k_threshold = 20
    triples = comb(k_threshold, 3)
    space_size = 1 << 10
    if triples != 1140 or not triples > space_size:
        raise RuntimeError(f"unexpected pigeonhole triple count: {triples} vs {space_size}")
    max_k = k_threshold - 1
    min_n = space_size - max_k
    if max_k != 19 or min_n != 1005 or not min_n > 1000:
        raise RuntimeError(f"unexpected pigeonhole bound: max_k={max_k}, min_n={min_n}")
    return {
        "parent_code": "RM(3, 10)",
        "dual_code": "RM(6, 10)",
        "dual_min_weight": 16,
        "ambient_space_size": space_size,
        "k_threshold": k_threshold,
        "triples_at_threshold": triples,
        "pigeonhole_inequality_holds": triples > space_size,
        "forced_4flat_puncture_intersection_min": 6,
        "forced_d_Z_upper_bound_for_k_ge_20": 10,
        "max_k_for_d_ge_11": max_k,
        "min_n_for_d_ge_11": min_n,
        "min_n_exceeds_1000": min_n > 1000,
    }


def compute_phase10_comparisons(
    factories: list[dict[str, Any]], snapshot_path: Path, gates_path: Path | None = None
) -> dict[str, Any]:
    gates_path = gates_path or snapshot_path.parent / "uuv_d4_catalogue_gates.json"
    cat, tab, filter_record = pure_t_rows(snapshot_path, gates_path)
    lab_refs = [
        {"name": "Phase 9 [[14055,2329,8]]", "n": 14055, "k": 2329, "d": 8, "n_le_1000": False, "certificate": "data/msd_triorthogonal/phase9/qc-msd-14055-2329-8.json"},
        {"name": "Phase 8 [[14094,2290,8]]", "n": 14094, "k": 2290, "d": 8, "n_le_1000": False, "certificate": "data/msd_triorthogonal/phase8/qc-msd-14094-2290-8.json"},
        {"name": "Phase 8 [[976,48,9]]", "n": 976, "k": 48, "d": 9, "n_le_1000": True, "certificate": "data/msd_triorthogonal/phase8/qc-msd-976-48-9.json"},
        {"name": "Phase 7 [[3544,552,8]]", "n": 3544, "k": 552, "d": 8, "n_le_1000": False, "certificate": "data/msd_triorthogonal/phase7/qc-msd-3544-552-8.json"},
        {"name": "Phase 6 [[3589,507,8]]", "n": 3589, "k": 507, "d": 8, "n_le_1000": False, "certificate": "data/msd_triorthogonal/phase6/qc-msd-3589-507-8.json"},
    ]
    pr3_refs = [
        {"name": "Catalogue PR #3 [[979,45,9]]", "n": 979, "k": 45, "d": 9, "n_le_1000": True, "pr_number": 3},
        {"name": "Catalogue PR #3 [[1008,16,11]]", "n": 1008, "k": 16, "d": 11, "n_le_1000": False, "pr_number": 3},
    ]
    out_f = []
    for f in factories:
        n, k, d = int(f["n"]), int(f["k"]), int(f["d"])
        n_cap = f.get("n_cap", 1000)
        entry: dict[str, Any] = {
            "name": f["name"],
            "n": n,
            "k": k,
            "d": d,
            "scope_n_cap": n_cap,
            "gamma_9dp": gamma_9dp(n, k, d),
            "gamma_80dp": gamma_80dp(n, k, d),
            "dk_minus_n": d * k - n,
            "sublinear_n_lt_dk": n < d * k,
            "published": compare_catalogue(n, k, d, cat, tab, n_cap),
            "open_pr3_same_d": [
                {**ref, "gamma_9dp": gamma_9dp(ref["n"], ref["k"], d), **cross(n, k, ref)}
                for ref in pr3_refs
                if ref["d"] == d
            ],
            "lab_certificates_same_d": [
                {**ref, "gamma_9dp": gamma_9dp(ref["n"], ref["k"], d), **cross(n, k, ref)}
                for ref in lab_refs
                if ref["d"] == d
            ],
            "example38_all_m": compare_example38_all_m(n, k, d),
            "families_with_n_le_cap": compare_families_capped(n, k, d, int(n_cap)),
            "wills_lemma41_crossing": compare_wills_crossing(n, k, d),
        }
        out_f.append(entry)
    return {
        "schema": "msd_phase10_comparisons_v1",
        "source": {
            "snapshot_file": "data/msd_triorthogonal/frontier_snapshot.json",
            "catalogue_commit": CATALOGUE_COMMIT,
            "catalogue_population": "live_catalog.pure_T rows of the snapshot that pass the pure-T filter",
            "catalogue_filter": filter_record,
            "catalogue_rows_total": len(cat),
            "paper_table": "arXiv:2610.06535v1 TABLE V (paper_2610_06535_table1.pure_T rows of the snapshot)",
            "paper_table_rows_total": len(tab),
            "open_pr3_reference": "shubhamj810/magic-state-factory-repo PR #3 (titles: [[979,45,9]] and [[1008,16,11]])",
            "wills_paper": "arXiv:2608.24000v1 Lemma 4.1 and Example 3.8",
        },
        "pigeonhole_rm3_l10_d11_nogo": pigeonhole_rm3_l10_d11_nogo(),
        "factories": out_f,
    }


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    res = compute_phase10_comparisons(
        [
            {"name": "RM3_10_C15C4_k76_d8", "n": 948, "k": 76, "d": 8, "n_cap": 1000},
            {"name": "RM3_10_C17C2_k55_d9", "n": 969, "k": 55, "d": 9, "n_cap": 1000},
            {"name": "RM3_10_C11C2_k34_d10", "n": 990, "k": 34, "d": 10, "n_cap": 1000},
        ],
        root / "data" / "msd_triorthogonal" / "frontier_snapshot.json",
    )
    print(json.dumps(res, indent=2))
