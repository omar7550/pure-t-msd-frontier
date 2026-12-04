"""Exact integer comparisons of the Phase 8 pure-T factories with published factories.

References compared (every comparison is an integer cross-multiplication n * k' versus n' * k at a
common distance; no floating point is used for a verdict):

  1. The rows of the pinned catalogue snapshot ``data/msd_triorthogonal/frontier_snapshot.json``
     (``live_catalog.pure_T``, catalogue commit 7f738166) that pass the pure-T filter
     ``gate_family == 'T' and gate == '0+1+...+(k-1)'``, applied through the gate record
     ``data/msd_triorthogonal/uuv_d4_catalogue_gates.json``, and the rows of the pinned paper table
     (``paper_2610_06535_table1.pure_T``, arXiv:2610.06535v1 TABLE V).
  2. The lab's own earlier certificates: Phase 7 ``[[3544, 552, 8]]`` and Phase 6 ``[[3589, 507, 8]]``.
  3. A. Wills, arXiv:2608.24000v1, Lemma 4.1: every admissible member (h, w, r) at every m in the
     stated range, enumerated from the definition in ``qc_lab.msd_uuv``.
  4. The Example 3.8 family of the same paper as parametrised in ``scripts/msd_phase7_lemma41.py``:
     3r < m, 1 <= w <= r, d = C(r+1, >w), k = sum_{i<=w} C(m, i), n = 2^m - k.

For a distance-8 factory the script finds the exact first m at which some Lemma 4.1 member of distance
8 has an exponent at or below the factory's (the crossing), having enumerated every smaller m.  For a
factory quoted with a length cap (n <= cap) it enumerates every member of both families with n <= cap;
since k <= 2^(m-1) in both families, n <= cap forces 2^(m-1) <= cap.
"""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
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


def gamma_9dp(n: int, k: int, d: int) -> list[str]:
    lo, hi = gamma_interval(n, k, d, terms=120)
    return list(decimal_bounds(lo, hi, 9))


def lemma41_all_members(m: int) -> list[dict[str, int]]:
    """Every admissible (h, w, r) of Lemma 4.1 at this m, with its exact parameters."""
    out = []
    for r in range(1, m):
        for h in range(1, r + 1):
            for w in range(1, r + 1):
                if lemma41_admissible(m, h, w, r):
                    out.append(lemma41_member(m, h, w, r))
    return out


def lemma41_members_d(m: int, d: int) -> list[dict[str, int]]:
    """Every admissible (h, w, r) at this m with distance exactly d; distance is tested before the member is built."""
    out = []
    for r in range(1, m):
        for h in range(1, r + 1):
            for w in range(1, r + 1):
                if lemma41_distance(h, w, r) == d and lemma41_admissible(m, h, w, r):
                    out.append(lemma41_member(m, h, w, r))
    return out


def example38_all_members(m: int) -> list[dict[str, int]]:
    """Every member of the Example 3.8 family at this m (3r < m, 1 <= w <= r)."""
    out = []
    for r in range(1, m):
        if 3 * r >= m:
            break
        for w in range(1, r + 1):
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
    """Exact test 'factory has the strictly lower exponent at the same distance': n * k_ref < n_ref * k."""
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


def compare_catalogue(n: int, k: int, d: int, cat: list[dict[str, Any]], tab: list[dict[str, Any]], n_cap: int | None) -> dict[str, Any]:
    """Populations: catalogue rows with distance exactly d flagged exact, and table rows with distance d not flagged as a lower bound."""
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
            "rows_at_or_below_factory_all_n": len(at_or_below_all),
            "rows_at_or_below_factory_all_n_list": [_ref_row(r, d, ("label",)) for r in at_or_below_all],
        }
        if best is not None:
            entry["best_in_scope"] = {**_ref_row(best, d, ("label",)), **cross(n, k, best)}
        if best_any is not None:
            entry["best_all_n"] = {**_ref_row(best_any, d, ("label",)), **cross(n, k, best_any)}
        out[tag] = entry
    # Rows of any distance >= d (exact or not) whose ratio n/k is at or below the factory's: these would
    # dominate it (larger or equal distance, no larger overhead ratio).
    dom = [r for r in cat if r["d"] >= d and (n_cap is None or r["n"] <= n_cap) and r["n"] * k <= n * r["k"]]
    out["catalogue_rows_d_ge_with_ratio_at_or_below_in_scope"] = {
        "count": len(dom),
        "rows": [{"n": r["n"], "k": r["k"], "d": r["d"], "d_is_exact": bool(r.get("d_is_exact", False)), "label": r.get("label")} for r in dom],
    }
    return out


def compare_wills_crossing(n: int, k: int, d: int) -> dict[str, Any]:
    """First m with a Lemma 4.1 member of distance d whose exponent is at or below the factory's."""
    best_beaten = None
    first_admissible = None
    for m in range(3, M_SEARCH_LIMIT + 1):
        members = lemma41_members_d(m, d)
        if not members:
            continue
        if first_admissible is None:
            first_admissible = m
        best = best_by_ratio(members)
        assert best is not None
        if same_distance_gamma_order(best["n"], best["k"], n, k) <= 0:
            assert best_beaten is not None
            return {
                "distance": d,
                "first_admissible_m": first_admissible,
                "factory_beats_every_member_with_m_below": m,
                "members_enumerated_for_m_from_3_to": m,
                "best_beaten_member": {**best_beaten, "gamma_9dp": gamma_9dp(best_beaten["n"], best_beaten["k"], d), **cross(n, k, best_beaten)},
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
    raise RuntimeError(f"no crossing found up to m = {M_SEARCH_LIMIT}")


def compare_families_capped(n: int, k: int, d: int, n_cap: int) -> dict[str, Any]:
    """Every Lemma 4.1 and Example 3.8 member with n <= n_cap (k <= 2^(m-1) forces 2^(m-1) <= n_cap)."""
    m_max = 1
    while 2 ** (m_max) <= n_cap:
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
            entry["best_member_with_distance_d"] = {**best_same, "gamma_9dp": gamma_9dp(best_same["n"], best_same["k"], d), **cross(n, k, best_same)}
        out[tag] = entry
    return out


def compare_example38_all_m(n: int, k: int, d: int) -> dict[str, Any]:
    """Example 3.8 members of distance d over all m.

    For fixed (r, w), k(m + 1) = 2 k(m) - C(m, w) < 2 k(m), so 2^m / k(m) and hence n / k = 2^m / k - 1
    strictly increase with m: the member with the least admissible m = 3r + 1 has the lowest exponent.
    """
    hits = [(r, w) for r in range(1, 40) for w in range(1, r + 1) if binom_above(r + 1, w) == d]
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
    """Catalogue rows passing the pure-T filter, the paper-table rows, and a record of the filter."""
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


def compute_phase8_comparisons(factories: list[dict[str, Any]], snapshot_path: Path, gates_path: Path | None = None) -> dict[str, Any]:
    gates_path = gates_path or snapshot_path.parent / "uuv_d4_catalogue_gates.json"
    cat, tab, filter_record = pure_t_rows(snapshot_path, gates_path)
    lab_refs = [
        {"name": "Phase 7 [[3544,552,8]]", "n": 3544, "k": 552, "d": 8, "certificate": "data/msd_triorthogonal/phase7/qc-msd-3544-552-8.json"},
        {"name": "Phase 6 [[3589,507,8]]", "n": 3589, "k": 507, "d": 8, "certificate": "data/msd_triorthogonal/phase6/qc-msd-3589-507-8.json"},
    ]
    out_f = []
    for f in factories:
        n, k, d = int(f["n"]), int(f["k"]), int(f["d"])
        n_cap = f.get("n_cap")
        glo, ghi = gamma_interval(n, k, d, terms=120)
        entry: dict[str, Any] = {
            "name": f["name"],
            "n": n,
            "k": k,
            "d": d,
            "scope_n_cap": n_cap,
            "gamma_9dp": list(decimal_bounds(glo, ghi, 9)),
            "dk_minus_n": d * k - n,
            "sublinear_n_lt_dk": n < d * k,
            "gamma_below_088": bool(ghi < Fraction(88, 100)),
            "gamma_below_090": bool(ghi < Fraction(9, 10)),
            "published": compare_catalogue(n, k, d, cat, tab, n_cap),
            "lab_certificates_same_d": [{**ref, "gamma_9dp": gamma_9dp(ref["n"], ref["k"], d), **cross(n, k, ref)} for ref in lab_refs if ref["d"] == d],
            "example38_all_m": compare_example38_all_m(n, k, d),
        }
        if n_cap is None:
            entry["wills_lemma41_crossing"] = compare_wills_crossing(n, k, d)
        else:
            entry["families_with_n_le_cap"] = compare_families_capped(n, k, d, int(n_cap))
        out_f.append(entry)
    return {
        "schema": "msd_phase8_comparisons_v1",
        "source": {
            "snapshot_file": "data/msd_triorthogonal/frontier_snapshot.json",
            "catalogue_commit": CATALOGUE_COMMIT,
            "catalogue_population": "live_catalog.pure_T rows of the snapshot that pass the pure-T filter",
            "catalogue_filter": filter_record,
            "catalogue_rows_total": len(cat),
            "paper_table": "arXiv:2610.06535v1 TABLE V (paper_2610_06535_table1.pure_T rows of the snapshot)",
            "paper_table_rows_total": len(tab),
            "wills_paper": "arXiv:2608.24000v1 Lemma 4.1 and Example 3.8",
        },
        "factories": out_f,
    }


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    res = compute_phase8_comparisons(
        [
            {"name": "L13_r5_hyper12_c156_s0_k2290", "n": 14094, "k": 2290, "d": 8, "n_cap": None},
            {"name": "RM3_10_cap7_k48", "n": 976, "k": 48, "d": 9, "n_cap": 1000},
        ],
        root / "data" / "msd_triorthogonal" / "frontier_snapshot.json",
    )
    print(json.dumps(res, indent=2))
