"""Exact integer comparisons of the Phase 12 pure-T factory ``[[55904, 9632, 8]]`` with published factories.

Every verdict is an exact integer cross-multiplication ``n * k' < n' * k`` at distance 8 or an exact integer
power inequality ``n^q < d^p * k^q`` (zero floating point, zero ``assert`` statements so ``python3 -O``
enforces every invariant).

References compared:
  1. The pinned catalogue snapshot ``data/msd_triorthogonal/frontier_snapshot.json`` (catalogue commit
     ``7f738166``, pure-T filter via ``data/msd_triorthogonal/uuv_d4_catalogue_gates.json``) and TABLE V of
     arXiv:2610.06535v1.
  2. Earlier lab distance-8 certificates: Phase 11 ``[[14042, 2342, 8]]``, Phase 9 ``[[14055, 2329, 8]]``,
     Phase 8 ``[[14094, 2290, 8]]``, Phase 7 ``[[3544, 552, 8]]``, Phase 6 ``[[3589, 507, 8]]``.
  3. A. Wills, arXiv:2608.24000v1, Lemma 4.1: every admissible ``(h, w, r)`` of distance 8 for ``m = 3, ...``
     up to the exact first crossing ``m``.
  4. A. Wills, arXiv:2608.24000v1, Example 3.8 with exact ``1 <= w < r`` (``3r < m``, ``d = C(r+1, >w)``).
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
SERIES_TERMS = 600

LAB_REFS = [
    {"name": "Phase 11 [[14042,2342,8]]", "n": 14042, "k": 2342, "d": 8, "certificate": "data/msd_triorthogonal/phase11/qc-msd-14042-2342-8.json"},
    {"name": "Phase 9 [[14055,2329,8]]", "n": 14055, "k": 2329, "d": 8, "certificate": "data/msd_triorthogonal/phase9/qc-msd-14055-2329-8.json"},
    {"name": "Phase 8 [[14094,2290,8]]", "n": 14094, "k": 2290, "d": 8, "certificate": "data/msd_triorthogonal/phase8/qc-msd-14094-2290-8.json"},
    {"name": "Phase 7 [[3544,552,8]]", "n": 3544, "k": 552, "d": 8, "certificate": "data/msd_triorthogonal/phase7/qc-msd-3544-552-8.json"},
    {"name": "Phase 6 [[3589,507,8]]", "n": 3589, "k": 507, "d": 8, "certificate": "data/msd_triorthogonal/phase6/qc-msd-3589-507-8.json"},
]

# Exact rational thresholds p/q tested via n^q < d^p * k^q:
# 0.86 (43/50), 0.85 (17/20), 0.846 (423/500), and 148/175 (~0.845714).
THRESHOLDS = [(43, 50), (17, 20), (423, 500), (148, 175)]


def _strict_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _reject_nonfinite(tok: str) -> Any:
    raise ValueError(f"non-finite JSON constant: {tok!r}")


def load_strict_json(path: Path) -> Any:
    raw = path.read_bytes()
    if b"\r\n" in raw or b"\r" in raw:
        raise ValueError(f"CRLF or CR line ending in {path}")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=_strict_pairs, parse_constant=_reject_nonfinite)


def gamma_9dp(n: int, k: int, d: int) -> list[str]:
    lo, hi = gamma_interval(n, k, d, terms=120)
    return list(decimal_bounds(lo, hi, 9))


def gamma_80dp(n: int, k: int, d: int) -> list[str]:
    lo, hi = gamma_interval(n, k, d, terms=SERIES_TERMS)
    a, b = decimal_bounds(lo, hi, 80)
    if int(b.replace(".", "")) - int(a.replace(".", "")) != 1:
        raise ValueError("rational enclosure wider than one unit of the 80th decimal place")
    return [a, b]


def below_threshold(n: int, k: int, d: int, p: int, q: int) -> dict[str, Any]:
    if not (isinstance(p, int) and isinstance(q, int) and p > 0 and q > 0):
        raise ValueError("threshold p, q must be positive integers")
    lhs = n**q
    rhs = (d**p) * (k**q)
    return {
        "p": p,
        "q": q,
        "threshold": f"{p}/{q}",
        "statement": f"n^{q} < d^{p} * k^{q}",
        "lhs_decimal_digits": len(str(lhs)),
        "rhs_decimal_digits": len(str(rhs)),
        "holds": lhs < rhs,
    }


def cross(n: int, k: int, ref: dict[str, Any]) -> dict[str, Any]:
    ref_n, ref_k = int(ref["n"]), int(ref["k"])
    return {
        "ref_n": ref_n,
        "ref_k": ref_k,
        "lhs_n_times_refk": n * ref_k,
        "rhs_refn_times_k": ref_n * k,
        "factory_strictly_lower_gamma": n * ref_k < ref_n * k,
    }


def best_by_ratio(rows: list[dict[str, Any]]) -> dict[str, Any] | None:
    best = None
    for row in rows:
        if best is None or same_distance_gamma_order(int(row["n"]), int(row["k"]), int(best["n"]), int(best["k"])) < 0:
            best = row
    return best


def _ref_row(row: dict[str, Any], d: int, extra: tuple[str, ...] = ()) -> dict[str, Any]:
    out: dict[str, Any] = {"n": int(row["n"]), "k": int(row["k"]), "d": d, "gamma_9dp": gamma_9dp(int(row["n"]), int(row["k"]), d)}
    for key in extra:
        if key in row:
            out[key] = row[key]
    return out


def pure_t_rows(snapshot_path: Path, gates_path: Path) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, Any]]:
    raw = snapshot_path.read_bytes()
    if b"\r\n" in raw or b"\r" in raw:
        raise ValueError(f"CRLF or CR line ending in {snapshot_path}")
    snap = json.loads(raw.decode("utf-8"), object_pairs_hook=_strict_pairs, parse_constant=_reject_nonfinite)
    gates_doc = load_strict_json(gates_path)
    if gates_doc["snapshot_sha256"] != hashlib.sha256(raw).hexdigest() or gates_doc["catalogue_commit"] != snap["live_catalog"]["commit"]:
        raise ValueError("gate record does not belong to snapshot")
    gates = gates_doc["gates"]
    rows = snap["live_catalog"]["pure_T"]
    keep: list[dict[str, Any]] = []
    left_out: list[dict[str, Any]] = []
    for row in rows:
        fam, gate = gates[row["label"]]
        if fam == "T" and gate == "+".join(str(i) for i in range(int(row["k"]))):
            keep.append(row)
        else:
            left_out.append({"label": row["label"], "n": row["n"], "k": row["k"], "d": row["d"], "gate": gate})
    record = {
        "filter": "gate_family == 'T' and gate == '0+1+...+(k-1)'",
        "gate_record_file": "data/msd_triorthogonal/uuv_d4_catalogue_gates.json",
        "snapshot_rows": len(rows),
        "rows_passing_filter": len(keep),
        "rows_excluded": left_out,
    }
    return keep, snap["paper_2610_06535_table1"]["pure_T"], record


def compare_catalogue(n: int, k: int, d: int, cat: list[dict[str, Any]], tab: list[dict[str, Any]], n_cap: int | None) -> dict[str, Any]:
    c_all = [r for r in cat if int(r["d"]) == d and r.get("d_is_exact", False)]
    t_all = [r for r in tab if int(r["d"]) == d and not r.get("d_lower_bound_only", False)]
    out: dict[str, Any] = {}
    for tag, rows in (("catalogue", c_all), ("table_v", t_all)):
        scoped = [r for r in rows if n_cap is None or int(r["n"]) <= n_cap]
        best = best_by_ratio(scoped)
        best_any = best_by_ratio(rows)
        at_or_below_scoped = [r for r in scoped if same_distance_gamma_order(int(r["n"]), int(r["k"]), n, k) <= 0]
        at_or_below_all = [r for r in rows if same_distance_gamma_order(int(r["n"]), int(r["k"]), n, k) <= 0]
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
    dom = [r for r in cat if int(r["d"]) >= d and (n_cap is None or int(r["n"]) <= n_cap) and int(r["n"]) * k <= n * int(r["k"])]
    out["catalogue_rows_d_ge_with_ratio_at_or_below_in_scope"] = {
        "count": len(dom),
        "rows": [{"n": r["n"], "k": r["k"], "d": r["d"], "d_is_exact": bool(r.get("d_is_exact", False)), "label": r.get("label")} for r in dom],
    }
    return out


def lemma41_members_d(m: int, d: int) -> list[dict[str, int]]:
    out = []
    for r in range(1, m):
        for h in range(1, r + 1):
            for w in range(1, r + 1):
                if lemma41_distance(h, w, r) == d and lemma41_admissible(m, h, w, r):
                    out.append(lemma41_member(m, h, w, r))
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
            raise ValueError("non-empty member list had no best element")
        if same_distance_gamma_order(best["n"], best["k"], n, k) <= 0:
            if best_beaten is None:
                raise ValueError(f"factory does not beat the first admissible m={m}")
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
    raise ValueError(f"no Lemma 4.1 crossing found up to m = {M_SEARCH_LIMIT}")


def compare_example38_all_m(n: int, k: int, d: int) -> dict[str, Any]:
    """Example 3.8 members of distance d with exact 1 <= w < r and 3r < m."""
    hits = [(r, w) for r in range(2, 40) for w in range(1, r) if binom_above(r + 1, w) == d]
    members = []
    for r, w in hits:
        m0 = 3 * r + 1
        seq = []
        for m in (m0, m0 + 1, m0 + 2):
            kk = sum(comb(m, i) for i in range(w + 1))
            seq.append({"m": m, "r": r, "w": w, "n": (1 << m) - kk, "k": kk, "d": d})
        if not (seq[0]["n"] * seq[1]["k"] < seq[1]["n"] * seq[0]["k"] and seq[1]["n"] * seq[2]["k"] < seq[2]["n"] * seq[1]["k"]):
            raise ValueError("Example 3.8 ratio is not strictly increasing in m")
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


def compute_phase12_comparisons(factory: dict[str, Any], snapshot_path: Path, gates_path: Path | None = None) -> dict[str, Any]:
    gates_path = gates_path or snapshot_path.parent / "uuv_d4_catalogue_gates.json"
    cat, tab, filter_record = pure_t_rows(snapshot_path, gates_path)
    n, k, d = int(factory["n"]), int(factory["k"]), int(factory["d"])
    glo, ghi = gamma_interval(n, k, d, terms=120)
    thresholds = [below_threshold(n, k, d, p, q) for p, q in THRESHOLDS]
    for t in thresholds:
        frac = Fraction(t["p"], t["q"])
        if t["holds"] != (ghi < frac) or t["holds"] != (not (glo >= frac)):
            raise ValueError("integer power test and rational enclosure disagree")
    entry: dict[str, Any] = {
        "name": factory["name"],
        "n": n,
        "k": k,
        "d": d,
        "scope_n_cap": None,
        "gamma_9dp": list(decimal_bounds(glo, ghi, 9)),
        "gamma_80dp": gamma_80dp(n, k, d),
        "dk_minus_n": d * k - n,
        "sublinear_n_lt_dk": n < d * k,
        "thresholds": thresholds,
        "published": compare_catalogue(n, k, d, cat, tab, None),
        "lab_certificates_same_d": [
            {**ref, "gamma_9dp": gamma_9dp(ref["n"], ref["k"], d), "gamma_80dp": gamma_80dp(ref["n"], ref["k"], d), **cross(n, k, ref)}
            for ref in LAB_REFS
            if ref["d"] == d
        ],
        "example38_all_m": compare_example38_all_m(n, k, d),
        "wills_lemma41_crossing": compare_wills_crossing(n, k, d),
    }
    return {
        "schema": "msd_phase12_comparisons_v1",
        "source": {
            "snapshot_file": "data/msd_triorthogonal/frontier_snapshot.json",
            "catalogue_commit": CATALOGUE_COMMIT,
            "catalogue_population": "live_catalog.pure_T rows of the snapshot that pass the pure-T filter",
            "catalogue_filter": filter_record,
            "catalogue_rows_total": len(cat),
            "paper_table": "arXiv:2610.06535v1 TABLE V (paper_2610_06535_table1.pure_T rows of the snapshot)",
            "paper_table_rows_total": len(tab),
            "wills_paper": "arXiv:2608.24000v1 Lemma 4.1 and Example 3.8 (1 <= w < r)",
            "comparison_functions": "scripts/msd_phase12_lemma41.py",
            "series_terms_for_80_digit_enclosures": SERIES_TERMS,
        },
        "factories": [entry],
    }


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    res = compute_phase12_comparisons(
        {"name": "L15_r6_hyper14_c86_s0_k9632", "n": 55904, "k": 9632, "d": 8},
        root / "data" / "msd_triorthogonal" / "frontier_snapshot.json",
    )
    print(json.dumps(res, indent=2))
