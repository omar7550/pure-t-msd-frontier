"""Exact integer and rational-enclosure comparisons of the Phase 13 pure-T factory ``[[121536, 9536, 16]]``.

Every same-distance verdict is an exact integer cross-multiplication ``n * k' < n' * k`` at distance 16,
every threshold verdict is an exact integer power inequality ``n^q < d^p * k^q``, and every cross-distance
verdict uses non-overlapping exact rational enclosures ``gamma_interval(n, k, d)`` (zero floating point,
zero ``assert`` statements so ``python3 -O`` enforces every invariant).

References compared:
  1. The pinned catalogue snapshot ``data/msd_triorthogonal/frontier_snapshot.json`` (catalogue commit
     ``7f738166``, pure-T filter via ``data/msd_triorthogonal/uuv_d4_catalogue_gates.json``) and TABLE V of
     arXiv:2610.06535v1 — exact ``d = 16`` and exact ``d >= 9`` true-distance populations, plus the combined
     ``d >= 9`` catalogue population evaluated strictly at its reported distance floors ``d_floor``
     (which give upper bounds on ``gamma(d_true)`` for lower-bound-only rows).
  2. Earlier lab high-distance certificate: Phase 10 ``[[990, 34, 10]]`` (and ``[[969, 55, 9]]``).
  3. A. Wills, arXiv:2608.24000v1, Lemma 4.1: every admissible ``(h, w, r)`` of distance 16 for ``m = 3, ...``
     up to the exact first crossing ``m``, plus published exact sub-1.00 Lemma 4.1 precedents at ``d >= 9``.
  4. A. Wills, arXiv:2608.24000v1, Example 3.8 with exact ``1 <= w < r`` (``3r < m``, ``d = C(r+1, >w)``),
     covered for ALL ``m`` via the exact upper bound ``r <= d - 2`` and exact Pascal monotonicity.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
import tempfile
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
M_SEARCH_LIMIT = 120
SERIES_TERMS = 1200

LAB_HIGH_D_REFS = [
    {"name": "Phase 10 [[990,34,10]]", "n": 990, "k": 34, "d": 10, "certificate": "data/msd_triorthogonal/phase10/qc-msd-990-34-10.json"},
    {"name": "Phase 10 [[969,55,9]]", "n": 969, "k": 55, "d": 9, "certificate": "data/msd_triorthogonal/phase10/qc-msd-969-55-9.json"},
]

# Exact rational thresholds p/q tested via n^q < d^p * k^q:
# 1.00 (1/1), 0.95 (19/20), 0.92 (23/25), and 0.918 (459/500).
THRESHOLDS = [(1, 1), (19, 20), (23, 25), (459, 500)]

# Published exact sub-1.00 Wills arXiv:2608.24000v1 Lemma 4.1 precedents at d >= 9
# (all at much larger finite blocklengths than Phase 13's n = 121,536).
WILLS_SUB1_PRECEDENTS_D_GE_9 = [
    (27, 8, 10, 11),
    (27, 5, 8, 10),
    (33, 11, 13, 14),
]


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


def strict_gamma_lt(n1: int, k1: int, d1: int, n2: int, k2: int, d2: int) -> bool:
    """Exact non-overlapping rational-interval check gamma(n1,k1,d1) < gamma(n2,k2,d2)."""
    if d1 == d2:
        return same_distance_gamma_order(n1, k1, n2, k2) < 0
    for terms in (80, 200, 500):
        lo1, hi1 = gamma_interval(n1, k1, d1, terms=terms)
        lo2, hi2 = gamma_interval(n2, k2, d2, terms=terms)
        if hi1 < lo2:
            return True
        if hi2 <= lo1:
            return False
    raise ValueError(f"could not separate gamma({n1},{k1},{d1}) and gamma({n2},{k2},{d2})")


def best_by_ratio(rows: list[dict[str, Any]]) -> dict[str, Any] | None:
    best = None
    for row in rows:
        if best is None or same_distance_gamma_order(int(row["n"]), int(row["k"]), int(best["n"]), int(best["k"])) < 0:
            best = row
    return best


def best_by_gamma(rows: list[dict[str, Any]]) -> dict[str, Any] | None:
    best = None
    for row in rows:
        if best is None or strict_gamma_lt(
            int(row["n"]), int(row["k"]), int(row["d"]), int(best["n"]), int(best["k"]), int(best["d"])
        ):
            best = row
    return best


def _ref_row(row: dict[str, Any], d: int | None = None, extra: tuple[str, ...] = ()) -> dict[str, Any]:
    dd = int(row["d"]) if d is None else d
    out: dict[str, Any] = {"n": int(row["n"]), "k": int(row["k"]), "d": dd, "gamma_9dp": gamma_9dp(int(row["n"]), int(row["k"]), dd)}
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


def compare_catalogue(n: int, k: int, d: int, cat: list[dict[str, Any]], tab: list[dict[str, Any]]) -> dict[str, Any]:
    c_d = [r for r in cat if int(r["d"]) == d and r.get("d_is_exact", False)]
    t_d = [r for r in tab if int(r["d"]) == d and not r.get("d_lower_bound_only", False)]
    out: dict[str, Any] = {}
    for tag, rows in (("catalogue", c_d), ("table_v", t_d)):
        best_any = best_by_ratio(rows)
        at_or_below = [r for r in rows if same_distance_gamma_order(int(r["n"]), int(r["k"]), n, k) <= 0]
        entry: dict[str, Any] = {
            "rows_exact_d_all_n": len(rows),
            "rows_at_or_below_factory_all_n": len(at_or_below),
            "rows_at_or_below_factory_all_n_list": [_ref_row(r, d, ("label",)) for r in at_or_below],
        }
        if best_any is not None:
            entry["best_all_n"] = {**_ref_row(best_any, d, ("label",)), **cross(n, k, best_any)}
        out[tag] = entry

    # Cross-distance comparisons across exact d >= 9 populations (true distance)
    cat_ge9_exact = [r for r in cat if int(r["d"]) >= 9 and r.get("d_is_exact", False)]
    cat_ge9_all = [r for r in cat if int(r["d"]) >= 9]
    tab_ge9_exact = [r for r in tab if int(r["d"]) >= 9 and not r.get("d_lower_bound_only", False)]
    for tag, rows in (
        ("catalogue_all_d_ge_9_exact", cat_ge9_exact),
        ("table_v_all_d_ge_9_exact", tab_ge9_exact),
    ):
        best_g = best_by_gamma(rows)
        sub1 = [r for r in rows if int(r["n"]) < int(r["d"]) * int(r["k"])]
        at_or_below_g = [r for r in rows if not strict_gamma_lt(n, k, d, int(r["n"]), int(r["k"]), int(r["d"]))]
        entry_g: dict[str, Any] = {
            "rows_total": len(rows),
            "rows_with_gamma_lt_1": len(sub1),
            "rows_with_gamma_at_or_below_factory": len(at_or_below_g),
        }
        if best_g is not None:
            entry_g["best_by_gamma"] = {
                **_ref_row(best_g, None, ("label", "d_is_exact")),
                "factory_strictly_lower_gamma": strict_gamma_lt(
                    n, k, d, int(best_g["n"]), int(best_g["k"]), int(best_g["d"])
                ),
            }
        out[tag] = entry_g

    # Combined d >= 9 catalogue population (exact + lower-bound-only rows with d_upper = null):
    # Because gamma(d) = ln(n/k)/ln(d) is strictly decreasing in d, evaluating at d_floor yields
    # an UPPER bound on each lower-bound-only row's true gamma(d_true).
    best_floor = best_by_gamma(cat_ge9_all)
    sub1_floor = [r for r in cat_ge9_all if int(r["n"]) < int(r["d"]) * int(r["k"])]
    at_or_below_floor = [
        r for r in cat_ge9_all if not strict_gamma_lt(n, k, d, int(r["n"]), int(r["k"]), int(r["d"]))
    ]
    entry_lb: dict[str, Any] = {
        "rows_total": len(cat_ge9_all),
        "rows_exact": len(cat_ge9_exact),
        "rows_lower_bound_only": len(cat_ge9_all) - len(cat_ge9_exact),
        "comparison_basis": "reported_distance_floor",
        "rows_with_reported_floor_gamma_lt_1": len(sub1_floor),
        "rows_with_reported_floor_gamma_at_or_below_factory": len(at_or_below_floor),
    }
    if best_floor is not None:
        bn, bk, bd = int(best_floor["n"]), int(best_floor["k"]), int(best_floor["d"])
        hyp_d = bd + 1
        while hyp_d < bn and not strict_gamma_lt(bn, bk, hyp_d, n, k, d):
            hyp_d += 1
        entry_lb["best_by_reported_floor_gamma"] = {
            "n": bn,
            "k": bk,
            "d_floor": bd,
            "reported_floor_gamma_9dp": gamma_9dp(bn, bk, bd),
            "label": best_floor["label"],
            "d_is_exact": bool(best_floor.get("d_is_exact", False)),
            "d_upper": best_floor.get("d_upper"),
            "factory_strictly_lower_than_reported_floor_gamma": strict_gamma_lt(n, k, d, bn, bk, bd),
            "hypothetical_true_d_to_beat_factory": hyp_d,
        }
    out["catalogue_all_d_ge_9_including_lb"] = entry_lb
    return out


def compute_wills_sub1_precedents(factory_n: int, factory_k: int, factory_d: int) -> list[dict[str, Any]]:
    """Verify published exact sub-1.00 Wills arXiv:2608.24000v1 Lemma 4.1 precedents at d >= 9."""
    out: list[dict[str, Any]] = []
    for m, h, w, r in WILLS_SUB1_PRECEDENTS_D_GE_9:
        if not lemma41_admissible(m, h, w, r):
            raise ValueError(f"Wills Lemma 4.1 tuple {(m, h, w, r)} is not admissible")
        mem = lemma41_member(m, h, w, r)
        wn, wk, wd = mem["n"], mem["k"], mem["d"]
        if wd < 9 or not (wn < wd * wk):
            raise ValueError(f"Wills Lemma 4.1 tuple {(m, h, w, r)} is not exact sub-1.00 at d >= 9")
        out.append(
            {
                **mem,
                "gamma_9dp": gamma_9dp(wn, wk, wd),
                "sublinear_n_lt_dk": wn < wd * wk,
                "length_ratio_floor": wn // factory_n,
                "factory_strictly_lower_gamma": strict_gamma_lt(factory_n, factory_k, factory_d, wn, wk, wd),
            }
        )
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
    """Example 3.8 members of distance d with exact 1 <= w < r and 3r < m, covering ALL m analytically.

    Analytic completeness (zero arbitrary cutoffs):
      1. Since 1 <= w < r implies w <= r - 1, binom_above(r + 1, w) >= C(r + 1, r) + C(r + 1, r + 1) = r + 2.
         Hence exact distance d = binom_above(r + 1, w) requires r <= d - 2.
      2. For fixed w >= 1 and every integer m >= 3r + 1 > w, k(m) = sum_{i=0}^w C(m, i) satisfies
         k(m + 1) = 2*k(m) - C(m, w) by Pascal's identity, so k(m + 1)/2^{m+1} = k(m)/2^m - C(m, w)/2^{m+1}
         < k(m)/2^m (equivalently Pr[Bin(m, 1/2) <= w] strictly decreases in m). Therefore
         n(m)/k(m) = 2^m/k(m) - 1 strictly increases for ALL m >= 3r + 1, attaining its unique minimum at m0 = 3r + 1.
    """
    r_max = d - 2
    hits = [(r, w) for r in range(2, r_max + 1) for w in range(1, r) if binom_above(r + 1, w) == d]
    members = []
    for r, w in hits:
        m0 = 3 * r + 1
        if not (1 <= w < r and m0 > w):
            raise ValueError("Example 3.8 analytic monotonicity preconditions violated")
        k0 = sum(comb(m0, i) for i in range(w + 1))
        k1 = sum(comb(m0 + 1, i) for i in range(w + 1))
        if k1 != 2 * k0 - comb(m0, w) or comb(m0, w) <= 0:
            raise ValueError("Pascal monotonicity identity failed for Example 3.8")
        members.append({"m": m0, "r": r, "w": w, "n": (1 << m0) - k0, "k": k0, "d": d})
    best = best_by_ratio(members)
    proof_fields = {
        "r_upper_bound_exact": r_max,
        "r_upper_bound_proof": "for 1 <= w < r, binom_above(r+1, w) >= C(r+1, r) + C(r+1, r+1) = r + 2, so exact d requires r <= d - 2",
        "all_m_monotonicity_proof": "for fixed w and every m >= 3r+1 > w, k(m)/2^m = Pr[Bin(m, 1/2) <= w] strictly decreases with m via k(m+1) = 2*k(m) - C(m, w), so n(m)/k(m) = 2^m/k(m) - 1 strictly increases for all m >= 3r+1",
    }
    if best is None:
        return {"distance": d, **proof_fields, "parameter_pairs_r_w": [], "members_exist": False}
    return {
        "distance": d,
        **proof_fields,
        "parameter_pairs_r_w": [list(p) for p in hits],
        "members_exist": True,
        "best_member_least_m": {**best, "gamma_9dp": gamma_9dp(best["n"], best["k"], d), **cross(n, k, best)},
    }


def compute_phase13_comparisons(factory: dict[str, Any], snapshot_path: Path, gates_path: Path | None = None) -> dict[str, Any]:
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
        "published": compare_catalogue(n, k, d, cat, tab),
        "lab_certificates_high_d": [
            {
                **ref,
                "gamma_9dp": gamma_9dp(ref["n"], ref["k"], ref["d"]),
                "factory_strictly_lower_gamma": strict_gamma_lt(n, k, d, ref["n"], ref["k"], ref["d"]),
            }
            for ref in LAB_HIGH_D_REFS
        ],
        "example38_all_m": compare_example38_all_m(n, k, d),
        "wills_lemma41_crossing": compare_wills_crossing(n, k, d),
        "wills_lemma41_sub1_precedents_d_ge_9": compute_wills_sub1_precedents(n, k, d),
    }
    return {
        "schema": "msd_phase13_comparisons_v1",
        "source": {
            "snapshot_file": "data/msd_triorthogonal/frontier_snapshot.json",
            "catalogue_commit": CATALOGUE_COMMIT,
            "catalogue_population": "live_catalog.pure_T rows of the snapshot that pass the pure-T filter",
            "catalogue_filter": filter_record,
            "catalogue_rows_total": len(cat),
            "paper_table": "arXiv:2610.06535v1 TABLE V (paper_2610_06535_table1.pure_T rows of the snapshot)",
            "paper_table_rows_total": len(tab),
            "wills_paper": "arXiv:2608.24000v1 Lemma 4.1 and Example 3.8 (1 <= w < r)",
            "comparison_functions": "scripts/msd_phase13_lemma41.py",
            "series_terms_for_80_digit_enclosures": SERIES_TERMS,
        },
        "factories": [entry],
    }


def _atomic_write_json(path: Path, obj: Any) -> None:
    payload = (json.dumps(obj, indent=2, allow_nan=False) + "\n").encode("utf-8")
    if b"\r" in payload:
        raise ValueError("CR byte in serialized JSON")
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
            fp.write(payload)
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


def main() -> None:
    ap = argparse.ArgumentParser()
    grp = ap.add_mutually_exclusive_group()
    grp.add_argument("--write", action="store_true")
    grp.add_argument("--check", action="store_true")
    args = ap.parse_args()
    root = Path(__file__).resolve().parent.parent
    out_path = root / "data" / "msd_triorthogonal" / "phase13" / "phase13_comparisons.json"
    res = compute_phase13_comparisons(
        {"name": "L16_r6_s4x4_s0_k9536", "n": 121536, "k": 9536, "d": 16},
        root / "data" / "msd_triorthogonal" / "frontier_snapshot.json",
    )
    if args.write:
        _atomic_write_json(out_path, res)
        print(f"OK: wrote {out_path.relative_to(root)}")
        return
    if args.check:
        if not out_path.exists() or out_path.is_symlink() or load_strict_json(out_path) != json.loads(json.dumps(res)):
            print("MISMATCH: phase13_comparisons.json does not match recomputed comparisons", file=sys.stderr)
            sys.exit(1)
        print("OK: data/msd_triorthogonal/phase13/phase13_comparisons.json matches")
        return
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
