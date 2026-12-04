"""Exact integer comparisons of the Phase 9 pure-T factory ``[[14055, 2329, 8]]`` with published factories.

The comparison functions are those of ``scripts/msd_phase8_lemma41.py`` (imported, not copied); this module
supplies the Phase 9 reference list and the exponent thresholds.  References compared (every verdict is an
integer cross-multiplication n * k' versus n' * k at the common distance 8, or an integer power comparison;
no floating point is used):

  1. The rows of the pinned catalogue snapshot ``data/msd_triorthogonal/frontier_snapshot.json``
     (``live_catalog.pure_T``, catalogue commit 7f738166) that pass the pure-T filter
     ``gate_family == 'T' and gate == '0+1+...+(k-1)'``, and the rows of the pinned paper table
     (``paper_2610_06535_table1.pure_T``, arXiv:2610.06535v1 TABLE V).
  2. The lab's own earlier distance-8 certificates: Phase 8 ``[[14094, 2290, 8]]``, Phase 7
     ``[[3544, 552, 8]]`` and Phase 6 ``[[3589, 507, 8]]``.
  3. A. Wills, arXiv:2608.24000v1, Lemma 4.1: every admissible member (h, w, r) of distance 8 at every m up
     to the first m at which some member has an exponent at or below the factory's (the crossing).
  4. The Example 3.8 family of the same paper in the parametrisation of ``scripts/msd_phase7_lemma41.py``.

Thresholds: gamma < p/q for the factory [[n, k, d]] is the integer statement n^q < d^p * k^q.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

from qc_lab.msd_uuv import decimal_bounds, gamma_interval

sys.path.insert(0, str(Path(__file__).resolve().parent))
from msd_phase8_lemma41 import (  # noqa: E402
    CATALOGUE_COMMIT,
    compare_catalogue,
    compare_example38_all_m,
    compare_wills_crossing,
    cross,
    gamma_9dp,
    pure_t_rows,
)

# Terms of the atanh series behind the rational enclosures.  The remainders after 600 terms are below
# 0.61^600 for ln 8 and 0.52^600 for ln(n / k), far below 10^-80.
SERIES_TERMS = 600

LAB_REFS = [
    {"name": "Phase 8 [[14094,2290,8]]", "n": 14094, "k": 2290, "d": 8, "certificate": "data/msd_triorthogonal/phase8/qc-msd-14094-2290-8.json"},
    {"name": "Phase 7 [[3544,552,8]]", "n": 3544, "k": 552, "d": 8, "certificate": "data/msd_triorthogonal/phase7/qc-msd-3544-552-8.json"},
    {"name": "Phase 6 [[3589,507,8]]", "n": 3589, "k": 507, "d": 8, "certificate": "data/msd_triorthogonal/phase6/qc-msd-3589-507-8.json"},
]

# Exponent thresholds p/q tested on the factory.
THRESHOLDS = [(87, 100), (217, 250), (173, 200)]


def gamma_80dp(n: int, k: int, d: int) -> list[str]:
    """Outward-rounded 80-digit decimal enclosure of ln(n/k) / ln(d); the two strings differ by one unit in the last place."""
    lo, hi = gamma_interval(n, k, d, terms=SERIES_TERMS)
    a, b = decimal_bounds(lo, hi, 80)
    if int(b.replace(".", "")) - int(a.replace(".", "")) != 1:
        raise RuntimeError("the rational enclosure is wider than one unit of the 80th decimal place")
    return [a, b]


def below_threshold(n: int, k: int, d: int, p: int, q: int) -> dict[str, Any]:
    """Exact test gamma < p/q, i.e. (n/k)^q < d^p, i.e. n^q < d^p * k^q."""
    lhs, rhs = n**q, d**p * k**q
    return {"p": p, "q": q, "threshold": f"{p}/{q}", "statement": f"n^{q} < d^{p} * k^{q}", "lhs_decimal_digits": len(str(lhs)), "rhs_decimal_digits": len(str(rhs)), "holds": lhs < rhs}


def compute_phase9_comparisons(factory: dict[str, Any], snapshot_path: Path, gates_path: Path | None = None) -> dict[str, Any]:
    gates_path = gates_path or snapshot_path.parent / "uuv_d4_catalogue_gates.json"
    cat, tab, filter_record = pure_t_rows(snapshot_path, gates_path)
    n, k, d = int(factory["n"]), int(factory["k"]), int(factory["d"])
    glo, ghi = gamma_interval(n, k, d, terms=120)
    thresholds = [below_threshold(n, k, d, p, q) for p, q in THRESHOLDS]
    for t in thresholds:  # the rational enclosure must give the same verdicts as the integer power tests
        if t["holds"] != (ghi < Fraction(t["p"], t["q"])) or t["holds"] != (not glo >= Fraction(t["p"], t["q"])):
            raise RuntimeError("integer power test and rational enclosure disagree")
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
            {**ref, "gamma_9dp": gamma_9dp(ref["n"], ref["k"], d), "gamma_80dp": gamma_80dp(ref["n"], ref["k"], d), **cross(n, k, ref)} for ref in LAB_REFS if ref["d"] == d
        ],
        "example38_all_m": compare_example38_all_m(n, k, d),
        "wills_lemma41_crossing": compare_wills_crossing(n, k, d),
    }
    return {
        "schema": "msd_phase9_comparisons_v1",
        "source": {
            "snapshot_file": "data/msd_triorthogonal/frontier_snapshot.json",
            "catalogue_commit": CATALOGUE_COMMIT,
            "catalogue_population": "live_catalog.pure_T rows of the snapshot that pass the pure-T filter",
            "catalogue_filter": filter_record,
            "catalogue_rows_total": len(cat),
            "paper_table": "arXiv:2610.06535v1 TABLE V (paper_2610_06535_table1.pure_T rows of the snapshot)",
            "paper_table_rows_total": len(tab),
            "wills_paper": "arXiv:2608.24000v1 Lemma 4.1 and Example 3.8",
            "comparison_functions": "scripts/msd_phase8_lemma41.py",
            "series_terms_for_80_digit_enclosures": SERIES_TERMS,
        },
        "factories": [entry],
    }


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    res = compute_phase9_comparisons(
        {"name": "L13_r5_hyper12_c156_s0_k2329", "n": 14055, "k": 2329, "d": 8},
        root / "data" / "msd_triorthogonal" / "frontier_snapshot.json",
    )
    print(json.dumps(res, indent=2))
