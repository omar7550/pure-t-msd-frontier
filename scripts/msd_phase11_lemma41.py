"""Exact integer comparisons of the Phase 11 pure-T factory ``[[14042, 2342, 8]]`` with published factories.

All comparison helpers are imported from ``scripts/msd_phase8_lemma41.py`` and ``scripts/msd_phase9_lemma41.py``.
Every verdict is an exact integer cross-multiplication ``n * k' < n' * k`` at distance 8 or an exact integer
power inequality ``n^q < d^p * k^q`` (zero floating point).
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
from msd_phase9_lemma41 import SERIES_TERMS, below_threshold, gamma_80dp  # noqa: E402

LAB_REFS = [
    {"name": "Phase 9 [[14055,2329,8]]", "n": 14055, "k": 2329, "d": 8, "certificate": "data/msd_triorthogonal/phase9/qc-msd-14055-2329-8.json"},
    {"name": "Phase 8 [[14094,2290,8]]", "n": 14094, "k": 2290, "d": 8, "certificate": "data/msd_triorthogonal/phase8/qc-msd-14094-2290-8.json"},
    {"name": "Phase 7 [[3544,552,8]]", "n": 3544, "k": 552, "d": 8, "certificate": "data/msd_triorthogonal/phase7/qc-msd-3544-552-8.json"},
    {"name": "Phase 6 [[3589,507,8]]", "n": 3589, "k": 507, "d": 8, "certificate": "data/msd_triorthogonal/phase6/qc-msd-3589-507-8.json"},
]

# Exact rational thresholds p/q tested via n^q < d^p * k^q:
# 0.87, 0.865, 0.862, and 603/700 (~0.861429).
THRESHOLDS = [(87, 100), (173, 200), (431, 500), (603, 700)]


def compute_phase11_comparisons(factory: dict[str, Any], snapshot_path: Path, gates_path: Path | None = None) -> dict[str, Any]:
    gates_path = gates_path or snapshot_path.parent / "uuv_d4_catalogue_gates.json"
    cat, tab, filter_record = pure_t_rows(snapshot_path, gates_path)
    n, k, d = int(factory["n"]), int(factory["k"]), int(factory["d"])
    glo, ghi = gamma_interval(n, k, d, terms=120)
    thresholds = [below_threshold(n, k, d, p, q) for p, q in THRESHOLDS]
    for t in thresholds:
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
            {**ref, "gamma_9dp": gamma_9dp(ref["n"], ref["k"], d), "gamma_80dp": gamma_80dp(ref["n"], ref["k"], d), **cross(n, k, ref)}
            for ref in LAB_REFS
            if ref["d"] == d
        ],
        "example38_all_m": compare_example38_all_m(n, k, d),
        "wills_lemma41_crossing": compare_wills_crossing(n, k, d),
    }
    return {
        "schema": "msd_phase11_comparisons_v1",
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
    res = compute_phase11_comparisons(
        {"name": "L13_r5_hyper12_c156_s0_k2342", "n": 14042, "k": 2342, "d": 8},
        root / "data" / "msd_triorthogonal" / "frontier_snapshot.json",
    )
    print(json.dumps(res, indent=2))
