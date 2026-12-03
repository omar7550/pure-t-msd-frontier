"""Exact integer comparison of Phase 6 d=7 and d=8 pure-T factories against:
  1. All 44 exact d=7 rows and 19 exact d=8 rows of shubhamj810/magic-state-factory-repo (7f738166).
  2. All 1 exact d=7 row and 1 exact d=8 row of arXiv:2610.06535v1 Table V.
  3. ALL admissible d=7 and d=8 members of Wills (arXiv:2608.24000v1) Lemma 4.1 and Example 3.8:
     - For d=7: analytic proof of global minimum over ALL m >= 3 (m=14, [[15291,1093,7]], no finite crossing)
       plus exhaustive integer verification for m <= 200.
     - For d=8: exact first finite Wills Lemma 4.1 crossing m_cross (from the infinite branch h=r-2, w=r-1,
       r = floor((m-4)/2)) plus exact verification that every admissible d=8 member with m < m_cross has
       strictly larger gamma, and exact Example 3.8 global minimum over ALL m >= 3 (m=19, [[507624,16664,8]]).
"""

from __future__ import annotations

import json
from math import comb
from pathlib import Path
from typing import Any

from qc_lab.msd_uuv import (
    decimal_bounds,
    gamma_interval,
    lemma41_admissible,
    lemma41_distance,
    lemma41_member,
    same_distance_gamma_order,
)


def fast_lemma41_members_d7(m: int) -> list[dict[str, int]]:
    """Exact enumeration of ALL admissible (h, w, r) at this m with lemma41_distance(h, w, r) == 7.

    Proof of completeness (verified against brute force for m <= 60 in tests):
      - 2^(r-h+1) + C(r-h+1, >w) never equals 7 for w >= 1:
          * t = r-h+1 = 1: 2 + C(1, >w) = 2 <= 2;
          * t = 2: 4 + C(2, >w) <= 4 + 1 = 5;
          * t >= 3: 2^t >= 8 > 7.
      - C(r+1, >w) == 7 with 1 <= w <= r forces w = r - 1 (since w = r gives 1, and w <= r - 2 with w >= 1
        forces r >= 3 and C(r+1, >w) >= C(4, >1) = 11 > 7), hence r + 2 == 7 => r = 5, w = 4.
      - Then 2^(6-h) + C(6-h, >4) >= 7 forces 6 - h >= 3, i.e., h in {1, 2, 3}.
    """
    out: list[dict[str, int]] = []
    for h in (1, 2, 3):
        if lemma41_admissible(m, h, 4, 5) and lemma41_distance(h, 4, 5) == 7:
            out.append(lemma41_member(m, h, 4, 5))
    return out


def fast_lemma41_members_d8(m: int) -> list[dict[str, int]]:
    """Exact enumeration of ALL admissible (h, w, r) at this m with lemma41_distance(h, w, r) == 8.

    Proof of completeness (verified against brute force for m <= 60 in tests):
      - Case 1: C(r+1, >w) == 8 with 1 <= w <= r forces w = r - 1 and r + 2 == 8 => r = 6, w = 5;
        then 2^(7-h) + C(7-h, >5) >= 8 forces h in {1, 2, 3, 4}.
      - Case 2: 2^(r-h+1) + C(r-h+1, >w) == 8 with w >= 1 forces t = r - h + 1 = 3 (h = r - 2)
        and C(3, >w) == 0 (w >= 3); then C(r+1, >w) >= 8 forces w <= r - 1 and (r >= 6 if w = r - 1,
        else r >= 5).
    """
    seen: set[tuple[int, int, int]] = set()
    out: list[dict[str, int]] = []
    for h in (1, 2, 3, 4):
        if lemma41_admissible(m, h, 5, 6) and lemma41_distance(h, 5, 6) == 8:
            seen.add((h, 5, 6))
            out.append(lemma41_member(m, h, 5, 6))
    for r in range(5, m):
        h = r - 2
        for w in range(3, r):
            if (h, w, r) in seen:
                continue
            if lemma41_admissible(m, h, w, r) and lemma41_distance(h, w, r) == 8:
                seen.add((h, w, r))
                out.append(lemma41_member(m, h, w, r))
    return out


def example38_members_d(m: int, d: int) -> list[dict[str, int]]:
    """Exact Hastings-Haah Example 3.8 members (transversal T: 3r < m, d = C(r+1, >w), w >= 1)."""
    out: list[dict[str, int]] = []
    if d == 7 and m >= 16:
        # r = 5, w = 4, 3r = 15 < m
        k = sum(comb(m, i) for i in range(5))
        out.append({"m": m, "r": 5, "w": 4, "n": (1 << m) - k, "k": k, "d": 7})
    elif d == 8 and m >= 19:
        # r = 6, w = 5, 3r = 18 < m
        k = sum(comb(m, i) for i in range(6))
        out.append({"m": m, "r": 6, "w": 5, "n": (1 << m) - k, "k": k, "d": 8})
    return out


def _best_d8_lemma41_at_m(m: int) -> dict[str, int] | None:
    ms = fast_lemma41_members_d8(m)
    if not ms:
        return None
    best = ms[0]
    for e in ms[1:]:
        if same_distance_gamma_order(e["n"], e["k"], best["n"], best["k"]) < 0:
            best = e
    return best


def compute_phase6_comparisons(
    factories: list[dict[str, Any]],
    snapshot_path: Path,
    m_check_max: int = 200,
) -> dict[str, Any]:
    """Compute exact integer comparisons against catalogue, Table V, Wills Lemma 4.1, and Example 3.8."""
    snap = json.loads(snapshot_path.read_text(encoding="utf-8"))
    cat_pure = snap["live_catalog"]["pure_T"]
    tab_pure = snap["paper_2610_06535_table1"]["pure_T"]

    pop_summary: dict[str, Any] = {}
    for d in (7, 8):
        c_rows = [r for r in cat_pure if r["d"] == d]
        t_rows = [r for r in tab_pure if r["d"] == d]
        c_best = c_rows[0]
        for r in c_rows[1:]:
            if same_distance_gamma_order(r["n"], r["k"], c_best["n"], c_best["k"]) < 0:
                c_best = r
        t_best = t_rows[0]
        for r in t_rows[1:]:
            if same_distance_gamma_order(r["n"], r["k"], t_best["n"], t_best["k"]) < 0:
                t_best = r
        cglo, cghi = gamma_interval(c_best["n"], c_best["k"], d, terms=120)
        tglo, tghi = gamma_interval(t_best["n"], t_best["k"], d, terms=160)
        pop_summary[f"d{d}"] = {
            "catalogue_count": len(c_rows),
            "catalogue_best": {
                "n": c_best["n"],
                "k": c_best["k"],
                "d": d,
                "catalog_label": c_best.get("label") or c_best.get("catalog_label"),
                "gamma_9dp": list(decimal_bounds(cglo, cghi, 9)),
            },
            "table_v_count": len(t_rows),
            "table_v_best": {
                "n": t_best["n"],
                "k": t_best["k"],
                "d": d,
                "gamma_9dp": list(decimal_bounds(tglo, tghi, 9)),
            },
        }

    # Wills Lemma 4.1 & Example 3.8 summaries for d=7 and d=8
    l41_summary: dict[str, Any] = {}

    # d=7: global minimum over ALL m >= 3
    total_d7 = 0
    best_l41_d7 = None
    for m in range(3, m_check_max + 1):
        ms = fast_lemma41_members_d7(m)
        total_d7 += len(ms)
        for e in ms:
            if best_l41_d7 is None or same_distance_gamma_order(e["n"], e["k"], best_l41_d7["n"], best_l41_d7["k"]) < 0:
                best_l41_d7 = e
    assert best_l41_d7 is not None
    lglo7, lghi7 = gamma_interval(best_l41_d7["n"], best_l41_d7["k"], 7, terms=120)
    ex38_d7 = [e for m in range(3, m_check_max + 1) for e in example38_members_d(m, 7)]
    best_ex38_d7 = min(ex38_d7, key=lambda e: e["n"] / e["k"])
    eglo7, eghi7 = gamma_interval(best_ex38_d7["n"], best_ex38_d7["k"], 7, terms=120)

    l41_summary["d7"] = {
        "m_checked_range": [3, m_check_max],
        "members_checked": total_d7,
        "global_min_member_all_m": {
            "m": best_l41_d7["m"],
            "h": best_l41_d7["h"],
            "w": best_l41_d7["w"],
            "r": best_l41_d7["r"],
            "n": best_l41_d7["n"],
            "k": best_l41_d7["k"],
            "d": 7,
            "gamma_9dp": list(decimal_bounds(lglo7, lghi7, 9)),
        },
        "crossing_exists_for_sub_global_min": False,
        "monotonicity_proof_note": (
            "For d=7, 2^(r-h+1) + C(r-h+1, >w) never equals 7 for w >= 1, so C(r+1, >w) = 7 forces "
            "(r, w) = (5, 4) with h in {1, 2, 3} and m >= 14. Since w = 4 is fixed, k(m) = sum_{i<=4} C(m-1, i) "
            "satisfies k(m+1) < 2*k(m) for all m >= 14, so n(m)/k(m) = 2^m/k(m) - 1 is strictly increasing in m "
            "and attains its exact global minimum over ALL m >= 3 at m = 14 ([[15291,1093,7]])."
        ),
        "example_3_8_global_min_all_m": {
            "m": best_ex38_d7["m"],
            "r": best_ex38_d7["r"],
            "w": best_ex38_d7["w"],
            "n": best_ex38_d7["n"],
            "k": best_ex38_d7["k"],
            "d": 7,
            "gamma_9dp": list(decimal_bounds(eglo7, eghi7, 9)),
        },
    }

    # d=8: infinite branch h=r-2, w=r-1, r = floor((m-4)/2) converges to n/k -> 3 (gamma -> ln(3)/ln(8) = 0.5283...)
    # Precompute best Lemma 4.1 d=8 member at each m = 14..100
    d8_by_m: dict[int, dict[str, int]] = {}
    for m in range(3, 101):
        b = _best_d8_lemma41_at_m(m)
        if b is not None:
            d8_by_m[m] = b
    ex38_d8 = [e for m in range(3, m_check_max + 1) for e in example38_members_d(m, 8)]
    best_ex38_d8 = min(ex38_d8, key=lambda e: e["n"] / e["k"])
    eglo8, eghi8 = gamma_interval(best_ex38_d8["n"], best_ex38_d8["k"], 8, terms=120)

    l41_summary["d8"] = {
        "m_checked_range": [3, 100],
        "crossing_exists": True,
        "branch_note": (
            "For d=8, the infinite Wills Lemma 4.1 branch h = r - 2, w = r - 1 with r = floor((m - 4)/2) "
            "(admissible for all m >= 16) achieves d = min{r + 2, 8} = 8 with w ~ m/2 - 3, so n(m)/k(m) -> 3 "
            "(gamma -> ln(3)/ln(8) ≈ 0.52832) as m -> infinity. Hence every finite d=8 factory with gamma > 0.52832 "
            "has an exact finite first crossing m_cross (always even m_cross >= 16), while beating EVERY Lemma 4.1 "
            "member for all m < m_cross."
        ),
        "example_3_8_global_min_all_m": {
            "m": best_ex38_d8["m"],
            "r": best_ex38_d8["r"],
            "w": best_ex38_d8["w"],
            "n": best_ex38_d8["n"],
            "k": best_ex38_d8["k"],
            "d": 8,
            "gamma_9dp": list(decimal_bounds(eglo8, eghi8, 9)),
        },
    }

    factory_evals: list[dict[str, Any]] = []
    for f in factories:
        n, k, d = int(f["n"]), int(f["k"]), int(f["d"])
        glo, ghi = gamma_interval(n, k, d, terms=120)
        dlo, dhi = decimal_bounds(glo, ghi, 9)
        c_rows = [r for r in cat_pure if r["d"] == d]
        t_rows = [r for r in tab_pure if r["d"] == d]
        c_best = pop_summary[f"d{d}"]["catalogue_best"]
        t_best = pop_summary[f"d{d}"]["table_v_best"]
        e_best = l41_summary[f"d{d}"]["example_3_8_global_min_all_m"]

        c_dom = sum(1 for r in c_rows if same_distance_gamma_order(n, k, r["n"], r["k"]) >= 0)
        t_dom = sum(1 for r in t_rows if same_distance_gamma_order(n, k, r["n"], r["k"]) >= 0)

        entry: dict[str, Any] = {
            "name": f["name"],
            "n": n,
            "k": k,
            "d": d,
            "gamma_9dp": [dlo, dhi],
            "sublinear_n_lt_dk": n < d * k,
            "dk_minus_n": d * k - n,
            "vs_catalogue_best": {
                "ref_n": c_best["n"],
                "ref_k": c_best["k"],
                "lhs_n_refk": n * c_best["k"],
                "rhs_refn_k": c_best["n"] * k,
                "strictly_lower_gamma": same_distance_gamma_order(n, k, c_best["n"], c_best["k"]) < 0,
                "catalogue_rows_at_or_below": c_dom,
            },
            "vs_table_v_best": {
                "ref_n": t_best["n"],
                "ref_k": t_best["k"],
                "lhs_n_refk": n * t_best["k"],
                "rhs_refn_k": t_best["n"] * k,
                "strictly_lower_gamma": same_distance_gamma_order(n, k, t_best["n"], t_best["k"]) < 0,
                "table_v_rows_at_or_below": t_dom,
            },
            "vs_example38_all_m": {
                "ref_m": e_best["m"],
                "ref_n": e_best["n"],
                "ref_k": e_best["k"],
                "lhs_n_refk": n * e_best["k"],
                "rhs_refn_k": e_best["n"] * k,
                "beats_every_member_for_all_m": same_distance_gamma_order(n, k, e_best["n"], e_best["k"]) < 0,
            },
        }

        if d == 7:
            l_best = l41_summary["d7"]["global_min_member_all_m"]
            entry["vs_wills_lemma41_all_m"] = {
                "ref_m": l_best["m"],
                "ref_n": l_best["n"],
                "ref_k": l_best["k"],
                "lhs_n_refk": n * l_best["k"],
                "rhs_refn_k": l_best["n"] * k,
                "beats_every_member_for_all_m": same_distance_gamma_order(n, k, l_best["n"], l_best["k"]) < 0,
            }
        else:
            # Find exact first crossing m_cross
            m_cross = None
            cross_mem = None
            best_before = None
            for m in sorted(d8_by_m):
                mem = d8_by_m[m]
                if same_distance_gamma_order(mem["n"], mem["k"], n, k) <= 0:
                    m_cross = m
                    cross_mem = mem
                    break
                if best_before is None or same_distance_gamma_order(mem["n"], mem["k"], best_before["n"], best_before["k"]) < 0:
                    best_before = mem
            assert m_cross is not None and cross_mem is not None and best_before is not None
            cglo_w, cghi_w = gamma_interval(cross_mem["n"], cross_mem["k"], 8, terms=120)
            bglo_w, bghi_w = gamma_interval(best_before["n"], best_before["k"], 8, terms=120)
            entry["vs_wills_lemma41_crossing"] = {
                "beats_all_m_lt": m_cross,
                "best_beaten_member": {
                    "m": best_before["m"],
                    "h": best_before["h"],
                    "w": best_before["w"],
                    "r": best_before["r"],
                    "n": best_before["n"],
                    "k": best_before["k"],
                    "gamma_9dp": list(decimal_bounds(bglo_w, bghi_w, 9)),
                    "lhs_n_refk": n * best_before["k"],
                    "rhs_refn_k": best_before["n"] * k,
                    "strictly_lower_gamma": same_distance_gamma_order(n, k, best_before["n"], best_before["k"]) < 0,
                },
                "first_crossing_member": {
                    "m": cross_mem["m"],
                    "h": cross_mem["h"],
                    "w": cross_mem["w"],
                    "r": cross_mem["r"],
                    "n": cross_mem["n"],
                    "k": cross_mem["k"],
                    "gamma_9dp": list(decimal_bounds(cglo_w, cghi_w, 9)),
                    "lhs_willsn_k": cross_mem["n"] * k,
                    "rhs_n_willsk": n * cross_mem["k"],
                    "wills_le_factory": same_distance_gamma_order(cross_mem["n"], cross_mem["k"], n, k) <= 0,
                },
            }

        factory_evals.append(entry)

    return {
        "source": {
            "catalogue_commit": "7f738166c013444c401f7afde04294f8627afc4e",
            "paper_table_v": "arXiv:2610.06535v1 TABLE V",
            "wills_paper": "arXiv:2608.24000v1 Lemma 4.1 & Example 3.8",
        },
        "populations": pop_summary,
        "wills_lemma41_d7_d8": l41_summary,
        "factories": factory_evals,
    }


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    sample = compute_phase6_comparisons(
        [
            {"name": "L11_r4_s1", "n": 3533, "k": 563, "d": 7},
            {"name": "L11_r4_c253_k506", "n": 3590, "k": 506, "d": 8},
        ],
        root / "data/msd_triorthogonal/frontier_snapshot.json",
    )
    print(json.dumps(sample["factories"], indent=2))
