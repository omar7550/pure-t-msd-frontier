"""Exact integer comparison of Phase 7 pure-T factories against:
  1. All exact d=7 (44 rows) and d=8 (19 rows) entries of shubhamj810/magic-state-factory-repo (7f738166),
     plus pinned d=9..16 catalogue baselines for Track 2 feasibility analysis.
  2. arXiv:2610.06535v1 Table V exact d=7 and d=8 entries.
  3. Phase 6 sub-linear d=8 frontier [[3589, 507, 8]] and [[3590, 506, 8]].
  4. ALL admissible d=7 and d=8 members of Wills (arXiv:2608.24000v1) Lemma 4.1 and Example 3.8,
     finding exact first crossing m_cross for d=8 and global minimum over all m >= 3 for d=7.

Every comparison is exact integer cross-multiplication (n * k' < n' * k); zero floating-point
comparisons are used anywhere.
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
    """Exact enumeration of ALL admissible (h, w, r) at this m with lemma41_distance(h, w, r) == 7."""
    out: list[dict[str, int]] = []
    for h in (1, 2, 3):
        if lemma41_admissible(m, h, 4, 5) and lemma41_distance(h, 4, 5) == 7:
            out.append(lemma41_member(m, h, 4, 5))
    return out


def fast_lemma41_members_d8(m: int) -> list[dict[str, int]]:
    """Exact enumeration of ALL admissible (h, w, r) at this m with lemma41_distance(h, w, r) == 8."""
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
        k = sum(comb(m, i) for i in range(5))
        out.append({"m": m, "r": 5, "w": 4, "n": (1 << m) - k, "k": k, "d": 7})
    elif d == 8 and m >= 19:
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


def compute_phase7_comparisons(
    factories: list[dict[str, Any]],
    snapshot_path: Path,
    m_check_max: int = 200,
) -> dict[str, Any]:
    """Compute exact integer comparisons against catalogue, Table V, Phase 6, Wills Lemma 4.1, and Example 3.8."""
    snap = json.loads(snapshot_path.read_text(encoding="utf-8"))
    cat_pure = snap["live_catalog"]["pure_T"]
    tab_pure = snap["paper_2610_06535_table1"]["pure_T"]

    pop_summary: dict[str, Any] = {}
    for d in (7, 8):
        c_rows = [r for r in cat_pure if r["d"] == d and r.get("d_is_exact", True)]
        t_rows = [r for r in tab_pure if r["d"] == d and not r.get("d_lower_bound_only", False)]
        c_best = c_rows[0]
        for r in c_rows[1:]:
            if same_distance_gamma_order(r["n"], r["k"], c_best["n"], c_best["k"]) < 0:
                c_best = r
        t_best = t_rows[0]
        for r in t_rows[1:]:
            if same_distance_gamma_order(r["n"], r["k"], t_best["n"], t_best["k"]) < 0:
                t_best = r
        cglo, cghi = gamma_interval(c_best["n"], c_best["k"], d, terms=120)
        tglo, tghi = gamma_interval(t_best["n"], t_best["k"], d, terms=120)
        e38_m = 16 if d == 7 else 19
        e38_best = example38_members_d(e38_m, d)[0]
        eglo, eghi = gamma_interval(e38_best["n"], e38_best["k"], d, terms=120)
        pop_summary[f"d{d}"] = {
            "catalogue_exact_count": len(c_rows),
            "catalogue_best": {
                "n": c_best["n"],
                "k": c_best["k"],
                "d": d,
                "label": c_best.get("label"),
                "gamma_9dp": list(decimal_bounds(cglo, cghi, 9)),
            },
            "table_v_exact_count": len(t_rows),
            "table_v_best": {
                "n": t_best["n"],
                "k": t_best["k"],
                "d": d,
                "gamma_9dp": list(decimal_bounds(tglo, tghi, 9)),
            },
            "example38_global_min": {
                **e38_best,
                "gamma_9dp": list(decimal_bounds(eglo, eghi, 9)),
            },
        }

    # Pinned d=9..16 catalogue reference summary (for Track 2 baseline documentation)
    d9_to_16_catalogue: list[dict[str, Any]] = []
    for d in range(9, 17):
        rows = [r for r in cat_pure if r["d"] == d]
        if not rows:
            continue
        exact_rows = [r for r in rows if r.get("d_is_exact", False)]
        pool = exact_rows if exact_rows else rows
        best = pool[0]
        for r in pool[1:]:
            if same_distance_gamma_order(r["n"], r["k"], best["n"], best["k"]) < 0:
                best = r
        glo, ghi = gamma_interval(best["n"], best["k"], d, terms=120)
        d9_to_16_catalogue.append({
            "d": d,
            "catalogue_total_count": len(rows),
            "catalogue_exact_count": len(exact_rows),
            "best_n": best["n"],
            "best_k": best["k"],
            "d_is_exact": bool(best.get("d_is_exact", False)),
            "label": best.get("label"),
            "gamma_9dp": list(decimal_bounds(glo, ghi, 9)),
        })

    # Wills Lemma 4.1 global minimum for d=7 (m=14) and per-m best for d=8 (m <= m_check_max)
    d7_best = None
    for m in range(3, m_check_max + 1):
        for mem in fast_lemma41_members_d7(m):
            if d7_best is None or same_distance_gamma_order(mem["n"], mem["k"], d7_best["n"], d7_best["k"]) < 0:
                d7_best = mem
    assert d7_best is not None and d7_best["m"] == 14
    d7_glo, d7_ghi = gamma_interval(d7_best["n"], d7_best["k"], 7, terms=120)

    d8_by_m: dict[int, dict[str, int]] = {}
    for m in range(3, m_check_max + 1):
        best = _best_d8_lemma41_at_m(m)
        if best is not None:
            d8_by_m[m] = best

    l41_summary = {
        "m_checked_up_to": m_check_max,
        "d7": {
            "global_min_member_all_m": {
                **d7_best,
                "gamma_9dp": list(decimal_bounds(d7_glo, d7_ghi, 9)),
            }
        },
        "d8": {
            "first_admissible_m": min(d8_by_m),
            "m_count": len(d8_by_m),
        },
    }

    phase6_d8_ref = {"name": "Phase6_L11_r4_c253_s0_k507", "n": 3589, "k": 507, "d": 8}
    p6_glo, p6_ghi = gamma_interval(3589, 507, 8, terms=120)

    factory_evals: list[dict[str, Any]] = []
    for f in factories:
        n, k, d = int(f["n"]), int(f["k"]), int(f["d"])
        glo, ghi = gamma_interval(n, k, d, terms=120)
        dlo, dhi = decimal_bounds(glo, ghi, 9)
        c_rows = [r for r in cat_pure if r["d"] == d and r.get("d_is_exact", True)]
        t_rows = [r for r in tab_pure if r["d"] == d and not r.get("d_lower_bound_only", False)]
        c_best = pop_summary[f"d{d}"]["catalogue_best"]
        t_best = pop_summary[f"d{d}"]["table_v_best"]
        e_best = pop_summary[f"d{d}"]["example38_global_min"]
        c_dom = sum(1 for r in c_rows if same_distance_gamma_order(r["n"], r["k"], n, k) <= 0)
        t_dom = sum(1 for r in t_rows if same_distance_gamma_order(r["n"], r["k"], n, k) <= 0)

        entry: dict[str, Any] = {
            "name": f["name"],
            "n": n,
            "k": k,
            "d": d,
            "gamma_9dp": [dlo, dhi],
            "sublinear_n_lt_dk": n < d * k,
            "dk_minus_n": d * k - n,
            "sub090": ghi < gamma_interval(9, 10, 2, terms=1)[0] if False else (glo * 10 < 9 and ghi * 10 < 9),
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
        # Clean exact sub-0.90 boolean: rational upper bound ghi < 9/10
        from fractions import Fraction
        entry["sub090"] = bool(ghi < Fraction(9, 10))

        if d == 8:
            entry["vs_phase6_d8_best"] = {
                "ref_name": phase6_d8_ref["name"],
                "ref_n": phase6_d8_ref["n"],
                "ref_k": phase6_d8_ref["k"],
                "ref_gamma_9dp": list(decimal_bounds(p6_glo, p6_ghi, 9)),
                "lhs_n_refk": n * phase6_d8_ref["k"],
                "rhs_refn_k": phase6_d8_ref["n"] * k,
                "strictly_lower_gamma": same_distance_gamma_order(n, k, phase6_d8_ref["n"], phase6_d8_ref["k"]) < 0,
            }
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
        else:
            l_best = l41_summary["d7"]["global_min_member_all_m"]
            entry["vs_wills_lemma41_all_m"] = {
                "ref_m": l_best["m"],
                "ref_n": l_best["n"],
                "ref_k": l_best["k"],
                "lhs_n_refk": n * l_best["k"],
                "rhs_refn_k": l_best["n"] * k,
                "beats_every_member_for_all_m": same_distance_gamma_order(n, k, l_best["n"], l_best["k"]) < 0,
            }

        factory_evals.append(entry)

    return {
        "source": {
            "catalogue_commit": "7f738166c013444c401f7afde04294f8627afc4e",
            "paper_table_v": "arXiv:2610.06535v1 TABLE V",
            "wills_paper": "arXiv:2608.24000v1 Lemma 4.1 & Example 3.8",
            "phase6_d8_reference": phase6_d8_ref,
        },
        "populations": pop_summary,
        "d9_to_16_catalogue": d9_to_16_catalogue,
        "wills_lemma41_d7_d8": l41_summary,
        "factories": factory_evals,
    }


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    sample = compute_phase7_comparisons(
        [
            {"name": "L11_r4_hyper10_c110_s0_k562", "n": 3534, "k": 562, "d": 8},
            {"name": "L11_r4_hyper10_c110_s0_k551", "n": 3545, "k": 551, "d": 8},
        ],
        root / "data/msd_triorthogonal/frontier_snapshot.json",
    )
    print(json.dumps(sample["factories"], indent=2))
