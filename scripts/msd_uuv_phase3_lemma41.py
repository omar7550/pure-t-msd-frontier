"""Exact integer Wills (arXiv:2608.24000v1) Lemma 4.1 crossing calculator for Phase 3.

Computes, with exact Python integer arithmetic only:
  1. For each certified Phase 3 factory [[n, k, 4]]:
     - Exact sub-linearity integer test: n < 4 * k  (<=> gamma = ln(n/k)/ln(4) < 1).
     - Exact crossing in the one-parameter family m = 2r + 3, h = w = r - 1.
     - Exact crossing over ALL admissible (h, w, r) with d = 4 of Lemma 4.1 across every m >= 3
       (checking every admissible triple, proving the exact maximum m_max such that every
       distance-4 member of Lemma 4.1 with m <= m_max has strictly larger gamma).
  2. Exact comparison against Example 3.8 (Hastings-Haah) distance-4 members.
"""

from __future__ import annotations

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


def fast_lemma41_d4_members(m: int) -> list[dict[str, int]]:
    """Exact enumeration of ALL admissible (h, w, r) at this m with lemma41_distance(h, w, r) == 4.

    Mathematical equivalence (verified against brute-force in tests):
      - If h == r, 2^(r-h+1) + C(1, >w) = 2 < 4 (for w >= 1).
      - If h <= r - 2, 2^(r-h+1) >= 8, so min == 4 iff C(r+1, >w) == 4, which requires
        r = 2, w = 1 (impossible with h <= r - 2 and h >= 1).
      - Hence h = r - 1 is necessary for all d = 4 members; then 2^(r-h+1) + C(2, >w) = 4
        for w >= 2 (and 5 for w = 1, where C(r+1, >1) = 4 iff r = 2).
    """
    out: list[dict[str, int]] = []
    # Check all r with 2r < m - 1 and r < m - 2, h = r - 1 >= 1
    for r in range(2, m):
        h = r - 1
        if not (2 * r < m - 1 and r < m - 2 and 3 * r < m - 1 + h and 2 * r <= m - 2 + h):
            continue
        # w = 1 only works at r = 2
        if r == 2:
            if lemma41_admissible(m, 1, 1, 2) and lemma41_distance(1, 1, 2) == 4:
                out.append(lemma41_member(m, 1, 1, 2))
        else:
            for w in range(2, r):
                if lemma41_admissible(m, h, w, r) and lemma41_distance(h, w, r) == 4:
                    out.append(lemma41_member(m, h, w, r))
    return out


def compute_lemma41_crossings(factories: list[tuple[str, int, int]]) -> dict[str, Any]:
    """Compute exact Lemma 4.1 crossings for a list of (name, n, k) distance-4 factories."""
    # 1. One-parameter family m = 2r + 3, h = w = r - 1
    one_param_crossing: dict[str, dict[str, Any]] = {}
    milestones: list[dict[str, Any]] = []
    r = 3
    while len(one_param_crossing) < len(factories):
        e = lemma41_member(2 * r + 3, r - 1, r - 1, r)
        if e["d"] != 4:
            raise RuntimeError("one-parameter family left d=4")
        below_map = {name: (same_distance_gamma_order(n, k, e["n"], e["k"]) < 0) for name, n, k in factories}
        for name, n, k in factories:
            if name not in one_param_crossing and not below_map[name]:
                glo, ghi = gamma_interval(e["n"], e["k"], 4)
                dlo, dhi = decimal_bounds(glo, ghi, 9)
                one_param_crossing[name] = {
                    "r": e["r"],
                    "m": e["m"],
                    "h": e["h"],
                    "w": e["w"],
                    "n_str": str(e["n"]),
                    "k_str": str(e["k"]),
                    "n_bit_length": e["n"].bit_length(),
                    "d": 4,
                    "gamma_9dp": [dlo, dhi],
                }
        if r in (3, 4, 5, 6, 7, 50, 60, 61, 70, 71, 72) or any(
            one_param_crossing.get(name, {}).get("r") == r for name, _, _ in factories
        ):
            glo, ghi = gamma_interval(e["n"], e["k"], 4)
            dlo, dhi = decimal_bounds(glo, ghi, 9)
            milestones.append({
                "r": e["r"],
                "m": e["m"],
                "n_str": str(e["n"]),
                "k_str": str(e["k"]),
                "n_bit_length": e["n"].bit_length(),
                "gamma_9dp": [dlo, dhi],
                "ours_below": below_map,
            })
        r += 1

    # 2. All admissible d=4 members by m = 3 .. max crossing m
    first_m_below: dict[str, dict[str, Any]] = {}
    total_members = 0
    m = 3
    while len(first_m_below) < len(factories):
        members = fast_lemma41_d4_members(m)
        total_members += len(members)
        if members:
            best = members[0]
            for e in members[1:]:
                if same_distance_gamma_order(e["n"], e["k"], best["n"], best["k"]) < 0:
                    best = e
            for name, n, k in factories:
                if name not in first_m_below and same_distance_gamma_order(n, k, best["n"], best["k"]) >= 0:
                    glo, ghi = gamma_interval(best["n"], best["k"], 4)
                    dlo, dhi = decimal_bounds(glo, ghi, 9)
                    first_m_below[name] = {
                        "m": best["m"],
                        "h": best["h"],
                        "w": best["w"],
                        "r": best["r"],
                        "n_str": str(best["n"]),
                        "k_str": str(best["k"]),
                        "n_bit_length": best["n"].bit_length(),
                        "d": 4,
                        "gamma_9dp": [dlo, dhi],
                        "ours_below_every_d4_member_with_m_at_most": best["m"] - 1,
                    }
        m += 1
    m_last = m - 1

    # 3. Also compute exact crossing for gamma < 1.0 (n/k < 4) in Lemma 4.1
    sublinear_first = None
    for mm in range(3, m_last + 1):
        members = fast_lemma41_d4_members(mm)
        for e in members:
            if e["n"] < 4 * e["k"]:
                if sublinear_first is None or same_distance_gamma_order(e["n"], e["k"], sublinear_first["n"], sublinear_first["k"]) < 0:
                    sublinear_first = e
        if sublinear_first is not None:
            break
    sublinear_rec = None
    if sublinear_first is not None:
        glo, ghi = gamma_interval(sublinear_first["n"], sublinear_first["k"], 4)
        dlo, dhi = decimal_bounds(glo, ghi, 9)
        sublinear_rec = {
            "m": sublinear_first["m"],
            "h": sublinear_first["h"],
            "w": sublinear_first["w"],
            "r": sublinear_first["r"],
            "n_str": str(sublinear_first["n"]),
            "k_str": str(sublinear_first["k"]),
            "n_bit_length": sublinear_first["n"].bit_length(),
            "gamma_9dp": [dlo, dhi],
        }

    # 4. Example 3.8 (Hastings-Haah) d=4 members up to m_last
    hh_count = 0
    hh_all_above = True
    for mm in range(7, m_last + 1):
        # Only r=2, w=1 gives d = C(3, >1) = 4 with 3r < m (m >= 7)
        kk = 1 + mm
        nn = (1 << mm) - kk
        hh_count += 1
        for _, n, k in factories:
            if not (same_distance_gamma_order(n, k, nn, kk) < 0):
                hh_all_above = False

    return {
        "source": {"arxiv": "2608.24000", "version": "v1", "statement": "Lemma 4.1 (lem:weighted_params), Section 4.1"},
        "factories": [{"name": name, "n": n, "k": k, "sublinear_n_lt_4k": n < 4 * k} for name, n, k in factories],
        "one_parameter_family": {
            "definition": "m = 2r + 3, h = w = r - 1",
            "first_r_below": one_param_crossing,
            "milestone_rows": milestones,
        },
        "all_members_d4": {
            "m_range": [3, m_last],
            "total_d4_members_checked": total_members,
            "first_m_below": first_m_below,
        },
        "first_sublinear_lemma41_d4_member": sublinear_rec,
        "example_3_8_d4": {
            "m_range": [7, m_last],
            "members_checked": hh_count,
            "ours_below_every_member": hh_all_above,
        },
    }


if __name__ == "__main__":
    sample = compute_lemma41_crossings([("L16", 104769, 26303), ("L14", 26316, 6452)])
    print(json.dumps(sample["all_members_d4"]["first_m_below"], indent=2))
    print("First sublinear Lemma 4.1 d=4:", json.dumps(sample["first_sublinear_lemma41_d4_member"], indent=2))
