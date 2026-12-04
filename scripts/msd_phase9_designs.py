"""Deterministic builder for the Phase 9 design files under data/msd_triorthogonal/phase9/designs/.

Every design uses the quadratic (u | u+v) parent W = {(a, a + b) : a in RM(5, 13), b in RM(2, 13)} punctured
once on each point of a set P that is a union of orbits of the hyperplane group C_13 : C_12 (multiplication by
an element of order 13 and Frobenius on GF(2^12), acting on the low 12 bits of a point of F_2^13; bit 12 is
fixed).  Files generated from the compact data in this file:

  * ``uuv_rm2_l13_r5_hyper12_c156_s0_14055_2329.json``: the Phase 9 factory.  P is a union of 23 orbits with
    2,329 points; within each half the orbits are listed by increasing least element and every second one
    (odd index) is punctured on copy 1, the others on copy 0.
  * ``control_copy0_14055_2329.json``: the same P with every puncture on copy 0 (a different factory, used as
    a positive control of the second stage: every base word then lifts to a harmful vector of its own weight).
  * ``control_fixed_points_14055_2329.json``: the same P with the two fixed points of the group (the zero
    vector of each half) punctured on copy 1 and every other point on copy 0 (positive control in which the
    surviving lifts need slack columns).

The fourth design file, ``regression_p8_14094_2290.json``, is a byte copy of the Phase 8 design
``data/msd_triorthogonal/phase8/designs/uuv_rm2_l13_r5_hyper12_c156_s0_14094_2290.json``.

Usage:
  uv run python scripts/msd_phase9_designs.py --write
  uv run python scripts/msd_phase9_designs.py --check
"""

from __future__ import annotations

import argparse
import json
import sys
from math import comb
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
DESIGNS_DIR = ROOT / "data" / "msd_triorthogonal" / "phase9" / "designs"
PHASE8_DESIGN = ROOT / "data" / "msd_triorthogonal" / "phase8" / "designs" / "uuv_rm2_l13_r5_hyper12_c156_s0_14094_2290.json"

MAIN_NAME = "uuv_rm2_l13_r5_hyper12_c156_s0_14055_2329.json"
COPY0_NAME = "control_copy0_14055_2329.json"
FIXED_NAME = "control_fixed_points_14055_2329.json"
REG_NAME = "regression_p8_14094_2290.json"

# GF(2^12) = F_2[x] / (x^12 + x^6 + x^4 + x + 1); G13 has multiplicative order 13.
GF12_POLY = 0x1053
G13 = 2693
# Least element of each orbit of P on the half x_12 = 0 and on the half x_12 = 1.
HALF0_ORBIT_MIN = [0, 1, 6, 11, 15, 19, 22, 26, 32, 34]
HALF1_ORBIT_MIN = [0, 7, 11, 14, 15, 22, 26, 31, 32, 33, 36, 47, 120]
# An affine 3-flat inside P: the first one in the lexicographic order of its four least points.
WITNESS_3FLAT = [0, 1, 22, 23, 3840, 3841, 3862, 3863]

COPY_RULES = {
    "alternate": "orbits of each half in increasing order of least element; odd index on copy 1",
    "copy0": "every point on copy 0",
    "fixed_points": "the zero vector of each half on copy 1; every other point on copy 0",
}


def gf_mul(a: int, b: int, bits: int, poly: int) -> int:
    r = 0
    for _ in range(bits):
        if b & 1:
            r ^= a
        a <<= 1
        if a >> bits:
            a ^= poly
        b >>= 1
    return r


def orbit(x: int, bits: int, poly: int, g: int) -> list[int]:
    """Orbit of x under multiplication by g and squaring."""
    seen = {x}
    stack = [x]
    while stack:
        u = stack.pop()
        for v in (gf_mul(u, g, bits, poly), gf_mul(u, u, bits, poly)):
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return sorted(seen)


def is_affine_flat(points: list[int], dim: int) -> bool:
    if len(points) != 1 << dim or len(set(points)) != len(points):
        return False
    base = points[0]
    diffs = {p ^ base for p in points}
    return all((a ^ b) in diffs for a in diffs for b in diffs)


def gf2_rank(rows: list[int]) -> int:
    basis: dict[int, int] = {}
    rank = 0
    for v in rows:
        while v:
            b = v.bit_length() - 1
            if b in basis:
                v ^= basis[b]
            else:
                basis[b] = v
                rank += 1
                break
    return rank


def rm_point_rows(points: list[int], L: int, deg: int) -> list[int]:
    """Evaluation vector of every monomial of degree <= deg at each point, one integer per point."""
    mons = [m for m in range(1 << L) if bin(m).count("1") <= deg]
    out = []
    for x in points:
        v = 0
        for i, mon in enumerate(mons):
            if (mon & x) == mon:
                v |= 1 << i
        out.append(v)
    return out


def orbit_table() -> list[dict[str, Any]]:
    """The orbits of P in the listed order: half, least element, index inside the half, points."""
    order = 1
    y = G13
    while y != 1:
        y = gf_mul(y, G13, 12, GF12_POLY)
        order += 1
    if order != 13:
        raise RuntimeError("generator does not have order 13")
    table = []
    seen: set[int] = set()
    for half, mins in ((0, HALF0_ORBIT_MIN), (1, HALF1_ORBIT_MIN)):
        if mins != sorted(mins):
            raise RuntimeError("orbit minima must be listed in increasing order")
        for idx, mn in enumerate(mins):
            orb = orbit(mn, 12, GF12_POLY, G13)
            if orb[0] != mn:
                raise RuntimeError(f"{mn} is not the least element of its orbit")
            pts = [(half << 12) | e for e in orb]
            if seen & set(pts):
                raise RuntimeError("orbits overlap")
            seen |= set(pts)
            table.append({"half": half, "min": mn, "index": idx, "points": pts})
    return table


def copy_bit(rule: str, entry: dict[str, Any]) -> int:
    if rule == "alternate":
        return entry["index"] & 1
    if rule == "copy0":
        return 0
    if rule == "fixed_points":
        return 1 if entry["min"] == 0 else 0
    raise ValueError(rule)


def build(rule: str) -> dict[str, Any]:
    L, r, fb = 13, 5, 12
    table = orbit_table()
    copy_of: dict[int, int] = {}
    for entry in table:
        for p in entry["points"]:
            copy_of[p] = copy_bit(rule, entry)
    points = sorted(copy_of)
    k = len(points)
    dim_a = sum(comb(L, i) for i in range(r + 1))
    dim_b = sum(comb(L, i) for i in range(3))
    if not is_affine_flat(WITNESS_3FLAT, 3) or any(p not in copy_of for p in WITNESS_3FLAT):
        raise RuntimeError("witness is not a 3-flat inside P")
    return {
        "schema": "msd_phase9_design_v1",
        "family": "uuv_rm2",
        "L": L,
        "r": r,
        "s": 0,
        "symmetry": "hyperplane_C13_semidirect_C12",
        "aut_field_bits": fb,
        "gf_poly": GF12_POLY,
        "aut_mul_g": G13,
        "aut_frobenius": 1,
        "half0_orbit_min_elements": HALF0_ORBIT_MIN,
        "half1_orbit_min_elements": HALF1_ORBIT_MIN,
        "orbit_sizes_in_listed_order": [len(e["points"]) for e in table],
        "copy_rule": COPY_RULES[rule],
        "copy_bits_by_orbit_in_listed_order": "".join(str(copy_bit(rule, e)) for e in table),
        "n_parent": 1 << (L + 1),
        "dim_A": dim_a,
        "dim_B": dim_b,
        "k": k,
        "n": (1 << (L + 1)) - k,
        "r_chk": dim_a + dim_b - k,
        "delta_A0": dim_a - k,
        "n_base": (1 << L) - k,
        "target_d": 8,
        "points_P": points,
        "copies_h_bits": "".join(str(copy_of[p]) for p in points),
        "double_puncture_Q": [],
        "witness_flat_F": WITNESS_3FLAT,
    }


def render(obj: dict[str, Any]) -> str:
    return json.dumps(obj, indent=1) + "\n"


def expected_files() -> dict[str, bytes]:
    return {
        MAIN_NAME: render(build("alternate")).encode("utf-8"),
        COPY0_NAME: render(build("copy0")).encode("utf-8"),
        FIXED_NAME: render(build("fixed_points")).encode("utf-8"),
        REG_NAME: PHASE8_DESIGN.read_bytes(),
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    grp = ap.add_mutually_exclusive_group(required=True)
    grp.add_argument("--write", action="store_true")
    grp.add_argument("--check", action="store_true")
    args = ap.parse_args()
    files = expected_files()
    if args.write:
        DESIGNS_DIR.mkdir(parents=True, exist_ok=True)
        for name, data in files.items():
            (DESIGNS_DIR / name).write_bytes(data)
        print(f"OK: wrote {len(files)} design files")
        return
    bad = [name for name, data in files.items() if not (DESIGNS_DIR / name).exists() or (DESIGNS_DIR / name).read_bytes() != data]
    if bad:
        print("MISMATCH: " + ", ".join(bad), file=sys.stderr)
        sys.exit(1)
    print(f"OK: {len(files)} design files match the generator")


if __name__ == "__main__":
    main()
