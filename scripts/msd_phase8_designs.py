"""Deterministic builder for the Phase 8 design files under data/msd_triorthogonal/phase8/designs/.

Two designs are generated from the compact data in this file:

  * ``uuv_rm2_l13_r5_hyper12_c156_s0_14094_2290.json``: quadratic (u | u+v) parent
    W = {(a, a + b) : a in RM(5, 13), b in RM(2, 13)} punctured once on each point of a set P that is a
    union of orbits of the hyperplane group C_13 : C_12 (multiplication by an element of order 13 and
    Frobenius on GF(2^12), acting on the low 12 bits of a point of F_2^13; bit 12 is fixed).
  * ``punctured_rm3_l10_cap7_976_48.json``: RM(3, 10) punctured on 48 points, at most 7 on any affine 4-flat.

The third design file, ``regression_phase7_3544_552.json``, is a byte copy of the Phase 7 design
``data/msd_triorthogonal/phase7/designs/uuv_rm2_l11_r4_hyper10_c110_s0_3544_552.json``.

Usage:
  uv run python scripts/msd_phase8_designs.py --write
  uv run python scripts/msd_phase8_designs.py --check
"""

from __future__ import annotations

import argparse
import json
import sys
from math import comb
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
DESIGNS_DIR = ROOT / "data" / "msd_triorthogonal" / "phase8" / "designs"
PHASE7_DESIGN = ROOT / "data" / "msd_triorthogonal" / "phase7" / "designs" / "uuv_rm2_l11_r4_hyper10_c110_s0_3544_552.json"

L13_NAME = "uuv_rm2_l13_r5_hyper12_c156_s0_14094_2290.json"
CAP_NAME = "punctured_rm3_l10_cap7_976_48.json"
REG_NAME = "regression_phase7_3544_552.json"

# GF(2^12) = F_2[x] / (x^12 + x^6 + x^4 + x + 1); G13 has multiplicative order 13.
GF12_POLY = 0x1053
G13 = 2693
# Least element of each orbit of P on the half x_12 = 0 and on the half x_12 = 1.
HALF0_ORBIT_MIN = [0, 2, 7, 13, 19, 26, 34, 58, 120, 130]
HALF1_ORBIT_MIN = [0, 7, 8, 9, 10, 11, 14, 18, 22, 33, 58, 120]
L13_WITNESS_3FLAT = [119, 678, 2098, 2787, 4487, 4950, 6594, 6931]

# 48 points of F_2^10: the 32 points (x, x^3), x in GF(32), followed by 16 points found by a seeded
# greedy extension that keeps every affine 4-flat at 7 points or fewer.
CAP7_POINTS = [
    0, 33, 258, 483, 324, 997, 742, 135, 840, 809, 106, 203, 300, 973, 174, 655,
    464, 593, 722, 403, 788, 533, 694, 887, 88, 921, 378, 635, 444, 253, 574, 959,
    707, 603, 777, 107, 1015, 604, 598, 153, 774, 216, 957, 586, 692, 415, 615, 552,
]
# An affine 4-flat that meets the 48 points in exactly 7 points.
CAP7_WITNESS_4FLAT = [0, 33, 93, 124, 415, 446, 450, 483, 518, 551, 603, 634, 921, 952, 964, 997]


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


def build_l13() -> dict[str, Any]:
    L, r, fb = 13, 5, 12
    order = 1
    y = G13
    while y != 1:
        y = gf_mul(y, G13, fb, GF12_POLY)
        order += 1
    if order != 13:
        raise RuntimeError("generator does not have order 13")
    copy_of: dict[int, int] = {}
    orbit_sizes: list[int] = []
    for half, mins in ((0, HALF0_ORBIT_MIN), (1, HALF1_ORBIT_MIN)):
        if mins != sorted(mins):
            raise RuntimeError("orbit minima must be listed in increasing order")
        for idx, mn in enumerate(mins):
            orb = orbit(mn, fb, GF12_POLY, G13)
            if orb[0] != mn:
                raise RuntimeError(f"{mn} is not the least element of its orbit")
            orbit_sizes.append(len(orb))
            for e in orb:
                p = (half << fb) | e
                if p in copy_of:
                    raise RuntimeError("orbits overlap")
                # Copy rule: within each half the orbits are listed by increasing least element and
                # every second one (odd index) is punctured on copy 1, the others on copy 0.
                copy_of[p] = idx & 1
    points = sorted(copy_of)
    k = len(points)
    dim_a = sum(comb(L, i) for i in range(r + 1))
    dim_b = sum(comb(L, i) for i in range(3))
    if not is_affine_flat(L13_WITNESS_3FLAT, 3) or any(p not in copy_of for p in L13_WITNESS_3FLAT):
        raise RuntimeError("witness is not a 3-flat inside P")
    return {
        "schema": "msd_phase8_design_v1",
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
        "orbit_sizes_in_listed_order": orbit_sizes,
        "copy_rule": "orbits of each half in increasing order of least element; odd index on copy 1",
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
        "witness_flat_F": L13_WITNESS_3FLAT,
    }


def build_cap7() -> dict[str, Any]:
    L, r = 10, 3
    points = sorted(CAP7_POINTS)
    if len(set(points)) != 48 or max(points) >= 1 << L:
        raise RuntimeError("bad point list")
    if gf2_rank(rm_point_rows(points, L, r)) != len(points):
        raise RuntimeError("points are not independent on RM(3, 10)")
    pset = set(points)
    if not is_affine_flat(CAP7_WITNESS_4FLAT, 4) or sum(1 for p in CAP7_WITNESS_4FLAT if p in pset) != 7:
        raise RuntimeError("witness is not a 4-flat meeting P in 7 points")
    dim_a = sum(comb(L, i) for i in range(r + 1))
    k = len(points)
    return {
        "schema": "msd_phase8_design_v1",
        "family": "punctured_rm",
        "L": L,
        "r": r,
        "s": 0,
        "symmetry": "none",
        "n_parent": 1 << L,
        "dim_A": dim_a,
        "k": k,
        "n": (1 << L) - k,
        "r_chk": dim_a - k,
        "target_d": 9,
        "points_P": points,
        "witness_flat_F": CAP7_WITNESS_4FLAT,
    }


def render(obj: dict[str, Any]) -> str:
    return json.dumps(obj, indent=1) + "\n"


def expected_files() -> dict[str, bytes]:
    return {
        L13_NAME: render(build_l13()).encode("utf-8"),
        CAP_NAME: render(build_cap7()).encode("utf-8"),
        REG_NAME: PHASE7_DESIGN.read_bytes(),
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
