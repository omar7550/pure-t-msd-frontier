"""Deterministic builder for the Phase 10 design files under data/msd_triorthogonal/phase10/designs/.

Three new punctured RM(3, 10) designs (N = 1024, dim = 176) are generated from compact symmetry data:

  * ``punctured_rm3_l10_c15c4_948_76_d8.json``: RM(3, 10) punctured on a 76-point union of 3 orbits of
    C_15 : C_4 (order 60) acting on GF(16) x GF(16) x GF(4), target d_Z = 8 (r_chk = 100).
  * ``punctured_rm3_l10_c17c2_969_55_d9.json``: RM(3, 10) punctured on a 55-point union of 7 orbits of
    C_17 : C_2 (order 34) acting on GF(256) x F_2^2, target d_Z = 9 (r_chk = 121).
  * ``punctured_rm3_l10_c11c2_990_34_d10.json``: RM(3, 10) punctured on a 34-point union of 4 orbits of
    C_11 : C_2 (order 22) acting on GF(1024), target d_Z = 10 (r_chk = 142).

A fourth design file, ``regression_p8_976_48.json``, is a byte copy of the Phase 8 design
``data/msd_triorthogonal/phase8/designs/punctured_rm3_l10_cap7_976_48.json``.

Usage:
  uv run python scripts/msd_phase10_designs.py --write
  uv run python scripts/msd_phase10_designs.py --check
"""

from __future__ import annotations

import argparse
import json
import sys
from math import comb
from pathlib import Path
from typing import Any, Callable

ROOT = Path(__file__).resolve().parent.parent
DESIGNS_DIR = ROOT / "data" / "msd_triorthogonal" / "phase10" / "designs"
P8_CAP7_DESIGN = ROOT / "data" / "msd_triorthogonal" / "phase8" / "designs" / "punctured_rm3_l10_cap7_976_48.json"

D8_NAME = "punctured_rm3_l10_c15c4_948_76_d8.json"
D9_NAME = "punctured_rm3_l10_c17c2_969_55_d9.json"
D10_NAME = "punctured_rm3_l10_c11c2_990_34_d10.json"
REG_NAME = "regression_p8_976_48.json"

# Orbit least elements for each design
D8_ORBIT_MIN = [0, 273, 293]
D9_ORBIT_MIN = [0, 13, 256, 270, 512, 768, 791]
D10_ORBIT_MIN = [0, 6, 20, 33]

# Explicit affine 4-flats meeting P in 8, 7, and 6 points respectively (witnesses of weights 8, 9, 10)
D8_WITNESS_4FLAT = [273, 282, 293, 302, 320, 331, 372, 383, 790, 797, 802, 809, 839, 844, 883, 888]
D9_WITNESS_4FLAT = [0, 13, 87, 90, 256, 269, 343, 346, 512, 525, 599, 602, 768, 781, 855, 858]
D10_WITNESS_4FLAT = [0, 6, 18, 20, 33, 39, 51, 53, 73, 79, 91, 93, 104, 110, 122, 124]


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


def gf_pow(a: int, e: int, bits: int, poly: int) -> int:
    r = 1
    while e:
        if e & 1:
            r = gf_mul(r, a, bits, poly)
        a = gf_mul(a, a, bits, poly)
        e >>= 1
    return r


def linear_images(fn: Callable[[int], int], L: int = 10) -> list[int]:
    imgs = [fn(1 << i) for i in range(L)]
    for x in range(1 << L):
        v = 0
        for i in range(L):
            if (x >> i) & 1:
                v ^= imgs[i]
        if v != fn(x):
            raise RuntimeError(f"generator is not F_2-linear at x = {x}")
    return imgs


def apply_linear(imgs: list[int], x: int) -> int:
    v = 0
    i = 0
    while x:
        if x & 1:
            v ^= imgs[i]
        x >>= 1
        i += 1
    return v


def orbit_under_gens(x: int, gens: list[list[int]]) -> list[int]:
    seen = {x}
    stack = [x]
    while stack:
        u = stack.pop()
        for g in gens:
            v = apply_linear(g, u)
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return sorted(seen)


def is_affine_flat(points: list[int], dim: int) -> bool:
    if len(points) != (1 << dim) or len(set(points)) != len(points):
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
    mons = [m for m in range(1 << L) if bin(m).count("1") <= deg]
    out = []
    for x in points:
        v = 0
        for i, mon in enumerate(mons):
            if (mon & x) == mon:
                v |= 1 << i
        out.append(v)
    return out


def _build_prm_design(
    *,
    symmetry: str,
    gens: list[list[int]],
    orbit_mins: list[int],
    target_d: int,
    witness_flat: list[int],
    group_description: str,
) -> dict[str, Any]:
    L, r = 10, 3
    if orbit_mins != sorted(orbit_mins):
        raise RuntimeError("orbit minima must be strictly increasing")
    pts_set: set[int] = set()
    orbit_sizes: list[int] = []
    for mn in orbit_mins:
        orb = orbit_under_gens(mn, gens)
        if orb[0] != mn:
            raise RuntimeError(f"{mn} is not the least element of its orbit")
        if any(p in pts_set for p in orb):
            raise RuntimeError("declared orbits overlap")
        pts_set.update(orb)
        orbit_sizes.append(len(orb))
    points = sorted(pts_set)
    k = len(points)
    if gf2_rank(rm_point_rows(points, L, r)) != k:
        raise RuntimeError("puncture points are not independent on RM(3, 10)")
    if not is_affine_flat(witness_flat, 4):
        raise RuntimeError("witness_flat_F is not an affine 4-flat")
    overlap = sum(1 for x in witness_flat if x in pts_set)
    if 16 - overlap != target_d:
        raise RuntimeError(f"witness flat gives weight {16 - overlap}, expected {target_d}")
    dim_a = sum(comb(L, i) for i in range(r + 1))
    return {
        "schema": "msd_phase10_design_v1",
        "family": "punctured_rm",
        "L": L,
        "r": r,
        "s": 0,
        "symmetry": symmetry,
        "group_description": group_description,
        "aut_generators": gens,
        "orbit_min_elements": orbit_mins,
        "orbit_sizes_in_listed_order": orbit_sizes,
        "n_parent": 1 << L,
        "dim_A": dim_a,
        "k": k,
        "n": (1 << L) - k,
        "r_chk": dim_a - k,
        "target_d": target_d,
        "points_P": points,
        "witness_flat_F": witness_flat,
    }


def build_d8() -> dict[str, Any]:
    g15b = gf_pow(2, 3, 4, 0x13)
    f1 = lambda x: (
        gf_mul(x & 15, 2, 4, 0x13)
        | (gf_mul((x >> 4) & 15, g15b, 4, 0x13) << 4)
        | (gf_mul((x >> 8) & 3, 2, 2, 0x7) << 8)
    )
    f2 = lambda x: (
        gf_mul(x & 15, x & 15, 4, 0x13)
        | (gf_mul((x >> 4) & 15, (x >> 4) & 15, 4, 0x13) << 4)
        | (gf_mul((x >> 8) & 3, (x >> 8) & 3, 2, 0x7) << 8)
    )
    gens = [linear_images(f1), linear_images(f2)]
    return _build_prm_design(
        symmetry="C15_semidirect_C4_on_GF16xGF16xGF4",
        gens=gens,
        orbit_mins=D8_ORBIT_MIN,
        target_d=8,
        witness_flat=D8_WITNESS_4FLAT,
        group_description="(x0,x1,x2) -> (g*x0, g^3*x1, w*x2) and componentwise Frobenius on GF(16) x GF(16) x GF(4), order 60",
    )


def build_d9() -> dict[str, Any]:
    g17 = gf_pow(2, 15, 8, 0x11D)
    f1 = lambda x: (x & 0x300) | gf_mul(x & 255, g17, 8, 0x11D)

    def f2(x: int) -> int:
        lo = x & 255
        for _ in range(4):
            lo = gf_mul(lo, lo, 8, 0x11D)
        return (x & 0x300) | lo

    gens = [linear_images(f1), linear_images(f2)]
    return _build_prm_design(
        symmetry="C17_semidirect_C2_on_GF256xF2sq",
        gens=gens,
        orbit_mins=D9_ORBIT_MIN,
        target_d=9,
        witness_flat=D9_WITNESS_4FLAT,
        group_description="(x_lo, x_hi) -> (g_17*x_lo, x_hi) and (x_lo^16, x_hi) on GF(256) x F_2^2, order 34",
    )


def build_d10() -> dict[str, Any]:
    g11 = gf_pow(2, 93, 10, 0x409)
    f1 = lambda x: gf_mul(x, g11, 10, 0x409)

    def f2(x: int) -> int:
        for _ in range(5):
            x = gf_mul(x, x, 10, 0x409)
        return x

    gens = [linear_images(f1), linear_images(f2)]
    return _build_prm_design(
        symmetry="C11_semidirect_C2_on_GF1024",
        gens=gens,
        orbit_mins=D10_ORBIT_MIN,
        target_d=10,
        witness_flat=D10_WITNESS_4FLAT,
        group_description="x -> g_11*x and x -> x^32 on GF(1024) = F_2[x]/(x^10+x^3+1), order 22",
    )


def render(obj: dict[str, Any]) -> str:
    return json.dumps(obj, indent=1) + "\n"


def expected_files() -> dict[str, bytes]:
    return {
        D8_NAME: render(build_d8()).encode("utf-8"),
        D9_NAME: render(build_d9()).encode("utf-8"),
        D10_NAME: render(build_d10()).encode("utf-8"),
        REG_NAME: P8_CAP7_DESIGN.read_bytes(),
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
    bad = [
        name
        for name, data in files.items()
        if not (DESIGNS_DIR / name).exists() or (DESIGNS_DIR / name).read_bytes() != data
    ]
    if bad:
        print("MISMATCH: " + ", ".join(bad), file=sys.stderr)
        sys.exit(1)
    print(f"OK: {len(files)} design files match the generator")


if __name__ == "__main__":
    main()
