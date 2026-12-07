r"""Deterministic builder for the Phase 13 design files under data/msd_triorthogonal/phase13/designs/.

Every design uses the cubic (u | u+v) parent W = {(a, a + b) : a in RM(6, 16), b in RM(3, 16)} on
2N = 131,072 coordinates (L = 16, r = 6, max(2r + 3, r + 6, 9) = 15 < 16), punctured once on each
point of a set P contained in the common zero set Z = Z(f_0) \cap Z(f_1) \cap Z(f_2) \cap Z(f_3)
of four explicit S_4 x S_4-conjugate degree-3 localization polynomials f_0, f_1, f_2, f_3 in RM(3, 16).

Viewing x in F_2^{16} as a 4 x 4 Boolean matrix X_{r,c} = (x >> (4r + c)) & 1 for 0 <= r, c < 4,
each f_p (p in {0, 1, 2, 3}) has 110 ANF monomials of degree <= 3:
  f_p(X) = sum_{c1<c2<c3} X_{p,c1} X_{p,c2} X_{p,c3}
         + sum_{r!=p, c} X_{r,c}
         + sum_{r!=p, c1<c2} X_{r,c1} X_{r,c2}
         + sum_{r1<r2, ri!=p} sum_{distinct c0,c1,c2} X_{p,c0} X_{r1,c1} X_{r2,c2}
         + sum_{c=0}^3 prod_{r!=p} X_{r,c}.

Its common zero set Z has 9,680 points, is invariant under G = S_4 x S_4 (order 576, permuting rows
and columns of X; 54 orbits on Z), and satisfies rank(RM(6, 16)|_Z) = 9,678 (dim(D_Z) = 2).

Files generated:
  * ``uuv_rm3_l16_r6_s4x4_s0_121536_9536.json``: the Phase 13 flagship factory [[121536, 9536, 16]].
    R = Z \ P consists of two size-72 G-orbits (minima 4471 and 13141; |R| = 144, r_R = 142 checks,
    dim(D_R) = 2 with exact nonzero codeword weights {72, 72, 144}), leaving P of 52 orbits
    (|P| = 9,536, r_chk = 6,054 factory checks).  Orbits of P are listed by increasing least element
    and odd-indexed orbits are punctured on copy 1, even-indexed on copy 0.
  * ``control_copy0_121536_9536.json``: the same P with every puncture on copy 0.
  * ``control_weakened_r73_copy0_121467_9605.json``: positive control on L = 16, r = 6 obtained by
    moving the last 69 points of orb(4471) from R into P (|P| = 9,605, |R| = 75, r_R = 73,
    dim(D_R) = 2, h = 0), keeping full rank rank(RM(6, 16)|_P) = 9,605 while shrinking one of the
    two localized base basis words to exact weight 3, which lifts to a harmful weight-3 vector.

Usage:
  uv run python scripts/msd_phase13_designs.py --write
  uv run python scripts/msd_phase13_designs.py --check
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import tempfile
from math import comb
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
DESIGNS_DIR = ROOT / "data" / "msd_triorthogonal" / "phase13" / "designs"

MAIN_NAME = "uuv_rm3_l16_r6_s4x4_s0_121536_9536.json"
COPY0_NAME = "control_copy0_121536_9536.json"
CTRL_WEAK_NAME = "control_weakened_r73_copy0_121467_9605.json"

R_ORBIT_MIN = [4471, 13141]

# Affine 4-flat inside P: 0 ^ {0, 15} ^ {0, 822} ^ {0, 1372} ^ {0, 2453}.
WITNESS_4FLAT = [0, 15, 822, 825, 1363, 1372, 1637, 1642, 2453, 2458, 2723, 2732, 3270, 3273, 4080, 4095]

COPY_RULES = {
    "alternate": "orbits of P in increasing order of least element; odd index on copy 1",
    "copy0": "every point on copy 0",
}


def s4x4_bit_generators() -> list[list[int]]:
    """Four 16-bit coordinate-permutation generators of G = S_4 x S_4 (order 576)."""
    g0, g1, g2, g3 = [0] * 16, [0] * 16, [0] * 16, [0] * 16
    for r in range(4):
        for c in range(4):
            b = 4 * r + c
            g0[b] = 4 * (1 if r == 0 else (0 if r == 1 else r)) + c
            g1[b] = 4 * ((r + 1) & 3) + c
            g2[b] = 4 * r + (1 if c == 0 else (0 if c == 1 else c))
            g3[b] = 4 * r + ((c + 1) & 3)
    return [g0, g1, g2, g3]


def apply_perm16(x: int, perm: list[int]) -> int:
    out = 0
    for b in range(16):
        if (x >> b) & 1:
            out |= 1 << perm[b]
    return out


def orbit_s4x4(x: int, gens: list[list[int]]) -> list[int]:
    seen = {x}
    stack = [x]
    while stack:
        u = stack.pop()
        for g in gens:
            v = apply_perm16(u, g)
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


def localization_polys_and_zero_set() -> tuple[list[list[int]], list[int]]:
    """Build the 4 conjugate degree-3 localization polynomials f_0..f_3 in RM(3, 16) and their common zero set Z."""
    polys: list[list[int]] = []
    for p in range(4):
        mons: set[int] = set()
        other_rows = [r for r in range(4) if r != p]
        # Term 1 (4 mons): e_3 of row p
        for c1 in range(4):
            for c2 in range(c1 + 1, 4):
                for c3 in range(c2 + 1, 4):
                    mons.add((1 << (4 * p + c1)) | (1 << (4 * p + c2)) | (1 << (4 * p + c3)))
        # Term 2 (12 mons): linear sum over rows r != p
        for r in other_rows:
            for c in range(4):
                mons.add(1 << (4 * r + c))
        # Term 3 (18 mons): e_2 of each row r != p
        for r in other_rows:
            for c1 in range(4):
                for c2 in range(c1 + 1, 4):
                    mons.add((1 << (4 * r + c1)) | (1 << (4 * r + c2)))
        # Term 4 (72 mons): rook triples with one entry in row p and two in distinct other rows & distinct cols
        for i in range(len(other_rows)):
            for j in range(i + 1, len(other_rows)):
                r1, r2 = other_rows[i], other_rows[j]
                for c0 in range(4):
                    for c1 in range(4):
                        if c1 == c0:
                            continue
                        for c2 in range(4):
                            if c2 == c0 or c2 == c1:
                                continue
                            mons.add((1 << (4 * p + c0)) | (1 << (4 * r1 + c1)) | (1 << (4 * r2 + c2)))
        # Term 5 (4 mons): product over rows r != p in each column c
        for c in range(4):
            m = 0
            for r in other_rows:
                m |= 1 << (4 * r + c)
            mons.add(m)

        ms = sorted(mons)
        if len(ms) != 110 or max(m.bit_count() for m in ms) != 3:
            raise RuntimeError(f"unexpected ANF for f_{p}: len={len(ms)}")
        polys.append(ms)

    # Evaluate each f_p on all 65,536 points via fast Mobius transform
    n_all = 1 << 16
    in_z = [1] * n_all
    for ms in polys:
        vals = [0] * n_all
        for m in ms:
            vals[m] = 1
        for b in range(16):
            step = 1 << b
            period = step << 1
            for start in range(0, n_all, period):
                for off in range(step):
                    vals[start + step + off] ^= vals[start + off]
        for x in range(n_all):
            if vals[x]:
                in_z[x] = 0

    z_pts = [x for x, ok in enumerate(in_z) if ok]
    if len(z_pts) != 9680:
        raise RuntimeError(f"unexpected |Z| = {len(z_pts)}")
    return polys, z_pts


def orbit_tables(z_pts: list[int], gens: list[list[int]]) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    z_set = set(z_pts)
    r_mins = set(R_ORBIT_MIN)
    seen: set[int] = set()
    all_orbs: list[tuple[int, list[int]]] = []
    for p in z_pts:
        if p in seen:
            continue
        pts = orbit_s4x4(p, gens)
        if any(q not in z_set for q in pts):
            raise RuntimeError("Z is not invariant under S_4 x S_4")
        if seen & set(pts):
            raise RuntimeError("orbits overlap")
        seen |= set(pts)
        all_orbs.append((pts[0], pts))

    all_orbs.sort(key=lambda t: t[0])
    p_orbs: list[dict[str, Any]] = []
    r_orbs: list[dict[str, Any]] = []
    matched_r: set[int] = set()
    p_idx = 0
    r_idx = 0
    for mn, pts in all_orbs:
        if mn in r_mins:
            matched_r.add(mn)
            r_orbs.append({"min": mn, "index": r_idx, "points": pts})
            r_idx += 1
        else:
            p_orbs.append({"min": mn, "index": p_idx, "points": pts})
            p_idx += 1
    if matched_r != r_mins:
        raise RuntimeError("not all declared R orbit minima matched Z orbits")
    return p_orbs, r_orbs


def build_main(rule: str, polys: list[list[int]], z_pts: list[int]) -> dict[str, Any]:
    if rule not in COPY_RULES:
        raise ValueError(f"unknown copy rule {rule!r}")
    L, r = 16, 6
    gens = s4x4_bit_generators()
    p_orbs, r_orbs = orbit_tables(z_pts, gens)
    copy_of: dict[int, int] = {}
    for entry in p_orbs:
        cb = (entry["index"] & 1) if rule == "alternate" else 0
        for p in entry["points"]:
            copy_of[p] = cb
    points = sorted(copy_of)
    r_points = sorted(p for entry in r_orbs for p in entry["points"])
    k = len(points)
    n_loc_base = len(r_points)
    dim_a = sum(comb(L, i) for i in range(r + 1))
    dim_b = sum(comb(L, i) for i in range(4))
    if k != 9536 or n_loc_base != 144:
        raise RuntimeError(f"unexpected (k, |R|) = ({k}, {n_loc_base})")
    if not is_affine_flat(WITNESS_4FLAT, 4) or any(p not in copy_of for p in WITNESS_4FLAT):
        raise RuntimeError("witness is not an affine 4-flat inside P")

    return {
        "schema": "msd_phase13_design_v1",
        "family": "uuv_rm3",
        "L": L,
        "r": r,
        "s": 0,
        "symmetry": "grid_S4xS4",
        "aut_bit_gens": gens,
        "loc_max_deg": 3,
        "loc_poly_count": len(polys),
        "loc_zero_set_size": k + n_loc_base,
        "loc_polynomials": polys,
        "R_orbit_min_elements": [e["min"] for e in r_orbs],
        "P_orbit_min_elements": [e["min"] for e in p_orbs],
        "orbit_sizes_in_listed_order": [len(e["points"]) for e in p_orbs],
        "R_orbit_sizes_in_listed_order": [len(e["points"]) for e in r_orbs],
        "copy_rule": COPY_RULES[rule],
        "copy_bits_by_orbit_in_listed_order": "".join(
            str((e["index"] & 1) if rule == "alternate" else 0) for e in p_orbs
        ),
        "n_parent": 1 << (L + 1),
        "dim_A": dim_a,
        "dim_B": dim_b,
        "k": k,
        "n": (1 << (L + 1)) - k,
        "r_chk": dim_a + dim_b - k,
        "delta_A0": dim_a - k,
        "n_base": (1 << L) - k,
        "n_loc_base": n_loc_base,
        "r_loc_checks": n_loc_base - 2,
        "dim_loc_dual": 2,
        "target_d": 16,
        "points_P": points,
        "copies_h_bits": "".join(str(copy_of[p]) for p in points),
        "double_puncture_Q": [],
        "witness_flat_F": WITNESS_4FLAT,
    }


def build_ctrl_weak(polys: list[list[int]], z_pts: list[int]) -> dict[str, Any]:
    L, r = 16, 6
    gens = s4x4_bit_generators()
    p_orbs, r_orbs = orbit_tables(z_pts, gens)
    # Move the last 69 points of orb(4471) into P, leaving 3 points of orb(4471) + all 72 points of orb(13141) in R.
    orb_4471 = next(e["points"] for e in r_orbs if e["min"] == 4471)
    extra = orb_4471[3:]
    if len(extra) != 69:
        raise RuntimeError(f"expected 69 extra points from orb(4471), got {len(extra)}")
    points = sorted({p for e in p_orbs for p in e["points"]} | set(extra))
    k = len(points)
    n_loc_base = len(z_pts) - k
    dim_a = sum(comb(L, i) for i in range(r + 1))
    dim_b = sum(comb(L, i) for i in range(4))
    if k != 9605 or n_loc_base != 75:
        raise RuntimeError(f"unexpected weakened control (k, |R|) = ({k}, {n_loc_base})")
    if not is_affine_flat(WITNESS_4FLAT, 4) or not set(WITNESS_4FLAT).issubset(set(points)):
        raise RuntimeError("witness flat not inside control P")
    return {
        "schema": "msd_phase13_design_v1",
        "family": "uuv_rm3",
        "L": L,
        "r": r,
        "s": 0,
        "symmetry": "none",
        "aut_bit_gens": [],
        "loc_max_deg": 3,
        "loc_poly_count": len(polys),
        "loc_zero_set_size": k + n_loc_base,
        "loc_polynomials": polys,
        "copy_rule": COPY_RULES["copy0"],
        "n_parent": 1 << (L + 1),
        "dim_A": dim_a,
        "dim_B": dim_b,
        "k": k,
        "n": (1 << (L + 1)) - k,
        "r_chk": dim_a + dim_b - k,
        "delta_A0": dim_a - k,
        "n_base": (1 << L) - k,
        "n_loc_base": n_loc_base,
        "r_loc_checks": n_loc_base - 2,
        "dim_loc_dual": 2,
        "target_d": 16,
        "points_P": points,
        "copies_h_bits": "0" * k,
        "double_puncture_Q": [],
        "witness_flat_F": WITNESS_4FLAT,
    }


def render(obj: dict[str, Any]) -> str:
    return json.dumps(obj, indent=1) + "\n"


def expected_files() -> dict[str, bytes]:
    polys, z_pts = localization_polys_and_zero_set()
    return {
        MAIN_NAME: render(build_main("alternate", polys, z_pts)).encode("utf-8"),
        COPY0_NAME: render(build_main("copy0", polys, z_pts)).encode("utf-8"),
        CTRL_WEAK_NAME: render(build_ctrl_weak(polys, z_pts)).encode("utf-8"),
    }


def _check_no_symlink_components(path: Path, stop_at: Path) -> None:
    cur = path
    while True:
        if cur.is_symlink():
            raise ValueError(f"refusing to traverse or write through symlink: {cur}")
        if cur == stop_at or cur.parent == cur:
            break
        cur = cur.parent


def atomic_write_bytes(path: Path, data: bytes, stop_at: Path) -> None:
    _check_no_symlink_components(path.parent, stop_at)
    if path.exists() and path.is_symlink():
        raise ValueError(f"refusing to overwrite symlink: {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=".tmp_", dir=str(path.parent))
    try:
        with os.fdopen(fd, "wb") as fp:
            fp.write(data)
            fp.flush()
            os.fsync(fp.fileno())
        os.replace(tmp_name, path)
    except Exception:
        try:
            os.unlink(tmp_name)
        except OSError:
            pass
        raise


def main() -> None:
    ap = argparse.ArgumentParser()
    grp = ap.add_mutually_exclusive_group(required=True)
    grp.add_argument("--write", action="store_true")
    grp.add_argument("--check", action="store_true")
    args = ap.parse_args()
    files = expected_files()
    if args.write:
        _check_no_symlink_components(DESIGNS_DIR, ROOT)
        DESIGNS_DIR.mkdir(parents=True, exist_ok=True)
        for name, data in files.items():
            atomic_write_bytes(DESIGNS_DIR / name, data, ROOT)
        print(f"OK: wrote {len(files)} design files")
        return
    bad = [
        name
        for name, data in files.items()
        if not (DESIGNS_DIR / name).exists()
        or (DESIGNS_DIR / name).is_symlink()
        or (DESIGNS_DIR / name).read_bytes() != data
    ]
    if bad:
        print("MISMATCH: " + ", ".join(bad), file=sys.stderr)
        sys.exit(1)
    print(f"OK: {len(files)} design files match the generator")


if __name__ == "__main__":
    main()
