r"""Deterministic builder for the Phase 12 design files under data/msd_triorthogonal/phase12/designs/.

Every design uses the quadratic (u | u+v) parent W = {(a, a + b) : a in RM(6, 15), b in RM(2, 15)} on
2N = 65,536 coordinates (L = 15, r = 6, 2r + 2 = 14 < 15), punctured once on each point of a set P
contained in the zero set Z(f) of an explicit degree-4 localization polynomial f in RM(4, 15).

Localization polynomial f on F_2^15 = {0, 1} x GF(2^14) (with GF(2^14) = F_2[x]/(x^14 + x^5 + x^3 + x + 1)):
  h_loc(x_14, y) = Tr_14(y^43) + Tr_7(y^645) + Tr_7(y^1161) + x_14 * Tr_7(y^129)
  f(x) = 1 + h_loc(x)  in RM(4, 15).
Its zero set Z(f) = {x : f(x) = 0} has 13,072 points (5,504 on x_14 = 0, 7,568 on x_14 = 1), is invariant
under the hyperplane group C_43 : C_14, and satisfies rank(RM(6, 15)|_{Z(f)}) = 9,828 (dim A_0(Z) = 121,
spanned exactly by f * RM(2, 15)).

Files generated:
  * ``uuv_rm2_l15_r6_hyper14_c86_s0_55904_9632.json``: the Phase 12 factory [[55904, 9632, 8]].  Under
    the hyperplane subgroup G = C_43 : C_2 (order 86, multiplication by g_43 = 3505 and 7-fold Frobenius
    y -> y^{2^7}), Z(f) splits into 212 orbits; R = Z(f) \ P is a union of 58 orbits (3,440 points,
    r_R = 196 localized base checks), leaving P of 154 orbits (9,632 points, r_chk = 438 factory checks).
    Within each half the orbits of P are listed by increasing least element and odd-indexed orbits are
    punctured on copy 1, even-indexed on copy 0.
  * ``control_copy0_55904_9632.json``: the same P with every puncture on copy 0.
  * ``control_localized_r36_copy0_55744_9792.json``: positive control on L = 15, r = 6 obtained by moving
    160 non-pivot points of R into P (|P| = 9,792, |R| = 3,280, r_R = 36, h = 0), keeping full rank
    rank(RM(6, 15)|_P) = 9,792 while introducing low-weight words in D_R that lift to harmful vectors.

Usage:
  uv run python scripts/msd_phase12_designs.py --write
  uv run python scripts/msd_phase12_designs.py --check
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
DESIGNS_DIR = ROOT / "data" / "msd_triorthogonal" / "phase12" / "designs"

MAIN_NAME = "uuv_rm2_l15_r6_hyper14_c86_s0_55904_9632.json"
COPY0_NAME = "control_copy0_55904_9632.json"
CTRL_R36_NAME = "control_localized_r36_copy0_55744_9792.json"

# GF(2^14) = F_2[x] / (x^14 + x^5 + x^3 + x + 1); G43 = 3505 has multiplicative order 43.
GF14_POLY = 0x402B
G43 = 3505
FROB_EXP = 7  # y -> y^(2^7) = y^128 has order 2 on GF(2^14)

# Least low-14-bit element of each G-orbit of R = Z(f) \ P on half x_14 = 0 (34 orbits) and half x_14 = 1 (24 orbits).
R_HALF0_ORBIT_MIN = [
    6, 10, 11, 20, 24, 27, 29, 30, 31, 33, 40, 47, 48, 49, 52, 53, 68,
    69, 73, 74, 83, 91, 93, 106, 116, 120, 146, 162, 225, 239, 241, 274, 290, 331,
]
R_HALF1_ORBIT_MIN = [
    1, 2, 4, 8, 10, 13, 15, 23, 24, 25, 31, 32, 33, 35, 40, 51, 53, 55, 64, 85, 86, 88, 92, 105,
]

# 160 non-pivot points of R moved to P for the L = 15, r = 6 positive control (r_R = 36, h = 0).
CTRL_R36_EXTRA_P = [
    15861, 15870, 15874, 15885, 15888, 15911, 15928, 15939, 15948, 15961,
    15970, 15974, 15988, 15991, 15993, 16008, 16014, 16020, 16039, 16042,
    16050, 16052, 16071, 16073, 16086, 16092, 16093, 16095, 16096, 16102,
    16106, 16122, 16131, 16137, 16138, 16147, 16156, 16170, 16178, 16185,
    16187, 16197, 16216, 16222, 16223, 16225, 16235, 16237, 16257, 16260,
    16271, 16277, 16295, 16297, 16300, 16304, 16311, 16313, 16314, 16316,
    16322, 16324, 16327, 16329, 16332, 16340, 16358, 16365, 16373, 16379,
    31213, 31231, 31235, 31246, 31267, 31293, 31355, 31357, 31370, 31417,
    31425, 31439, 31487, 31490, 31504, 31511, 31525, 31532, 31540, 31564,
    31575, 31585, 31588, 31595, 31606, 31610, 31611, 31615, 31625, 31626,
    31632, 31646, 31658, 31659, 31677, 31678, 31680, 31682, 31714, 31731,
    31738, 31766, 31770, 31797, 31798, 31805, 31821, 31826, 31837, 31858,
    31889, 31904, 31914, 31916, 31944, 31953, 31988, 31997, 32000, 32046,
    32059, 32068, 32115, 32117, 32118, 32131, 32157, 32161, 32163, 32165,
    32172, 32194, 32209, 32229, 32230, 32245, 32247, 32253, 32270, 32271,
    32286, 32301, 32307, 32312, 32319, 32359, 32361, 32411, 32440, 32441,
]

# Affine 3-flat inside P: 113 ^ {0, 240} ^ {0, 337} ^ {0, 2108}.
WITNESS_3FLAT = [113, 129, 288, 464, 2125, 2237, 2332, 2540]

COPY_RULES = {
    "alternate": "orbits of P in each half in increasing order of least element; odd index on copy 1",
    "copy0": "every point on copy 0",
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


def gf_pow(a: int, e: int, bits: int, poly: int) -> int:
    r = 1
    while e:
        if e & 1:
            r = gf_mul(r, a, bits, poly)
        a = gf_mul(a, a, bits, poly)
        e >>= 1
    return r


def frob_power(x: int, exp: int, bits: int, poly: int) -> int:
    y = x
    for _ in range(exp):
        y = gf_mul(y, y, bits, poly)
    return y


def orbit(x: int, bits: int, poly: int, g: int, frob_exp: int = 1) -> list[int]:
    """Orbit of x in GF(2^bits) under multiplication by g and frob_exp-fold Frobenius."""
    seen = {x}
    stack = [x]
    while stack:
        u = stack.pop()
        imgs = [gf_mul(u, g, bits, poly)]
        if frob_exp > 0:
            imgs.append(frob_power(u, frob_exp, bits, poly))
        for v in imgs:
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


def localization_poly_truth_and_anf() -> tuple[list[int], list[int]]:
    """Compute f(x) in RM(4, 15) and its sorted ANF monomial list.

    h_loc(x_14, y) = Tr_14(y^43) + Tr_7(y^645) + Tr_7(y^1161) + x_14 * Tr_7(y^129)
    f(x) = 1 + h_loc(x), so Z(f) = {x : f(x) = 0} = {x : h_loc(x) = 1}.
    """
    bits = 14
    m14 = (1 << bits) - 1
    n_half = 1 << bits
    n_all = 1 << 15

    # Verify generator and field primitive polynomial
    if gf_pow(2, m14, bits, GF14_POLY) != 1:
        raise RuntimeError("GF14_POLY is not primitive")
    for q in (3, 43, 127):
        if gf_pow(2, m14 // q, bits, GF14_POLY) == 1:
            raise RuntimeError("GF14_POLY failed primitivity check")
    if gf_pow(G43, 43, bits, GF14_POLY) != 1 or G43 == 1:
        raise RuntimeError("G43 does not have order 43")

    exp_tbl = [0] * m14
    log_tbl = [-1] * n_half
    x = 1
    for i in range(m14):
        exp_tbl[i] = x
        log_tbl[x] = i
        x = gf_mul(x, 2, bits, GF14_POLY)

    def trace_k(y: int, k: int) -> int:
        acc = 0
        cur = y
        for _ in range(k):
            acc ^= cur
            cur = gf_mul(cur, cur, bits, GF14_POLY)
        if acc not in (0, 1):
            raise RuntimeError(f"subfield trace value {acc} not in F_2")
        return acc

    def eval_term(d: int, sz: int) -> list[int]:
        out = [0] * n_half
        for y in range(1, n_half):
            yd = exp_tbl[(log_tbl[y] * d) % m14]
            out[y] = trace_k(yd, sz)
        return out

    t43 = eval_term(43, 14)
    t645 = eval_term(645, 7)
    t1161 = eval_term(1161, 7)
    t129 = eval_term(129, 7)

    f_vals = [0] * n_all
    for y in range(n_half):
        base = t43[y] ^ t645[y] ^ t1161[y]
        f_vals[y] = 1 ^ base
        f_vals[n_half + y] = 1 ^ base ^ t129[y]

    # Fast Mobius transform over F_2^15 to obtain the exact ANF monomials of f
    anf = list(f_vals)
    for b in range(15):
        step = 1 << b
        period = step << 1
        for start in range(0, n_all, period):
            for off in range(step):
                anf[start + step + off] ^= anf[start + off]

    mons = [m for m, coeff in enumerate(anf) if coeff]
    if not mons or max(m.bit_count() for m in mons) > 4:
        raise RuntimeError("localization polynomial degree exceeds 4")
    return f_vals, mons


def orbit_tables(f_vals: list[int]) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    """Partition Z(f) into G-orbits and split into (P_orbits, R_orbits)."""
    z_pts = [x for x, v in enumerate(f_vals) if v == 0]
    if len(z_pts) != 13072:
        raise RuntimeError(f"unexpected |Z(f)| = {len(z_pts)}")
    z_set = set(z_pts)

    r_mins_by_half = {0: set(R_HALF0_ORBIT_MIN), 1: set(R_HALF1_ORBIT_MIN)}
    if R_HALF0_ORBIT_MIN != sorted(R_HALF0_ORBIT_MIN) or R_HALF1_ORBIT_MIN != sorted(R_HALF1_ORBIT_MIN):
        raise RuntimeError("R orbit minima must be strictly sorted")

    seen: set[int] = set()
    all_orbs: list[tuple[int, int, list[int]]] = []
    for p in z_pts:
        if p in seen:
            continue
        half = p >> 14
        lo = p & 0x3FFF
        orb_lo = orbit(lo, 14, GF14_POLY, G43, FROB_EXP)
        pts = [(half << 14) | e for e in orb_lo]
        if any(q not in z_set for q in pts):
            raise RuntimeError("Z(f) is not invariant under G")
        if seen & set(pts):
            raise RuntimeError("orbits overlap")
        seen |= set(pts)
        all_orbs.append((half, orb_lo[0], pts))

    p_orbs: list[dict[str, Any]] = []
    r_orbs: list[dict[str, Any]] = []
    matched_r: dict[int, set[int]] = {0: set(), 1: set()}
    for half in (0, 1):
        half_orbs = sorted((mn, pts) for h, mn, pts in all_orbs if h == half)
        p_idx = 0
        r_idx = 0
        for mn, pts in half_orbs:
            if mn in r_mins_by_half[half]:
                matched_r[half].add(mn)
                r_orbs.append({"half": half, "min": mn, "index": r_idx, "points": pts})
                r_idx += 1
            else:
                p_orbs.append({"half": half, "min": mn, "index": p_idx, "points": pts})
                p_idx += 1

    if matched_r[0] != r_mins_by_half[0] or matched_r[1] != r_mins_by_half[1]:
        raise RuntimeError("not all declared R orbit minima matched Z(f) orbits")
    return p_orbs, r_orbs


def build_main(rule: str, f_vals: list[int], loc_mons: list[int]) -> dict[str, Any]:
    if rule not in COPY_RULES:
        raise ValueError(f"unknown copy rule {rule!r}")
    L, r, fb = 15, 6, 14
    p_orbs, r_orbs = orbit_tables(f_vals)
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
    dim_b = sum(comb(L, i) for i in range(3))
    if k != 9632 or n_loc_base != 3440:
        raise RuntimeError(f"unexpected (k, |R|) = ({k}, {n_loc_base})")
    if not is_affine_flat(WITNESS_3FLAT, 3) or any(p not in copy_of for p in WITNESS_3FLAT):
        raise RuntimeError("witness is not an affine 3-flat inside P")

    p_h0 = [e["min"] for e in p_orbs if e["half"] == 0]
    p_h1 = [e["min"] for e in p_orbs if e["half"] == 1]
    return {
        "schema": "msd_phase12_design_v1",
        "family": "uuv_rm2",
        "L": L,
        "r": r,
        "s": 0,
        "symmetry": "hyperplane_C43_semidirect_C2",
        "aut_field_bits": fb,
        "gf_poly": GF14_POLY,
        "aut_mul_g": G43,
        "aut_frobenius": FROB_EXP,
        "loc_max_deg": 4,
        "loc_trace_terms": ["1", "Tr_14(y^43)", "Tr_7(y^645)", "Tr_7(y^1161)", "x_14*Tr_7(y^129)"],
        "loc_zero_set_size": k + n_loc_base,
        "loc_monomials": loc_mons,
        "R_half0_orbit_min_elements": R_HALF0_ORBIT_MIN,
        "R_half1_orbit_min_elements": R_HALF1_ORBIT_MIN,
        "P_half0_orbit_min_elements": p_h0,
        "P_half1_orbit_min_elements": p_h1,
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
        "r_loc_checks": (dim_a - k) - dim_b,
        "target_d": 8,
        "points_P": points,
        "copies_h_bits": "".join(str(copy_of[p]) for p in points),
        "double_puncture_Q": [],
        "witness_flat_F": WITNESS_3FLAT,
    }


def build_ctrl_r36(f_vals: list[int], loc_mons: list[int]) -> dict[str, Any]:
    L, r = 15, 6
    p_orbs, r_orbs = orbit_tables(f_vals)
    r_set = {p for e in r_orbs for p in e["points"]}
    extra = set(CTRL_R36_EXTRA_P)
    if len(extra) != 160 or not extra.issubset(r_set):
        raise RuntimeError("CTRL_R36_EXTRA_P must be 160 distinct points of R")
    points = sorted({p for e in p_orbs for p in e["points"]} | extra)
    k = len(points)
    n_loc_base = len(r_set) - len(extra)
    dim_a = sum(comb(L, i) for i in range(r + 1))
    dim_b = sum(comb(L, i) for i in range(3))
    if k != 9792 or n_loc_base != 3280:
        raise RuntimeError(f"unexpected control (k, |R|) = ({k}, {n_loc_base})")
    if not is_affine_flat(WITNESS_3FLAT, 3) or not set(WITNESS_3FLAT).issubset(set(points)):
        raise RuntimeError("witness flat not inside control P")
    return {
        "schema": "msd_phase12_design_v1",
        "family": "uuv_rm2",
        "L": L,
        "r": r,
        "s": 0,
        "symmetry": "none",
        "loc_max_deg": 4,
        "loc_trace_terms": ["1", "Tr_14(y^43)", "Tr_7(y^645)", "Tr_7(y^1161)", "x_14*Tr_7(y^129)"],
        "loc_zero_set_size": k + n_loc_base,
        "loc_monomials": loc_mons,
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
        "r_loc_checks": (dim_a - k) - dim_b,
        "target_d": 8,
        "points_P": points,
        "copies_h_bits": "0" * k,
        "double_puncture_Q": [],
        "witness_flat_F": WITNESS_3FLAT,
    }


def render(obj: dict[str, Any]) -> str:
    return json.dumps(obj, indent=1) + "\n"


def expected_files() -> dict[str, bytes]:
    f_vals, loc_mons = localization_poly_truth_and_anf()
    return {
        MAIN_NAME: render(build_main("alternate", f_vals, loc_mons)).encode("utf-8"),
        COPY0_NAME: render(build_main("copy0", f_vals, loc_mons)).encode("utf-8"),
        CTRL_R36_NAME: render(build_ctrl_r36(f_vals, loc_mons)).encode("utf-8"),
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
