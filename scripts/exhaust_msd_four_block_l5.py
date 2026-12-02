"""Exhaustive one-copy design search on the L = 5 four-block parent (S = F_2^5, M = 32).

Section 5 of docs/msd_triorthogonal_four_block_note.md.  A design (Z, h_1, h_2) gives
k = 32 - |Z| and n = 96 + |Z|; by Corollary 1, |Z| >= 11 + a.  Only the quadratic parts H_s of
h_s matter (q x_i lies in RM(3,5) = RM(1,5)^perp), so (H_1, H_2) ranges over all 2^20 pairs of
alternating forms, and the conditions are AGL(5,2)-equivariant.  For |Z| <= 15 every nonzero u is a
difference of two points outside Z, so conditions (0) and (i) of Theorem 1 hold iff H_1, H_2 and
H_1 + H_2 are each injective on K.

Cases:
  W12  |Z| = 12, a = 1, Z = supp(x0 x1 + x2 x3)  (every weight-12 word of RM(2,5) is affinely
       equivalent to it, by Dickson's theorem);
  F8   |Z| = 12, Z = the 3-flat {p < 8} plus 4 points, one per orbit of the flat's affine stabiliser;
  A0   |Z| = 11, a = 0 (no 3-flat inside Z): random samples.
Before the exhaustive runs the fast path is validated: on random (Z, H_1, H_2) with |Z| in 11..15 its
violation counts and verdict must equal ``one_copy_design_conditions``, and exhaustively found
positive designs at |Z| = 14, 15 (k = 18, 17) must be distance-3 factories under the exact oracle.

    uv run python scripts/exhaust_msd_four_block_l5.py --out data/msd_triorthogonal/l5_exhaustive.json
"""

from __future__ import annotations

import argparse
import itertools
import json
import random
import time
from pathlib import Path

from qc_lab.msd_triorthogonal import (
    _Solver,
    _Span,
    design_punctures,
    four_block_parent,
    gf2_rank,
    one_copy_design_conditions,
    puncture,
    quadratic_functions,
    verify_pure_t_factory,
)

L = 5
P = 1 << L
PTS = list(range(P))
QUAD = quadratic_functions(PTS, L)  # 1, x_0..x_4, x_i x_j: as functions of the point index
LIN = QUAD[1 : L + 1]
MONO = [LIN[i] & LIN[j] for i in range(L) for j in range(i + 1, L)]  # the 10 quadratic monomials


def h_function(hmask: int) -> int:
    v = 0
    for t, mono in enumerate(MONO):
        if hmask >> t & 1:
            v ^= mono
    return v


HFUN = [h_function(h) for h in range(1 << 10)]


def phi_row(q: int, h: int) -> int:
    qh = q & h
    return sum(1 << i for i, x in enumerate(LIN) if (qh & x).bit_count() & 1)


def phi_table(q: int) -> list[int]:
    """phi_row(q, HFUN[h]) for all 1024 h, by linearity in h (one XOR per entry)."""
    by_mono = [phi_row(q, mono) for mono in MONO]
    table = [0] * (1 << 10)
    for h in range(1, 1 << 10):
        low = h & -h
        table[h] = table[h ^ low] ^ by_mono[low.bit_length() - 1]
    return table


class Instance:
    """Everything about Z that does not depend on (H_1, H_2)."""

    def __init__(self, z_points: list[int]) -> None:
        self.Z = sorted(z_points)
        zset = set(self.Z)
        self.outside = [p for p in PTS if p not in zset]
        restr = [sum(1 << t for t, z in enumerate(self.Z) if f >> z & 1) for f in QUAD]
        self.a = len(self.Z) - gf2_rank(restr)
        solver = _Solver(restr)

        def fn(comb: int) -> int:
            return _xor(f for m, f in enumerate(QUAD) if comb >> m & 1)

        self.K = list(_Span(fn(c) for c in solver.kernel).pivots.values())
        self.singles = []
        for t, z in enumerate(self.Z):
            comb = solver.solve(1 << t)
            if comb is not None:
                self.singles.append((z, fn(comb)))
        self.pairs = []
        for x, y in itertools.combinations(range(len(self.Z)), 2):
            comb = solver.solve((1 << x) | (1 << y))
            if comb is not None:
                self.pairs.append((self.Z[x] ^ self.Z[y], fn(comb)))
        tables = [phi_table(q) for q in self.K]
        self.phi_k = [[tab[h] for tab in tables] for h in range(1 << 10)]
        self.good = [h for h in range(1 << 10) if gf2_rank(self.phi_k[h]) == len(self.K)]
        self.phi_s = [(z, phi_table(w)) for z, w in self.singles]
        self.phi_p = [(u, phi_table(w)) for u, w in self.pairs]

    def verdict(self, h1: int, h2: int) -> bool:
        good = set(self.good)
        if h1 not in good or h2 not in good or (h1 ^ h2) not in good:
            return False
        span = _Span(self.phi_k[h1][t] | self.phi_k[h2][t] << L for t in range(len(self.K)))

        def emat(g: int, u: int) -> int:
            return (u if g & 1 else 0) | ((u if g & 2 else 0) << L)

        for u, ph in self.phi_p:
            base = ph[h1] | ph[h2] << L
            if any(base ^ emat(g, u) in span for g in range(4)):
                return False
        for z, ph in self.phi_s:
            base = ph[h1] | ph[h2] << L
            if base in span:
                return False
            if any(base ^ emat(g, z ^ p) in span for g in (1, 2, 3) for p in self.outside):
                return False
        return True

    def exhaust(self) -> dict[str, object]:
        good = set(self.good)
        triangles = 0
        solutions = []
        for h1 in self.good:
            for h2 in self.good:
                if h2 > h1 and (h1 ^ h2) in good:  # (H_2, H_1) is the same design with blocks relabelled
                    triangles += 1
                    if self.verdict(h1, h2):
                        solutions.append([h1, h2])
        return {"Z": self.Z, "a": self.a, "dim_K": len(self.K), "injective_H": len(self.good),
                "triangles": triangles, "solutions": solutions}


def _xor(values) -> int:
    v = 0
    for x in values:
        v ^= x
    return v


def library_conditions(z_points: list[int], h1: int, h2: int) -> dict[str, object]:
    pts1 = [p for p in PTS if HFUN[h1] >> p & 1]
    pts2 = [p for p in PTS if HFUN[h2] >> p & 1]
    return one_copy_design_conditions(L, [], z_points, pts1, pts2)


def violation_counts(inst: Instance, h1: int, h2: int) -> tuple[bool, int, int, int]:
    """(H_1, H_2, H_1 + H_2 all injective on K; #(ii); #(iii); #(iv)) without short-circuiting."""
    good = set(inst.good)
    span = _Span(inst.phi_k[h1][t] | inst.phi_k[h2][t] << L for t in range(len(inst.K)))

    def emat(g: int, u: int) -> int:
        return (u if g & 1 else 0) | ((u if g & 2 else 0) << L)

    iii = sum(base ^ emat(g, u) in span for u, ph in inst.phi_p for base in [ph[h1] | ph[h2] << L] for g in range(4))
    ii = iv = 0
    for z, ph in inst.phi_s:
        base = ph[h1] | ph[h2] << L
        ii += base in span
        iv += sum(base ^ emat(g, z ^ p) in span for g in (1, 2, 3) for p in inst.outside)
    return (h1 in good and h2 in good and (h1 ^ h2) in good), ii, iii, iv


def validate(rng: random.Random, count: int, positive_samples: int) -> dict[str, int]:
    """Check the fast path against ``one_copy_design_conditions`` and the factory oracle.

    (1) On random (Z, H_1, H_2) with |Z| in 11..15 the injectivity shortcut must equal the library's
        (0)-and-(i), every violation count must be equal, and so must the verdicts.
    (2) Exhaustively found positive designs with |Z| in {14, 15} must be confirmed by the library
        and must give factories with d_Z >= 3 under the exact oracle.
    """
    for _ in range(count):
        z = rng.sample(PTS, rng.choice([11, 12, 13, 14, 15]))
        inst = Instance(z)
        if inst.good and rng.random() < 0.7:  # bias towards pairs that pass the injectivity filter
            h1, h2 = rng.choice(inst.good), rng.choice(inst.good)
        else:
            h1, h2 = rng.randrange(1 << 10), rng.randrange(1 << 10)
        inj_ok, ii, iii, iv = violation_counts(inst, h1, h2)
        lib = library_conditions(z, h1, h2)
        if inj_ok != (lib["injective"] and lib["rank_one_violations"] == 0) or \
                (ii, iii, iv) != (lib["ii_violations"], lib["iii_violations"], lib["iv_violations"]) or \
                inst.verdict(h1, h2) != lib["d_ge_3_predicted"]:
            raise RuntimeError(f"fast path and library differ on Z={sorted(z)} H=({h1},{h2})")
    confirmed = 0
    while confirmed < positive_samples:
        z = rng.sample(PTS, rng.choice([14, 15]))
        res = Instance(z).exhaust()
        for h1, h2 in res["solutions"][:2]:
            if not library_conditions(z, h1, h2)["d_ge_3_predicted"]:
                raise RuntimeError(f"library rejects the fast positive Z={sorted(z)} H=({h1},{h2})")
            pts1 = [p for p in PTS if HFUN[h1] >> p & 1]
            pts2 = [p for p in PTS if HFUN[h2] >> p & 1]
            J = design_punctures(L, [], z, pts1, pts2)
            rows, kept = puncture(four_block_parent(L), 4 * P, J)
            fac = verify_pure_t_factory(rows, len(J), len(kept))
            if not (fac["moments_ok"] and fac["outputs_independent_mod_checks"] and fac["d_ge_3"]):
                raise RuntimeError("a fast positive is not a distance-3 factory")
            confirmed += 1
    return {"instances_with_equal_counts": count, "positives_confirmed_by_oracle": confirmed}


def flat_orbits() -> list[tuple[tuple[int, ...], int]]:
    """4-subsets of the 24 points outside U = span(e0, e1, e2), up to the affine stabiliser of U."""
    def linear(cols):
        return lambda x: _xor(cols[j] for j in range(L) if x >> j & 1)

    e = [1 << i for i in range(L)]

    def swap(i, j):
        c = list(e)
        c[i], c[j] = e[j], e[i]
        return linear(c)

    def transvection(i, j):  # x_i += x_j
        c = list(e)
        c[j] = e[j] | e[i]
        return linear(c)

    gens = [swap(0, 1), swap(1, 2), transvection(0, 1), swap(3, 4), transvection(3, 4), transvection(0, 3),
            lambda x: x ^ 1]
    subsets = list(itertools.combinations(range(8, 32), 4))
    index = {s: i for i, s in enumerate(subsets)}
    parent = list(range(len(subsets)))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    for i, s in enumerate(subsets):
        for g in gens:
            img = tuple(sorted(g(x) for x in s))
            ri, rj = find(i), find(index[img])
            if ri != rj:
                parent[ri] = rj
    reps: dict[int, tuple[int, ...]] = {}
    sizes: dict[int, int] = {}
    for i, s in enumerate(subsets):
        r = find(i)
        reps.setdefault(r, s)
        sizes[r] = sizes.get(r, 0) + 1
    return sorted((reps[r], sizes[r]) for r in reps)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--out", required=True)
    ap.add_argument("--validate", type=int, default=3000)
    ap.add_argument("--positives", type=int, default=12)
    ap.add_argument("--a0-samples", type=int, default=2000)
    ap.add_argument("--seed", type=int, default=7)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    t0 = time.perf_counter()
    out: dict[str, object] = {"L": L, "seed": args.seed}
    out["validation"] = validate(rng, args.validate, args.positives)
    print("validation", out["validation"], flush=True)

    w12 = [p for p in PTS if ((p & 1) & (p >> 1 & 1)) ^ ((p >> 2 & 1) & (p >> 3 & 1))]
    out["W12"] = Instance(w12).exhaust()
    print("W12", {k: v for k, v in out["W12"].items() if k != "Z"}, flush=True)

    orbits = flat_orbits()
    if sum(size for _, size in orbits) != 10626:
        raise RuntimeError("orbit sizes do not add up to C(24, 4)")
    out["F8"] = []
    for rep, size in orbits:
        res = {"orbit_size": size, **Instance(list(range(8)) + list(rep)).exhaust()}
        out["F8"].append(res)
        print("F8", {k: v for k, v in res.items() if k != "Z"}, flush=True)

    flats3 = set()
    for dirs in itertools.combinations(range(1, P), 3):
        if gf2_rank(dirs) == 3:
            for o in range(P):
                pts = {o}
                for d in dirs:
                    pts |= {p ^ d for p in pts}
                flats3.add(frozenset(pts))
    a0 = {"samples": 0, "dim_K_5": 0, "with_injective_H": 0, "with_triangle": 0, "solutions": []}
    while a0["samples"] < args.a0_samples:
        z = sorted(rng.sample(PTS, 11))
        if any(f <= set(z) for f in flats3):
            continue
        res = Instance(z).exhaust()
        a0["samples"] += 1
        a0["dim_K_5"] += res["dim_K"] == 5
        a0["with_injective_H"] += res["injective_H"] > 0
        a0["with_triangle"] += res["triangles"] > 0
        if res["solutions"]:
            a0["solutions"].append({"Z": z, "solutions": res["solutions"][:3]})
    out["A0"] = a0
    print("A0", a0, flush=True)
    out["seconds"] = round(time.perf_counter() - t0, 1)
    Path(args.out).write_text(json.dumps(out, indent=1) + "\n")


if __name__ == "__main__":
    main()
