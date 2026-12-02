"""Randomised search for one-copy four-block designs with a = 1 (docs/msd_triorthogonal_four_block_note.md).

A design is (L, removed 4-flats, Z, h_1, h_2): S = F_2^L minus the flats (M points), Z a set of
points, h_1, h_2 functions in F = (quadratics on S)^perp.  Puncturing the four-block parent at the
copy b(p) = h_1(p) + 2 h_2(p) of every point p outside Z gives a pure-T factory with
k = M - |Z| and n = 3M + |Z|.  The rank-metric bound of the note forces |Z| >= 1 + C(L,2) + a,
where a counts the dual codewords inside Z; this script targets a = 1, |Z| = 2 + C(L,2):

* ``--extra 0``: Z = supp(z) for a codeword z of F of weight 2 + C(L,2) (L = 4, 5 mod 4: 8, 9, ..);
* ``--extra 1``: Z = supp(z) plus one point x, with |supp z| = 1 + C(L,2) (L = 6, 7, ..); the
  point x is chosen after (h_1, h_2) by scanning every candidate (the K of Z is a hyperplane of the
  K of supp z).

Each trial draws h_1, h_2 uniformly from F and tests the exact conditions (0)-(iv) of the note with
fast incremental arithmetic; a hit is re-checked by ``one_copy_design_conditions`` and by the exact
factory oracle before it is written.  Run with Python 3.12 through uv, for example

    uv run python scripts/search_msd_four_block.py --L 8 --extra 0 --seed 1 --out design.json
    uv run python scripts/search_msd_four_block.py --L 7 --flats 1 --extra 1 --seed 1 --out design.json
"""

from __future__ import annotations

import argparse
import json
import random
import time
from pathlib import Path

from qc_lab.msd_triorthogonal import (
    _Solver,
    _Span,
    design_punctures,
    flat_points,
    four_block_parent,
    four_block_points,
    gf2_rank,
    kernel_basis,
    one_copy_design_conditions,
    puncture,
    quadratic_functions,
    verify_pure_t_factory,
)


def random_flats(rng: random.Random, L: int, count: int) -> list[list[int]]:
    flats: list[list[int]] = []
    gone: set[int] = set()
    while len(flats) < count:
        dirs = [rng.randrange(1, 1 << L) for _ in range(4)]
        if gf2_rank(dirs) != 4:
            continue
        pts = flat_points(L, [0, *dirs])
        offset = rng.randrange(1 << L)
        pts = {p ^ offset for p in pts}
        if pts & gone:
            continue
        flats.append([min(pts), *dirs])
        gone |= pts
    return flats


class Search:
    def __init__(self, L: int, flats: list[list[int]], extra: int, rng: random.Random) -> None:
        self.L, self.flats, self.extra, self.rng = L, flats, extra, rng
        self.pts = four_block_points(L, flats)
        self.M = len(self.pts)
        self.quad = quadratic_functions(self.pts, L)
        if gf2_rank(self.quad) != len(self.quad):
            raise ValueError("quadratics are dependent on S; choose fewer flats")
        self.lin = self.quad[1 : L + 1]
        self.fbasis = kernel_basis(self.quad, self.M)
        self.zsize = 2 + L * (L - 1) // 2
        self.wz = self.zsize - extra
        if self.wz % 2:
            raise ValueError("codeword weights are even: use --extra 1 for this L")

    # ---- helpers on truth tables over the point indices
    def restrict(self, idx: list[int]) -> list[int]:
        return [sum(1 << t for t, i in enumerate(idx) if f >> i & 1) for f in self.quad]

    def function_of(self, comb: int) -> int:
        v = 0
        for m, f in enumerate(self.quad):
            if comb >> m & 1:
                v ^= f
        return v

    def codeword_support(self) -> list[int]:
        """Index set of a random weight-wz codeword of F with no other dual codeword inside it."""
        while True:
            U = self.rng.sample(range(self.M), min(self.M, self.wz + 10 + self.rng.randrange(8)))
            ker = kernel_basis(self.restrict(U), len(U))
            for _ in range(200):
                c = 0
                for vec in ker:
                    if self.rng.random() < 0.5:
                        c ^= vec
                if c.bit_count() == self.wz:
                    idx = sorted(U[t] for t in range(len(U)) if c >> t & 1)
                    if gf2_rank(self.restrict(idx)) == self.wz - 1:
                        return idx

    def phi(self, q: int, h: tuple[int, int]) -> int:
        out = 0
        for s in range(2):
            qh = q & h[s]
            for i, x in enumerate(self.lin):
                if (qh & x).bit_count() & 1:
                    out |= 1 << (s * self.L + i)
        return out

    def emat(self, g: int, u: int) -> int:
        return (u if g & 1 else 0) | ((u if g & 2 else 0) << self.L)

    def rank_le_one(self, m: int) -> bool:
        u1, u2 = m & ((1 << self.L) - 1), m >> self.L
        return u1 == 0 or u2 == 0 or u1 == u2

    def random_h(self) -> int:
        v = 0
        for vec in self.fbasis:
            if self.rng.random() < 0.5:
                v ^= vec
        return v

    # ---- one Z sample, many (h1, h2) trials
    def run_z(self, trials: int) -> tuple[list[int], tuple[int, int]] | None:
        L = self.L
        zidx = self.codeword_support()
        solver = _Solver(self.restrict(zidx))
        k0 = [self.function_of(c) for c in solver.kernel]  # quadratics vanishing on supp z
        k0 = list(_Span(k0).pivots.values())
        if len(k0) != L + self.extra:
            return None
        pair_w = {}
        for a in range(len(zidx)):
            for b in range(a + 1, len(zidx)):
                pair_w[(zidx[a], zidx[b])] = self.function_of(solver.solve((1 << a) | (1 << b)))
        zset = set(zidx)
        cand = [i for i in range(self.M) if i not in zset]
        if self.extra:
            k0val = [[q >> i & 1 for i in range(self.M)] for q in k0]
            cand = [i for i in cand if any(row[i] for row in k0val)]
        for _ in range(trials):
            h = (self.random_h(), self.random_h())
            phik0 = [self.phi(q, h) for q in k0]
            if not self.extra:
                span = _Span(phik0)
                elems = [0]
                for v in phik0:
                    elems += [e ^ v for e in elems]
                if span.dim != L or any(m and self.rank_le_one(m) for m in elems):
                    continue
                if self.pairs_ok(pair_w, h, span, None, k0, None):
                    return [self.pts[i] for i in zidx], h
                continue
            # extra point: K = {q in K0 : q(x) = 0}; scan x
            img = [0] * (1 << (L + 1))
            bad_combos = []
            for c in range(1, 1 << (L + 1)):
                low = c & -c
                img[c] = img[c ^ low] ^ phik0[low.bit_length() - 1]
                if self.rank_le_one(img[c]):
                    bad_combos.append(c)
            for x in cand:
                vmask = sum(1 << t for t in range(L + 1) if k0val[t][x])
                if any(not (c & vmask).bit_count() & 1 for c in bad_combos):
                    continue
                piv = (vmask & -vmask).bit_length() - 1
                kphi = [phik0[t] ^ (phik0[piv] if k0val[t][x] else 0) for t in range(L + 1) if t != piv]
                span = _Span(kphi)
                if not self.pairs_ok(pair_w, h, span, x, k0, (piv, phik0)):
                    continue
                base = phik0[piv]  # Phi of the quadratic that is 1 at x and 0 on supp z
                if base in span:
                    continue
                xp = self.pts[x]
                zpts = {self.pts[i] for i in zidx} | {xp}
                if any(base ^ self.emat(g, xp ^ p) in span for g in (1, 2, 3) for p in self.pts if p not in zpts):
                    continue
                return sorted([self.pts[i] for i in zidx] + [xp]), h
        return None

    def pairs_ok(self, pair_w, h, span, x, k0, extra) -> bool:
        for (i, j), w in pair_w.items():
            base = self.phi(w, h)
            if extra is not None and w >> x & 1:
                base ^= extra[1][extra[0]]
            u = self.pts[i] ^ self.pts[j]
            for g in range(4):
                if base ^ self.emat(g, u) in span:
                    return False
        return True


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--L", type=int, required=True)
    ap.add_argument("--flats", type=int, default=0, help="number of random disjoint 4-flats to remove")
    ap.add_argument("--extra", type=int, choices=(0, 1), required=True)
    ap.add_argument("--trials", type=int, default=200_000, help="(h1, h2) trials per Z sample")
    ap.add_argument("--zsamples", type=int, default=50)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    flats = random_flats(rng, args.L, args.flats)
    search = Search(args.L, flats, args.extra, rng)
    t0 = time.perf_counter()
    for zi in range(args.zsamples):
        hit = search.run_z(args.trials)
        print(f"Z sample {zi}: {'hit' if hit else 'none'} after {time.perf_counter() - t0:.1f} s", flush=True)
        if hit is None:
            continue
        z, h = hit
        h1 = [search.pts[i] for i in range(search.M) if h[0] >> i & 1]
        h2 = [search.pts[i] for i in range(search.M) if h[1] >> i & 1]
        cond = one_copy_design_conditions(args.L, flats, z, h1, h2)
        J = design_punctures(args.L, flats, z, h1, h2)
        rows, kept = puncture(four_block_parent(args.L, flats), 4 * search.M, J)
        res = verify_pure_t_factory(rows, len(J), len(kept))
        ok = cond["d_ge_3_predicted"] and res["moments_ok"] and res["d_ge_3"] and res["outputs_independent_mod_checks"]
        print(f"[[{len(kept)},{len(J)},3]] conditions={cond['d_ge_3_predicted']} oracle d>=3={res['d_ge_3']}")
        if not ok:
            raise RuntimeError("search hit failed the exact re-check")
        zsup = cond["dual_codeword_supports"][0]
        design = {"L": args.L, "removed_flats": flats, "Z": z, "h1_points": h1, "h2_points": h2, "J": J,
                  "z_support": zsup, "extra_points": [p for p in z if p not in zsup],
                  "search": {"script": "scripts/search_msd_four_block.py", "seed": args.seed,
                             "flats": args.flats, "extra": args.extra}}
        Path(args.out).write_text(json.dumps(design, indent=1) + "\n")
        return
    raise SystemExit("no design found")


if __name__ == "__main__":
    main()
