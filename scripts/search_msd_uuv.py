"""Search for one-copy distance-4 designs on the (u | u+v) parent (docs/msd_triorthogonal_uuv_d4_note.md).

``random`` (the method that produced the committed L = 12 designs): a local search over the
punctured point set P (|P| = k) of F_2^L keeps P independent for A = RM(r, L), the syndromes
sigma(z) of the points z outside P nonzero, and accepts a swap of one point of P with one point
outside when the number of collisions sigma(z) = sigma(w) does not grow; then copies h are drawn
uniformly at random until the screening conditions (C2) and (C3) of the note hold.  All draws come
from one ``random.Random(seed)`` stream, so a run is reproducible.
``points`` and ``copies`` (not used for the committed designs): the same point search alone, and a
SAT encoding of (C2) and (C3) with XOR constraints for CryptoMiniSat (optional dependency
``pycryptosat``).

A hit is only a screened design; it must be certified with ``scripts/certify_msd_uuv.py``.

    uv run python scripts/search_msd_uuv.py random --L 12 --r 5 --k 1566 --seed 3 --iters 300 --trials 400 --out design.json
    uv run python scripts/search_msd_uuv.py random --L 12 --r 5 --k 1562 --seed 1 --iters 0 --trials 400 --out design.json
"""

from __future__ import annotations

import argparse
import json
import random
import time
from collections import Counter, defaultdict
from pathlib import Path

from qc_lab.msd_triorthogonal import kernel_basis


def one(x: int) -> int:
    return 1 | (x << 1)


def parity(v: int) -> int:
    return v.bit_count() & 1


class Setup:
    def __init__(self, L: int, r: int):
        self.L, self.r = L, r
        self.M = 1 << L
        monos = [s for s in range(self.M) if s.bit_count() <= r]
        self.dimA = len(monos)
        self.mono_at = [sum(1 << i for i, s in enumerate(monos) if x & s == s) for x in range(self.M)]

    def sigma(self, P: list[int]):
        """(Z, sigma, independent) for the point set P."""
        Pset = set(P)
        Z = [x for x in range(self.M) if x not in Pset]
        AP = kernel_basis([self.mono_at[p] for p in P], self.dimA)
        indep = len(AP) == self.dimA - len(P)
        sig = {z: sum(parity(c & self.mono_at[z]) << i for i, c in enumerate(AP)) for z in Z}
        return Z, sig, indep

    def dual_eval(self, P: list[int], Z: list[int]) -> dict[int, int]:
        """lambda(z): bit j = a'_j(z) for functions a'_j of A with a'_j(p_i) = delta_ij."""
        n = len(P)
        rows = [self.mono_at[p] for p in P]
        piv: list[tuple[int, int]] = []
        for rv in rows:
            for col, prv in piv:
                if rv >> col & 1:
                    rv ^= prv
            if not rv:
                raise ValueError("P is dependent")
            col = rv.bit_length() - 1
            piv = [(c2, prv ^ rv) if prv >> col & 1 else (c2, prv) for c2, prv in piv]
            piv.append((col, rv))
        cols = [c for c, _ in piv]
        a = [sum((rows[i] >> c & 1) << t for t, c in enumerate(cols)) for i in range(n)]
        b = [1 << i for i in range(n)]
        for col in range(n):
            pr = next(i for i in range(col, n) if a[i] >> col & 1)
            a[col], a[pr] = a[pr], a[col]
            b[col], b[pr] = b[pr], b[col]
            for i in range(n):
                if i != col and a[i] >> col & 1:
                    a[i] ^= a[col]
                    b[i] ^= b[col]
        coeff = []
        for j in range(n):
            v = 0
            for t in range(n):
                if b[t] >> j & 1:
                    v |= 1 << cols[t]
            coeff.append(v)
        return {z: sum(parity(c & self.mono_at[z]) << j for j, c in enumerate(coeff)) for z in Z}


def collision_score(st: Setup, P: list[int]) -> int:
    _, sig, indep = st.sigma(P)
    if not indep:
        return 10**9
    c = Counter(sig.values())
    return 1000 * c.get(0, 0) + sum(v * (v - 1) // 2 for v in c.values())


def search_points(st: Setup, k: int, seed: int, iters: int) -> tuple[list[int], int]:
    rng = random.Random(seed)
    P = sorted(rng.sample(range(st.M), k))
    s = collision_score(st, P)
    while s >= 10**9:
        P = sorted(rng.sample(range(st.M), k))
        s = collision_score(st, P)
    inP = set(P)
    for _ in range(iters):
        if s == 0:
            break
        i = rng.randrange(k)
        y = rng.randrange(st.M)
        while y in inP:
            y = rng.randrange(st.M)
        Pn = sorted(P[:i] + P[i + 1:] + [y])
        sn = collision_score(st, Pn)
        if sn <= s:
            inP.discard(P[i])
            inP.add(y)
            P, s = Pn, sn
    return P, s


def conditions(P: list[int], Z: list[int], sig: dict[int, int]):
    bysig: dict[int, list[int]] = defaultdict(list)
    for z in Z:
        bysig[sig[z]].append(z)
    if 0 in bysig:
        raise ValueError("a point outside P has zero syndrome")
    pone = [one(p) for p in P]
    pairs = []
    for zs in bysig.values():
        for a in range(len(zs)):
            for b in range(a + 1, len(zs)):
                z, w = zs[a], zs[b]
                ts = (0, one(z), one(w), one(z) ^ one(w))
                forbidden = set(ts) | {po ^ t for po in pone for t in ts}
                pairs.append((z, w, forbidden))
    triples = []
    sigs = sorted(bysig)
    sset = set(sigs)
    for i, s1 in enumerate(sigs):
        for s2 in sigs[i + 1:]:
            s3 = s1 ^ s2
            if s3 in sset and s3 > s2:
                triples += [(z, w, u) for z in bysig[s1] for w in bysig[s2] for u in bysig[s3]]
    return pairs, triples


def solve_copies(st: Setup, P: list[int], time_limit: int) -> list[int] | None:
    import pycryptosat

    Z, sig, indep = st.sigma(P)
    if not indep:
        raise ValueError("P is dependent")
    lam = st.dual_eval(P, Z)
    pairs, triples = conditions(P, Z, sig)
    k, nb = len(P), st.L + 1
    s = pycryptosat.Solver(threads=1, time_limit=time_limit)
    nv = k
    ubit = {}
    for z in Z:
        for b in range(nb):
            nv += 1
            ubit[z, b] = nv
            s.add_xor_clause([nv] + [j + 1 for j in range(k) if lam[z] >> j & 1 and one(P[j]) >> b & 1], False)
    for z, w, u in triples:
        ys = []
        for phi in kernel_basis([one(z), one(w), one(u)], nb):
            nv += 1
            s.add_xor_clause([nv] + [ubit[x, b] for x in (z, w, u) for b in range(nb) if phi >> b & 1], False)
            ys.append(nv)
        s.add_clause(ys)
    for z, w, forbidden in pairs:
        vb = []
        for b in range(nb):
            nv += 1
            s.add_xor_clause([nv, ubit[z, b], ubit[w, b]], False)
            vb.append(nv)
        for f in forbidden:
            s.add_clause([-vb[b] if f >> b & 1 else vb[b] for b in range(nb)])
    sat, sol = s.solve()
    if not sat:
        return None
    return [1 if sol[j + 1] else 0 for j in range(k)]


def screen_violations(P: list[int], Z: list[int], lam: dict[int, int], pairs, triples, h: list[int]) -> int:
    """Number of violated screening conditions (C2) and (C3) for the copies h."""
    onep = [one(p) for p in P]
    hm = sum(1 << j for j in range(len(P)) if h[j])
    mu = {}
    for z in Z:
        bits = lam[z] & hm
        v = 0
        while bits:
            low = bits & -bits
            v ^= onep[low.bit_length() - 1]
            bits ^= low
        mu[z] = v
    bad = sum((mu[z] ^ mu[w]) in forbidden for z, w, forbidden in pairs)
    for z, w, u in triples:
        v = mu[z] ^ mu[w] ^ mu[u]
        a, b, c = one(z), one(w), one(u)
        if v in (0, a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c):
            bad += 1
    return bad


def search_random(st: Setup, k: int, seed: int, iters: int, trials: int) -> tuple[list[int], list[int] | None, int]:
    """Point search, then random copies, from one random stream.  Returns (P, h or None, trials used)."""
    rng = random.Random(seed)
    P = sorted(rng.sample(range(st.M), k))
    s = collision_score(st, P)
    inP = set(P)
    for _ in range(iters):
        if s == 0:
            break
        i = rng.randrange(k)
        y = rng.randrange(st.M)
        while y in inP:
            y = rng.randrange(st.M)
        Pn = sorted(P[:i] + P[i + 1:] + [y])
        sn = collision_score(st, Pn)
        if sn <= s:
            inP.discard(P[i])
            inP.add(y)
            P, s = Pn, sn
    Z, sig, indep = st.sigma(P)
    if not indep or s >= 1000:
        return P, None, 0
    pairs, triples = conditions(P, Z, sig)
    lam = st.dual_eval(P, Z)
    for trial in range(trials):
        h = [rng.randrange(2) for _ in P]
        if screen_violations(P, Z, lam, pairs, triples, h) == 0:
            return P, h, trial + 1
    return P, None, trials


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p1 = sub.add_parser("points")
    p1.add_argument("--L", type=int, required=True)
    p1.add_argument("--r", type=int, required=True)
    p1.add_argument("--k", type=int, required=True)
    p1.add_argument("--seed", type=int, default=1)
    p1.add_argument("--iters", type=int, default=8000)
    p1.add_argument("--out", type=Path, required=True)
    p0 = sub.add_parser("random")
    p0.add_argument("--L", type=int, required=True)
    p0.add_argument("--r", type=int, required=True)
    p0.add_argument("--k", type=int, required=True)
    p0.add_argument("--seed", type=int, required=True)
    p0.add_argument("--iters", type=int, default=300)
    p0.add_argument("--trials", type=int, default=400)
    p0.add_argument("--out", type=Path, required=True)
    p2 = sub.add_parser("copies")
    p2.add_argument("points_file", type=Path)
    p2.add_argument("--time-limit", type=int, default=1800)
    p2.add_argument("--out", type=Path, required=True)
    args = ap.parse_args()
    t0 = time.time()
    if args.cmd == "random":
        st = Setup(args.L, args.r)
        P, h, used = search_random(st, args.k, args.seed, args.iters, args.trials)
        if h is None:
            print(f"no screened design after {used} draws of copies ({time.time() - t0:.0f}s)")
            return
        args.out.write_text(json.dumps({"family": "uuv", "L": args.L, "r": args.r, "points": P, "copies": h},
                                       separators=(",", ":")) + "\n")
        print(f"screened design after {used} draws of copies written to {args.out} ({time.time() - t0:.0f}s)")
    elif args.cmd == "points":
        st = Setup(args.L, args.r)
        P, s = search_points(st, args.k, args.seed, args.iters)
        args.out.write_text(json.dumps({"L": args.L, "r": args.r, "points": P, "collision_score": s}) + "\n")
        print(f"k={args.k} collision score {s} ({time.time() - t0:.0f}s)")
    else:
        d = json.loads(args.points_file.read_text())
        st = Setup(d["L"], d["r"])
        h = solve_copies(st, sorted(d["points"]), args.time_limit)
        if h is None:
            print(f"no copies found ({time.time() - t0:.0f}s)")
            return
        args.out.write_text(json.dumps({"L": d["L"], "r": d["r"], "points": sorted(d["points"]), "copies": h}) + "\n")
        print(f"design written to {args.out} ({time.time() - t0:.0f}s)")


if __name__ == "__main__":
    main()
