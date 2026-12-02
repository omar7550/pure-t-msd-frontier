r"""Exact GF(2) oracle for pure-T generalised triorthogonal magic-state factories.

A factory with ``n`` inputs, ``k`` outputs and ``r`` checks is a binary matrix ``G`` with
``N = k + r`` rows (wires) and ``n`` columns (inputs).  Rows ``0..k-1`` are the outputs ``G_1``
and rows ``k..N-1`` are the checks ``G_0``.  Rows are Python ints: bit ``j`` of row ``a`` is
``G[a][j]``.  Column ``j`` splits into its label ``P_j`` (output bits) and its syndrome ``S_j``
(check bits).

Pure-T target (Bravyi-Haah triorthogonality).  For every set ``Q`` of one, two or three distinct
rows the moment ``wt(AND of the rows in Q) mod 2`` is 1 exactly when ``Q`` is a single output row
and 0 otherwise.  Transversal ``T`` then implements ``T^{(x)k}`` up to a tracked diagonal Clifford.

CSS reading.  X stabilisers are the rowspace of ``G_0``, Z stabilisers are ``ker G`` and the
logical X operators are the output rows.  The relevant distance is the Z distance
    d_Z = min{ wt(e) : G_0 e = 0 and G_1 e != 0 },
the size of the smallest accepted harmful fault set.  For a reduced factory (distinct nonzero
columns) d_Z >= 2 iff every syndrome is nonzero, and d_Z >= 3 iff the syndromes are nonzero and
pairwise distinct (a pair is accepted iff S_i = S_j, and then harmless only if the columns agree).

Everything in this module is integer-exact: no floats, no randomness.

Four-block parent (the parent family ``four-block`` of the factory catalogue that accompanies
arXiv:2610.06535).  For ``L >= 4`` let ``V = F_2^L`` and let ``S`` be ``V`` minus a (possibly empty)
list of pairwise disjoint affine 4-flats, its ``M`` points numbered in increasing order.  ``F`` is
the space of functions on ``S`` orthogonal to every function ``1, x_i, x_i x_j`` restricted to
``S`` (for ``S = V`` this is ``RM(L-3, L)``).  On the ``4M`` coordinates ``b * M + i`` (point ``i``
of ``S`` in block ``b``) the parent rows are ``(f, f, f, f)`` for the reduced basis of ``F``
(catalogue convention, see ``four_block_parent``), then ``(0, a, 0, a)`` and ``(0, 0, a, a)``
for ``a = 1, x_0, .., x_{L-1}``.  Every single, pair and triple moment of these rows is even, so
puncturing an independent coordinate set ``J`` gives a pure-T factory with ``k = |J|``.

One-copy designs (this module, ``docs/msd_triorthogonal_four_block_note.md``).  Given a set
``Z`` of points of ``S`` and two functions ``h_1, h_2`` in ``F``, puncture, for every point ``p``
of ``S`` outside ``Z``, the single copy ``b(p) = h_1(p) + 2 h_2(p)``.  Then ``k = M - |Z|`` and
``n = 3M + |Z|``.  ``one_copy_design_conditions`` evaluates the exact syndrome conditions of the
note, which are equivalent to "J is independent and d_Z >= 3".
"""

from __future__ import annotations

import hashlib
import json
import math
from collections.abc import Iterable, Sequence
from itertools import combinations

# ----------------------------------------------------------------------------- GF(2) basics


def gf2_rank(vectors: Iterable[int]) -> int:
    """Rank over GF(2) of int bit-vectors (exact)."""
    pivots: dict[int, int] = {}
    rank = 0
    for vec in vectors:
        while vec:
            top = vec.bit_length() - 1
            if top in pivots:
                vec ^= pivots[top]
            else:
                pivots[top] = vec
                rank += 1
                break
    return rank


def kernel_basis(rows: Sequence[int], n: int) -> list[int]:
    """Basis of {e in GF(2)^n : <row, e> = 0 for every row}, as int bit-vectors (exact)."""
    pivot_rows: list[tuple[int, int]] = []  # (pivot column, reduced row)
    for row in rows:
        vec = row
        for col, prow in pivot_rows:
            if vec >> col & 1:
                vec ^= prow
        if vec:
            col = (vec & -vec).bit_length() - 1
            for idx, (pc, prow) in enumerate(pivot_rows):
                if prow >> col & 1:
                    pivot_rows[idx] = (pc, prow ^ vec)
            pivot_rows.append((col, vec))
    pivots = {col for col, _ in pivot_rows}
    basis = []
    for free in range(n):
        if free in pivots:
            continue
        vec = 1 << free
        for col, prow in pivot_rows:
            if prow >> free & 1:
                vec |= 1 << col
        basis.append(vec)
    return basis


class _Solver:
    """Solve sum_m c_m v_m = target over GF(2) for the coefficient mask c (exact)."""

    def __init__(self, vectors: Sequence[int]) -> None:
        self.basis: dict[int, tuple[int, int]] = {}  # top bit -> (vector, combination)
        self.kernel: list[int] = []  # combinations c with sum_m c_m v_m = 0
        for m, vec in enumerate(vectors):
            comb = 1 << m
            while vec:
                top = vec.bit_length() - 1
                if top not in self.basis:
                    self.basis[top] = (vec, comb)
                    break
                bvec, bcomb = self.basis[top]
                vec ^= bvec
                comb ^= bcomb
            if not vec:
                self.kernel.append(comb)

    @property
    def rank(self) -> int:
        return len(self.basis)

    def solve(self, target: int) -> int | None:
        comb = 0
        while target:
            top = target.bit_length() - 1
            if top not in self.basis:
                return None
            bvec, bcomb = self.basis[top]
            target ^= bvec
            comb ^= bcomb
        return comb


class _Span:
    """Exact membership test for the GF(2) span of int bit-vectors."""

    def __init__(self, vectors: Iterable[int]) -> None:
        self.pivots: dict[int, int] = {}
        for vec in vectors:
            vec = self.reduce(vec)
            if vec:
                self.pivots[vec.bit_length() - 1] = vec

    def reduce(self, vec: int) -> int:
        while vec:
            top = vec.bit_length() - 1
            if top not in self.pivots:
                return vec
            vec ^= self.pivots[top]
        return 0

    def __contains__(self, vec: int) -> bool:
        return self.reduce(vec) == 0

    @property
    def dim(self) -> int:
        return len(self.pivots)


def rows_from_columns(columns: Sequence[Sequence[int]], n_rows: int) -> list[int]:
    """Columns given as lists of wire indices (the catalogue format) -> row bit-vectors."""
    rows = [0] * n_rows
    for j, col in enumerate(columns):
        for wire in col:
            if not 0 <= wire < n_rows:
                raise ValueError(f"wire {wire} out of range in column {j}")
            rows[wire] ^= 1 << j
    return rows


def columns_from_rows(rows: Sequence[int], n: int) -> list[list[int]]:
    """Row bit-vectors -> columns as sorted lists of wire indices."""
    return [[a for a, row in enumerate(rows) if row >> j & 1] for j in range(n)]


def labels_and_syndromes(rows: Sequence[int], k: int, n: int) -> list[tuple[int, int]]:
    """Per column j: (label bits over the k outputs, syndrome bits over the checks)."""
    cols = []
    for j in range(n):
        label = 0
        for a in range(k):
            if rows[a] >> j & 1:
                label |= 1 << a
        syn = 0
        for b, row in enumerate(rows[k:]):
            if row >> j & 1:
                syn |= 1 << b
        cols.append((label, syn))
    return cols


# ----------------------------------------------------------------------------- the pure-T oracle


def pure_t_moment_violations(rows: Sequence[int], k: int, limit: int = 20) -> list[tuple[int, ...]]:
    """All (up to ``limit``) row sets Q, |Q| <= 3, whose moment differs from the pure-T target."""
    bad: list[tuple[int, ...]] = []
    big_n = len(rows)
    for a in range(big_n):
        if (rows[a].bit_count() & 1) != (1 if a < k else 0):
            bad.append((a,))
            if len(bad) >= limit:
                return bad
    for a in range(big_n):
        ra = rows[a]
        for b in range(a + 1, big_n):
            ab = ra & rows[b]
            if ab.bit_count() & 1:
                bad.append((a, b))
                if len(bad) >= limit:
                    return bad
            for c in range(b + 1, big_n):
                if (ab & rows[c]).bit_count() & 1:
                    bad.append((a, b, c))
                    if len(bad) >= limit:
                        return bad
    return bad


def distance3_analysis(cols: Sequence[tuple[int, int]]) -> dict[str, object]:
    """Exact d_Z >= 3 test by the syndrome criterion, plus the exact weight-3 harmful count A_3.

    Valid for a reduced factory.  Returns the first weight-3 accepted harmful fault set (if any),
    which proves d_Z <= 3; with ``d_ge_3`` it proves d_Z = 3.
    """
    n = len(cols)
    zero_syndrome = [j for j, (_, s) in enumerate(cols) if s == 0]
    seen: dict[int, int] = {}
    collision = None
    for j, (_, s) in enumerate(cols):
        if s in seen and collision is None:
            collision = (seen[s], j)
        seen.setdefault(s, j)
    d_ge_3 = not zero_syndrome and collision is None
    a3 = 0
    witness = None
    if d_ge_3:
        for i in range(n):
            li, si = cols[i]
            for j in range(i + 1, n):
                lj, sj = cols[j]
                l_idx = seen.get(si ^ sj)
                if l_idx is not None and l_idx > j and (li ^ lj ^ cols[l_idx][0]):
                    a3 += 1
                    if witness is None:
                        witness = (i, j, l_idx)
    return {
        "zero_syndrome_columns": zero_syndrome[:5],
        "syndrome_collision": collision,
        "d_ge_3": d_ge_3,
        "A_3": a3 if d_ge_3 else None,
        "weight3_witness": witness,
    }


def verify_pure_t_factory(rows: Sequence[int], k: int, n: int) -> dict[str, object]:
    """Exact verification of a pure-T factory and of d_Z >= 3 (and d_Z = 3 with a witness)."""
    rows = list(rows)
    big_n = len(rows)
    r = big_n - k
    if k < 1 or r < 0:
        raise ValueError("need k >= 1 outputs and r >= 0 checks")
    if any(row >> n for row in rows):
        raise ValueError("a row has a bit beyond column n-1")
    violations = pure_t_moment_violations(rows, k)
    check_rank = gf2_rank(rows[k:])
    full_rank = gf2_rank(rows)
    cols = labels_and_syndromes(rows, k, n)
    reduced = all(c != (0, 0) for c in cols) and len(set(cols)) == n
    d3 = distance3_analysis(cols) if reduced else {"d_ge_3": False}
    return {
        "n": n,
        "k": k,
        "r": r,
        "N": big_n,
        "moment_violations": [list(v) for v in violations],
        "moments_ok": not violations,
        "check_rank": check_rank,
        "full_rank": full_rank,
        "checks_independent": check_rank == r,
        "outputs_independent_mod_checks": full_rank == big_n,
        "reduced": reduced,
        **d3,
    }


def witness_is_accepted_harmful(rows: Sequence[int], k: int, support: Iterable[int]) -> bool:
    """Definition-level check that a fault set passes every check and flips some output."""
    e = 0
    for j in support:
        e ^= 1 << j
    accepted = all((row & e).bit_count() % 2 == 0 for row in rows[k:])
    harmful = any((row & e).bit_count() % 2 == 1 for row in rows[:k])
    return accepted and harmful


def css_matrices(rows: Sequence[int], k: int, n: int) -> tuple[list[list[int]], list[list[int]]]:
    """(H_X, H_Z) as 0/1 lists: H_X = checks G_0, H_Z = a basis of ker G (the Z stabilisers)."""
    hx = [[row >> j & 1 for j in range(n)] for row in rows[k:]]
    hz = [[vec >> j & 1 for j in range(n)] for vec in kernel_basis(rows, n)]
    return hx, hz


def gamma(n: int, k: int, d: int) -> float:
    """Overhead exponent log(n/k)/log(d)."""
    return math.log(n / k) / math.log(d)


def columns_sha256(columns: Sequence[Sequence[int]]) -> str:
    """SHA-256 of the columns as compact JSON (the catalogue's ``columns_sha256`` convention)."""
    text = json.dumps([list(c) for c in columns], separators=(",", ":"))
    return hashlib.sha256(text.encode("ascii")).hexdigest()


# ----------------------------------------------------------------------------- four-block parent

MIN_L, MAX_L = 4, 12


def _check_L(L: int) -> None:
    if not isinstance(L, int) or not MIN_L <= L <= MAX_L:
        raise ValueError(f"L must be an integer in {MIN_L}..{MAX_L}")


def flat_points(L: int, flat: Sequence[int]) -> set[int]:
    """Points of the affine 4-flat [o, d1, d2, d3, d4] = o + span(d1..d4) in F_2^L."""
    _check_L(L)
    if len(flat) != 5 or any(not isinstance(v, int) or not 0 <= v < 1 << L for v in flat):
        raise ValueError(f"flat {flat!r} is not [offset, d1, d2, d3, d4] with entries in 0..{(1 << L) - 1}")
    if gf2_rank(flat[1:]) != 4:
        raise ValueError(f"flat {flat!r} is not 4-dimensional")
    pts = {flat[0]}
    for direction in flat[1:]:
        pts |= {p ^ direction for p in pts}
    return pts


def four_block_points(L: int, removed_flats: Sequence[Sequence[int]] = ()) -> list[int]:
    """The points of S = F_2^L minus the removed (pairwise disjoint) 4-flats, increasing."""
    _check_L(L)
    gone: set[int] = set()
    for flat in removed_flats:
        pts = flat_points(L, flat)
        if pts & gone:
            raise ValueError(f"removed flat {list(flat)!r} meets an earlier one")
        gone |= pts
    return [p for p in range(1 << L) if p not in gone]


def coordinate_functions(points: Sequence[int], L: int) -> list[int]:
    """x_0..x_{L-1} as truth tables over the point indices (bit i = value at points[i])."""
    out = []
    for t in range(L):
        v = 0
        for i, p in enumerate(points):
            if p >> t & 1:
                v |= 1 << i
        out.append(v)
    return out


def quadratic_functions(points: Sequence[int], L: int) -> list[int]:
    """1, x_0..x_{L-1}, then x_i x_j (i < j) as truth tables over the point indices."""
    ones = (1 << len(points)) - 1
    lin = coordinate_functions(points, L)
    return [ones, *lin] + [lin[i] & lin[j] for i in range(L) for j in range(i + 1, L)]


def four_block_parent(L: int, removed_flats: Sequence[Sequence[int]] = ()) -> list[int]:
    """Parent rows on the 4M coordinates b * M + i (point i of S in block b).

    F is spanned by the reduced basis of the catalogue's ``four-block`` family: bring the
    functions 1, x_i, x_i x_j on S to reduced echelon form with each pivot at its row's highest
    coordinate; for each non-pivot coordinate j, in increasing j, the basis vector is the element
    of F that is 1 at j and 0 at every other non-pivot coordinate.
    """
    pts = four_block_points(L, removed_flats)
    size = len(pts)
    quad = quadratic_functions(pts, L)
    piv: dict[int, int] = {}  # pivot coordinate -> fully reduced row
    for vec in quad:
        for col, row in piv.items():
            if vec >> col & 1:
                vec ^= row
        if vec:
            col = vec.bit_length() - 1
            for other in piv:
                if piv[other] >> col & 1:
                    piv[other] ^= vec
            piv[col] = vec
    basis_f = []
    for j in range(size):
        if j in piv:
            continue
        vec = 1 << j
        for col, row in piv.items():
            if row >> j & 1:
                vec |= 1 << col
        basis_f.append(vec)
    affine = quad[: L + 1]
    rows = [f | f << size | f << 2 * size | f << 3 * size for f in basis_f]
    rows += [a << size | a << 3 * size for a in affine]
    rows += [a << 2 * size | a << 3 * size for a in affine]
    return rows


def puncture(parent: Sequence[int], ncoord: int, punctures: Sequence[int]) -> tuple[list[int], list[int]]:
    """Puncture an identity parent at independent coordinates; return the factory (rows, kept).

    For each puncture coordinate in order, the first not-yet-chosen row that is 1 there becomes the
    next output and is added to every other row that is 1 there.  The outputs come first, then the
    unchosen rows (checks) in parent order; every row is restricted to the kept coordinates
    (increasing), and bit t of a factory row is the t-th kept coordinate.  Raises ``ValueError``
    if the puncture columns are dependent.
    """
    if len(set(punctures)) != len(punctures) or any(not 0 <= j < ncoord for j in punctures):
        raise ValueError("punctures must be distinct coordinates in range")
    rows = list(parent)
    chosen: list[int] = []
    used = [False] * len(rows)
    for j in punctures:
        piv = next((i for i, row in enumerate(rows) if not used[i] and row >> j & 1), None)
        if piv is None:
            raise ValueError(f"puncture coordinate {j} is dependent on the earlier ones")
        used[piv] = True
        chosen.append(piv)
        prow = rows[piv]
        for i in range(len(rows)):
            if i != piv and rows[i] >> j & 1:
                rows[i] ^= prow
    punct = set(punctures)
    kept = [c for c in range(ncoord) if c not in punct]
    ordered = [rows[i] for i in chosen] + [rows[i] for i in range(len(rows)) if not used[i]]
    out = []
    for row in ordered:
        v = 0
        for t, c in enumerate(kept):
            if row >> c & 1:
                v |= 1 << t
        out.append(v)
    return out, kept


def triples(L: int) -> list[int]:
    """All 3-subsets of range(L) as bit masks."""
    return [sum(1 << i for i in t) for t in combinations(range(L), 3)]


def cubic_form_points(L: int, cubic: Iterable[int]) -> list[int]:
    """Points of F_2^L where h = sum_{T in cubic} x^{complement of T} is 1 (h in RM(L-3, L))."""
    _check_L(L)
    full = (1 << L) - 1
    value = [0] * (1 << L)
    for t in cubic:
        if not isinstance(t, int) or bin(t).count("1") != 3 or t >> L:
            raise ValueError(f"{t!r} is not a 3-subset of range({L})")
        mono = full ^ t
        for p in range(1 << L):
            if p & mono == mono:
                value[p] ^= 1
    return [p for p in range(1 << L) if value[p]]


def design_punctures(
    L: int,
    removed_flats: Sequence[Sequence[int]],
    z_points: Iterable[int],
    h1_points: Iterable[int],
    h2_points: Iterable[int],
) -> list[int]:
    """One-copy design: for every point p of S outside Z, puncture b(p) * M + i(p),
    b(p) = h_1(p) + 2 h_2(p), in increasing p."""
    pts = four_block_points(L, removed_flats)
    size = len(pts)
    index = {p: i for i, p in enumerate(pts)}
    zset, h1, h2 = set(z_points), set(h1_points), set(h2_points)
    for name, group in (("Z", zset), ("h1", h1), ("h2", h2)):
        if not group <= index.keys():
            raise ValueError(f"{name} contains a point outside S")
    return [((p in h1) + 2 * (p in h2)) * size + index[p] for p in pts if p not in zset]


def one_copy_design_conditions(
    L: int,
    removed_flats: Sequence[Sequence[int]],
    z_points: Iterable[int],
    h1_points: Iterable[int],
    h2_points: Iterable[int],
) -> dict[str, object]:
    """The exact syndrome conditions of a one-copy design (note, Theorem 1).

    With K = {quadratic functions on S vanishing on Z} and the 2 x L matrix
    Phi(q)[s][i] = sum_{p in S} q(p) h_s(p) p_i (bit s * L + i), the design's puncture set is
    independent and its factory has d_Z >= 3 iff
      (0)  Phi is injective on K;
      (i)  no Phi(q), q in K, equals g u^T with g != 0 and u = p + p' for two points p != p' of
           S \\ Z (all rank-one matrices, when every nonzero u is such a difference);
      (ii) for every z in Z with a quadratic w_z, w_z|Z = [z]:  0 is not in Phi(w_z) + Phi(K);
      (iv) for the same z:  g (z + p)^T is not in Phi(w_z) + Phi(K) for g != 0, p in S \\ Z;
      (iii) for every pair z != z' of Z with a quadratic w, w|Z = [z] + [z']:  g (z + z')^T is
           not in Phi(w) + Phi(K) for every g in F_2^2 (including 0).
    The proof needs h_1, h_2 in F; ``h_in_F`` reports it.  ``a`` is the dimension of the space of
    vectors supported in Z that are orthogonal to every quadratic (the dual codewords in Z).
    """
    pts = four_block_points(L, removed_flats)
    index = {p: i for i, p in enumerate(pts)}
    zl = sorted(set(z_points))
    if not set(zl) <= index.keys():
        raise ValueError("Z contains a point outside S")
    quad = quadratic_functions(pts, L)
    lin = quad[1 : L + 1]
    hs = []
    for group in (h1_points, h2_points):
        v = 0
        for p in group:
            if p not in index:
                raise ValueError("h contains a point outside S")
            v |= 1 << index[p]
        hs.append(v)
    h_in_f = all((f & h).bit_count() % 2 == 0 for f in quad for h in hs)

    # restriction of each quadratic monomial function to Z
    zbits = [index[z] for z in zl]
    restr = [sum(1 << t for t, i in enumerate(zbits) if f >> i & 1) for f in quad]
    solver = _Solver(restr)

    def function_of(comb: int) -> int:
        v = 0
        for m, f in enumerate(quad):
            if comb >> m & 1:
                v ^= f
        return v

    kernel_functions = [function_of(c) for c in solver.kernel]
    k_span = _Span(kernel_functions)
    k_basis = list(k_span.pivots.values())  # a basis of K as functions on S

    def phi(q: int) -> int:
        out = 0
        for s, h in enumerate(hs):
            qh = q & h
            for i, x in enumerate(lin):
                if (qh & x).bit_count() & 1:
                    out |= 1 << (s * L + i)
        return out

    def emat(g: int, u: int) -> int:
        return (u if g & 1 else 0) | ((u if g & 2 else 0) << L)

    phi_k = _Span(phi(q) for q in k_basis)
    injective = phi_k.dim == len(k_basis)
    outside = [p for p in pts if p not in set(zl)]
    diffs = sorted({p ^ q for a, p in enumerate(outside) for q in outside[a + 1 :]})
    rank_one = [(g, u) for g in (1, 2, 3) for u in diffs if emat(g, u) in phi_k] if injective else []

    ii, iv, iii = [], [], []
    singles = 0
    for t, z in enumerate(zl):
        comb = solver.solve(1 << t)
        if comb is None:
            continue
        singles += 1
        base = phi(function_of(comb))
        if base in phi_k:
            ii.append(z)
        for g in (1, 2, 3):
            for p in outside:
                if base ^ emat(g, z ^ p) in phi_k:
                    iv.append((z, g, p))
    pairs = 0
    for a in range(len(zl)):
        for b in range(a + 1, len(zl)):
            comb = solver.solve((1 << a) | (1 << b))
            if comb is None:
                continue
            pairs += 1
            base = phi(function_of(comb))
            for g in range(4):
                if base ^ emat(g, zl[a] ^ zl[b]) in phi_k:
                    iii.append((zl[a], zl[b], g))
    dual = [c for c in kernel_basis(restr, len(zl))]
    return {
        "M": len(pts),
        "Z_size": len(zl),
        "h_in_F": h_in_f,
        "quadratics_rank_on_S": gf2_rank(quad),
        "a": len(dual),
        "dual_codeword_supports": [[zl[t] for t in range(len(zl)) if c >> t & 1] for c in dual],
        "dim_K": len(k_basis),
        "injective": injective,
        "rank_one_violations": len(rank_one),
        "single_point_cosets": singles,
        "ii_violations": len(ii),
        "iv_violations": len(iv),
        "pair_cosets": pairs,
        "iii_violations": len(iii),
        "d_ge_3_predicted": injective and not rank_one and not ii and not iv and not iii,
    }
