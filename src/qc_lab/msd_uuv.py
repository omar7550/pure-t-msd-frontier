r"""Exact tools for distance-4 pure-T factories from one-copy punctures of the (u | u+v) parent.

The parent (``uuv_parent``) is W = {(a, a + b) : a in RM(r, L), b in RM(1, L)} on the 2^(L+1)
coordinates y * 2^L + x (copy y in {0, 1}, point x in F_2^L).  It is the weighted Reed-Muller code
with weights 1 on x_0..x_{L-1}, weight r - 1 on y and cutoff r, and it is triorthogonal whenever
2r + 1 < L.  A one-copy design is a set P of points together with the copy h(p) punctured at each
p in P (``uuv_design_punctures``); then k = |P| and n = 2^(L+1) - |P|.  See
``docs/msd_triorthogonal_uuv_d4_note.md``.

``distance4_analysis`` is an exact, integer-only test of d_Z >= 4 for any reduced factory with
d_Z >= 3, with the exact count A_4 of weight-4 accepted harmful fault sets.  ``ln_interval`` and
``gamma_interval`` give rational enclosures of natural logarithms and of the overhead exponent
gamma = ln(n/k) / ln(d); ``same_distance_gamma_order`` compares two exponents at equal distance by
integer arithmetic.  Nothing here uses floats or randomness.
"""

from __future__ import annotations

from collections.abc import Iterable, Sequence
from fractions import Fraction
from math import comb

from qc_lab.msd_triorthogonal import _check_L


def distance4_analysis(cols: Sequence[tuple[int, int]], buckets: int = 1) -> dict[str, object]:
    """Exact d_Z >= 4 test of a reduced factory, plus the exact count A_4 of weight-4 accepted harmful sets.

    ``cols[j] = (label, syndrome)`` as integers.  Valid for a reduced factory with d_Z >= 3, that is,
    with nonzero and pairwise distinct syndromes (checked; a ``ValueError`` is raised otherwise).

    * d_Z >= 4 iff every triple {i, j, l} with S_i ^ S_j ^ S_l = 0 is harmless (labels XOR to 0).
      For each pair i < j the only candidate third column is the one whose syndrome is S_i ^ S_j,
      found by a dictionary lookup, so every accepted triple is inspected exactly once (l > j).
    * If d_Z >= 4, a 4-set is accepted iff for one (equivalently each) of its three splits into two
      pairs the pair XORs agree.  Two distinct pairs with the same syndrome XOR are disjoint (a shared
      column would force two equal syndromes).  So, grouping all pairs by their syndrome XOR, the
      accepted 4-sets correspond three-to-one to unordered pairs of pairs inside a group, and such a
      4-set is harmful iff the two pairs have different label XORs.  Inside a group of m pairs whose
      label XORs take the value v exactly c_v times, the harmful pairs of pairs number
      C(m, 2) - sum_v C(c_v, 2).  The pairs are processed in ``buckets`` passes by the residue of
      their syndrome XOR, which bounds memory and changes no count (equal XORs share a residue).
    Returns the counts and the first harmful triple or 4-set found.
    """
    if not isinstance(buckets, int) or buckets < 1:
        raise ValueError("buckets must be a positive integer")
    n = len(cols)
    labels = [c[0] for c in cols]
    syn = [c[1] for c in cols]
    index: dict[int, int] = {}
    for j, s in enumerate(syn):
        if s == 0 or s in index:
            raise ValueError("distance4_analysis needs nonzero, pairwise distinct syndromes (d_Z >= 3)")
        index[s] = j
    harmful_triples = 0
    triple_witness = None
    accepted_triples = 0
    for i in range(n):
        li, si = labels[i], syn[i]
        for j in range(i + 1, n):
            l_idx = index.get(si ^ syn[j])
            if l_idx is not None and l_idx > j:
                accepted_triples += 1
                if li ^ labels[j] ^ labels[l_idx]:
                    harmful_triples += 1
                    if triple_witness is None:
                        triple_witness = (i, j, l_idx)
    d_ge_4 = harmful_triples == 0
    out: dict[str, object] = {
        "accepted_weight3": accepted_triples,
        "harmful_weight3": harmful_triples,
        "weight3_witness": triple_witness,
        "d_ge_4": d_ge_4,
        "A_4": None,
        "accepted_weight4": None,
        "weight4_witness": None,
        "buckets": buckets,
    }
    if not d_ge_4:
        return out
    acc4 = 0
    harm4 = 0
    witness4 = None
    for b in range(buckets):
        groups: dict[int, list[int]] = {}
        for i in range(n):
            si = syn[i]
            base = i * n
            for j in range(i + 1, n):
                x = si ^ syn[j]
                if x % buckets == b:
                    g = groups.get(x)
                    if g is None:
                        groups[x] = [base + j]
                    else:
                        g.append(base + j)
        for pairs in groups.values():
            m = len(pairs)
            if m < 2:
                continue
            acc4 += m * (m - 1) // 2
            seen: dict[int, int] = {}
            for code in pairs:
                i, j = divmod(code, n)
                v = labels[i] ^ labels[j]
                seen[v] = seen.get(v, 0) + 1
            same = sum(c * (c - 1) // 2 for c in seen.values())
            harm4 += m * (m - 1) // 2 - same
            if witness4 is None and len(seen) > 1:
                i0, j0 = divmod(pairs[0], n)
                v0 = labels[i0] ^ labels[j0]
                for code in pairs[1:]:
                    i1, j1 = divmod(code, n)
                    if labels[i1] ^ labels[j1] != v0:
                        if len({i0, j0, i1, j1}) != 4:
                            raise RuntimeError("two distinct pairs with equal syndrome XOR share a column")
                        witness4 = tuple(sorted((i0, j0, i1, j1)))
                        break
    if acc4 % 3 or harm4 % 3:
        raise RuntimeError("weight-4 split counts not divisible by 3")
    out.update({"accepted_weight4": acc4 // 3, "A_4": harm4 // 3, "weight4_witness": witness4})
    return out


# ----------------------------------------------------------------------------- exact exponents


def ln_interval(num: int, den: int, terms: int = 80) -> tuple[Fraction, Fraction]:
    """Rational lo <= ln(num/den) <= hi for positive integers num, den.

    ln x = 2 atanh(y) with y = (x - 1)/(x + 1); for 0 <= y < 1 the series 2 sum_j y^(2j+1)/(2j+1) has
    positive terms, so the partial sum S_m of its first m terms is a lower bound and
    S_m + 2 y^(2m+1) / ((2m + 1)(1 - y^2)) an upper bound.  For x < 1 use ln x = -ln(1/x).
    """
    if not (isinstance(num, int) and isinstance(den, int)) or num <= 0 or den <= 0:
        raise ValueError("num and den must be positive integers")
    if num < den:
        lo, hi = ln_interval(den, num, terms)
        return -hi, -lo
    x = Fraction(num, den)
    y = (x - 1) / (x + 1)
    y2 = y * y
    s = Fraction(0)
    p = y
    for j in range(terms):
        s += p / (2 * j + 1)
        p *= y2
    return 2 * s, 2 * s + 2 * p / ((2 * terms + 1) * (1 - y2))


def gamma_interval(n: int, k: int, d: int, terms: int = 80) -> tuple[Fraction, Fraction]:
    """Rational enclosure lo <= ln(n/k) / ln(d) <= hi, for integers n > k >= 1 and d >= 2."""
    if not (isinstance(n, int) and isinstance(k, int) and isinstance(d, int)) or not (n > k >= 1 and d >= 2):
        raise ValueError("need integers n > k >= 1 and d >= 2")
    a_lo, a_hi = ln_interval(n, k, terms)
    b_lo, b_hi = ln_interval(d, 1, terms)
    return a_lo / b_hi, a_hi / b_lo


def decimal_bounds(lo: Fraction, hi: Fraction, places: int = 9) -> tuple[str, str]:
    """Decimal strings rounded outward: floor of lo and ceiling of hi at ``places`` digits."""
    scale = 10**places
    lo_i = (lo.numerator * scale) // lo.denominator
    hi_i = -((-hi.numerator * scale) // hi.denominator)

    def fmt(v: int) -> str:
        sign = "-" if v < 0 else ""
        v = abs(v)
        return f"{sign}{v // scale}.{v % scale:0{places}d}"

    return fmt(lo_i), fmt(hi_i)


def same_distance_gamma_order(n1: int, k1: int, n2: int, k2: int) -> int:
    """Sign of gamma(n1, k1, d) - gamma(n2, k2, d) for any common d >= 2: sign of n1 k2 - n2 k1.

    ln(n/k) / ln(d) is increasing in n/k for fixed d >= 2, so the comparison is exact in integers.
    """
    diff = n1 * k2 - n2 * k1
    return (diff > 0) - (diff < 0)


# ----------------------------------------------------------------------------- (u | u+v) parent


def _monomial_row(size: int, coords: Sequence[int], s: int) -> int:
    v = (1 << size) - 1
    t = 0
    while s:
        if s & 1:
            v &= coords[t]
        s >>= 1
        t += 1
    return v


def uuv_parent(L: int, r: int) -> list[int]:
    """Rows of W = {(a, a + b) : a in RM(r, L), b in RM(1, L)} on the 2^(L+1) coordinates y * 2^L + x.

    Row order: (m, m) for the monomials m = x^S with |S| <= r, S increasing as a bit mask, then
    (0, b) for b = 1, x_0, .., x_{L-1}.  Bit x of a half is the value at the point x of F_2^L, and
    the evaluation vector of x^S is the AND of the vectors of x_t, t in S.  This is the weighted
    Reed-Muller code with weights 1 on x_0..x_{L-1}, weight r - 1 on the copy variable y and cutoff r
    (monomials x^S y^e with |S| + (r - 1) e <= r).  Every single, pair and triple moment is even when
    2r + 1 < L: a product of rows without a (0, b) factor is doubled, and any other product lives on
    the copy y = 1 and is a function of degree at most 2r + 1 < L, hence of even weight.
    """
    _check_L(L)
    if not isinstance(r, int) or r < 1 or 2 * r + 1 >= L:
        raise ValueError("need 1 <= r and 2r + 1 < L")
    size = 1 << L
    coords = []
    for t in range(L):
        block = ((1 << (1 << t)) - 1) << (1 << t)  # bits x with bit t of x set, inside one period
        period = 1 << (t + 1)
        v = 0
        for start in range(0, size, period):
            v |= block << start
        coords.append(v)
    rows = []
    for s in range(size):
        if s.bit_count() <= r:
            v = _monomial_row(size, coords, s)
            rows.append(v | v << size)
    rows.append(((1 << size) - 1) << size)
    rows += [c << size for c in coords]
    return rows


def uuv_design_punctures(L: int, points: Iterable[int], copies: Sequence[int]) -> list[int]:
    """One-copy design on the (u | u+v) parent: puncture the copy h(p) * 2^L + p of each point p.

    ``points`` are listed in increasing order and ``copies[i]`` is h of the i-th point.
    """
    _check_L(L)
    pts = sorted(points)
    if len(set(pts)) != len(pts) or any(not 0 <= p < 1 << L for p in pts):
        raise ValueError("points must be distinct elements of F_2^L")
    if len(copies) != len(pts) or any(c not in (0, 1) for c in copies):
        raise ValueError("one copy bit (0 or 1) per point is required")
    return [c * (1 << L) + p for p, c in zip(pts, copies)]


# --- arXiv:2608.24000v1, Lemma 4.1 (weighted Reed-Muller code with one heavy variable) -----------------------

def binom_above(a: int, b: int) -> int:
    """``C(a, >b) = sum_{i=b+1}^{a} C(a, i)``, zero when ``b + 1 > a`` (the paper's notation)."""
    return sum(comb(a, i) for i in range(b + 1, a + 1))


def lemma41_distance(h: int, w: int, r: int) -> int:
    """``d = min{ C(r+1, >w), 2^(r-h+1) + C(r-h+1, >w) }`` of Lemma 4.1 (exact integers)."""
    return min(binom_above(r + 1, w), 2 ** (r - h + 1) + binom_above(r - h + 1, w))


def lemma41_admissible(m: int, h: int, w: int, r: int) -> bool:
    """Hypotheses of Lemma 4.1 (positive w, r, h with w, h <= r and 2r <= m - 2 + h) together with its three
    conditions for a transversal T gate (3r < m - 1 + h, 2r < m - 1, r < m - 2)."""
    return (min(m, h, w, r) >= 1 and w <= r and h <= r and 2 * r <= m - 2 + h
            and 3 * r < m - 1 + h and 2 * r < m - 1 and r < m - 2)


def lemma41_member(m: int, h: int, w: int, r: int) -> dict:
    """Parameters ``[[n, k, d]]`` of Lemma 4.1: ``k = sum_{i<=w} C(m-1, i)``, ``n = 2^m - k``."""
    if not lemma41_admissible(m, h, w, r):
        raise ValueError("parameters outside the hypotheses of Lemma 4.1")
    k = sum(comb(m - 1, i) for i in range(w + 1))
    return {"m": m, "h": h, "w": w, "r": r, "n": 2 ** m - k, "k": k, "d": lemma41_distance(h, w, r)}


def lemma41_members_with_distance(m: int, d: int) -> list[dict]:
    """Every admissible ``(h, w, r)`` of Lemma 4.1 at this ``m`` whose distance is exactly ``d``."""
    return [lemma41_member(m, h, w, r) for r in range(1, m) for h in range(1, r + 1) for w in range(1, r + 1)
            if lemma41_admissible(m, h, w, r) and lemma41_distance(h, w, r) == d]
