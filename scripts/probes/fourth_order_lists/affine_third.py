"""Exact arithmetic for the single-factor exclusion in affine-third.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: affine_third.py")

from fractions import Fraction as Q
from math import ceil

if __package__:
    from . import tight_7224 as tight
else:
    import tight_7224 as tight

pr = tight.pr
K, D, L = 2**29, 2**29 - 1, 2**29 + 4
R = 146759943553630590310599705471681762236
BASE, TOP = 722000000, 722250000
SUPPORT = (320000, 235968, 429120, 43904, 1510720)
M, W, V, LAST, GRADE = SUPPORT
S0 = 842294866445032463288787092097078892
SLOPE = M * 1744965331320349848948844


def mass(d, increment, excess):
    y, v, h, s, r, ell = (pr.hl.LinearForm(q + (0,)) for q in pr.hl.I)
    x = v + h + s + r
    total = x + y
    bounds = [
        (0, V),
        (0, W),
        (0, W // 2),
        (0, W // 3),
        (0, LAST),
        (1, min(V // d, W // 11, LAST)),
    ]
    cuts = [
        total + d * ell - V,
        v + 2 * h + 3 * s + 4 * r + 11 * ell - W,
        r + ell - LAST,
        3 * total + 2 * x + (3 * d + increment) * ell - GRADE,
    ]
    if excess:
        cuts.append(total + (d + excess) * ell - (M * TOP + W + 185500000) // D)
    count = pr.hl.count(bounds, cuts, k=101)
    assert 0 < count < SLOPE and count == pr.hl.count(bounds, cuts, k=100003)
    return count


def volumes(d):
    # Slice the capped (v,h,s) simplex at s, then average y length.
    def simplex(a, b):
        assert a >= b >= 0
        return (4 * a * b**3 - Q(11, 6) * b**4) / 6

    graph = simplex(d - 1, 8) - simplex(d - 2, 5)

    def area(s):
        b = 8 - 3 * s
        return 6 * b**2 * (d - 1 - s - b / 2)

    # Simpson is exact for this cubic on 0 <= s <= 1.
    assert graph == (area(Q(0)) + 4 * area(Q(1, 2)) + area(Q(1))) / 6
    # Affine chart with B independent of h. Integrand quadratic on a triangle.
    total = d - 1 + Q(1, L)

    def slice_cost(h, z):
        width = 8 - 2 * h - 10 * z
        length = total - h - d * z
        assert 0 <= width <= length
        return width * (length - width / 2)

    vertices = [(Q(0), Q(0)), (Q(2), Q(0)), (Q(0), Q(2, 3))]
    for h, z in vertices:
        slice_cost(h, z)
    direct = Q(16, 3) * sum(
        slice_cost((h + i) / 2, (z + j) / 2)
        for (h, z), (i, j) in zip(vertices, vertices[1:] + vertices[:1])
    )
    for a in range(1, (d - 1) // 3 + 1):
        # Triple pole. R0 degree <= r, weight <= 1.
        r = d - 1 - 3 * a
        z = d - 2 * a
        step = d - 1 - a
        assert max(2 * a + r, a + z - 1, a - 1 + z, d - 1 - a, r + d - z) <= step
        assert max(2 * 2 + 1 + 1, 2 + 6 - 2, 6, 8 - 2, 1 + 11 - 6) <= 6
        lengths = [step + Q(1, L) - u for u in (0, 6, 3, z)]
        assert min(lengths) > 0
        triple = 72 * sum(lengths) / 4
        assert triple == 72 * (step + Q(1, L) - Q(9 + z, 4)) < direct
    return graph, direct


def row(d, increment=0, excess=0):
    graph, direct = volumes(d)
    section = ceil(Q(8, 3) * (K + 80) ** 3 * pr.ep.phi(d, 11, V, W))
    assert section == ceil(
        Q(4, 3) * (K + 80) ** 3 * (144 * (d * W + 11 * V) + (36 * d - 300) * 11 * W)
    )
    # Largest split allowed by the integral ceiling.
    U = ((R - 1 - section) // (graph * L**3) - 2) // 8
    price = section + max(ceil(direct * L**4), ceil(graph * L**3 * (8 * U + 2)))
    assert price < R <= section + ceil(graph * L**3 * (8 * (U + 1) + 2))
    assert 1 <= U < 31_000_000 < BASE - D
    size = 8 * U - 1
    assert size < 3 * 10**8
    assert size * 30 * (size + 4) < 10**22
    assert size * (30 * (size + 4) + size * 10**22) < 10**40 < pr.B * 2**128
    count = mass(d, increment, excess)

    def slack(A):
        return S0 + (A - BASE) * SLOPE - (A - D + 4 - U) * count

    assert slack(BASE) <= 0 < slack(TOP)
    lo, hi = BASE, TOP
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if slack(mid) > 0:
            hi = mid
        else:
            lo = mid
    assert 0 < hi - D + 4 - U <= 185500000 and slack(hi - 1) <= 0 < slack(hi)
    print(
        d, 3 * d + increment, excess, graph, U, hi, count, price, slack(hi), flush=True
    )
    return hi, price


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (pr.K, pr.D, pr.N, tight.ref.REMAINING) == (K, D, 2 * K, R)
    assert 6 * BASE >= pr.N and 10 * (BASE - K) >= pr.N and V < K - 2600
    assert tight.surplus(SUPPORT, BASE) == S0
    assert tight.surplus(SUPPORT, TOP) == S0 + (TOP - BASE) * SLOPE
    assert M * pr.N + 5 < pr.B
    # Coefficients of the nonconstant terms of the leading symbols.
    for m in (2, 3):
        assert Q(m, 12) - Q(m, 8) == -Q(m, 24)
        assert (m - 1) - 2 * m != 0
    for r in (3, 4):
        assert Q(r, 8) - Q(r, 12) == Q(r, 24)
        assert r * (r - 1) != 0
    print("d mu extra E U A M charge slack")
    rows = [row(d) for d in range(22, 36)]
    largest = max(a for a, _ in rows)
    charge = max(c for _, c in rows)
    print("max", largest, charge)
    assert largest == 722236260 and charge == 146759943001874977602744680389609468896
    assert R - charge == 551755612707855025082072293340
    profiles = [(16, 0), (16, 1), (20, 2)]
    extra = [[row(d, g, e)[0] for g, e in profiles] for d in range(22, 29)]
    assert list(map(max, zip(*extra))) == [722202163, 722195910, 722168575]


if __name__ == "__main__":
    verify()
