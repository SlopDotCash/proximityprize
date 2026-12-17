"""Replay the weight-11 bounds in linear-denominator.md with exact arithmetic."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: linear_denominator.py")

from fractions import Fraction as Q
from itertools import product
from math import ceil

if __package__:
    from . import contact_deficit as cd
else:
    import contact_deficit as cd

A = 722375000
D, k, R = cd.D, cd.K, cd.R
L = k + 4
pr = cd.t.pr


def volume(d, b, r):
    # h+(r+1)z <= r. Integrate v then y, with z the rescaled third jet.
    E = d - 1 + Q(1, L)
    pts = [(0, 0), (r, 0), (0, Q(r, r + 1))]
    lengths = [8 - 2 * h - 10 * z for h, z in pts]
    remaining = [E - h - (b + 1) * z for h, z in pts]
    assert all(0 <= t <= u for t, u in zip(lengths, remaining))
    mids = [u - Q(t, 2) for t, u in zip(lengths, remaining)]
    # 24 * area * barycentric second moment
    v = Q(r * r, r + 1) * (
        sum(lengths) * sum(mids) + sum(t * u for t, u in zip(lengths, mids))
    )
    # Independent quadratic quadrature at edge midpoints
    midpoints = [
        ((h1 + h2) / Q(2), (z1 + z2) / Q(2))
        for (h1, z1), (h2, z2) in zip(pts, pts[1:] + pts[:1])
    ]
    w = sum(
        (8 - 2 * h - 10 * z) * (E - h - (b + 1) * z - (8 - 2 * h - 10 * z) / 2)
        for h, z in midpoints
    )
    assert w * Q(4 * r * r, r + 1) == v
    return v


# Check every possible monomial increment from B and C in the three gradings.
def support(d, b, r):
    caps = (d - 1, 8, r)
    y, v, h, z = (1, 0, 0), (1, 1, 0), (1, 2, 1), (b + 1, 10, r + 1)

    def plus(a, c):
        return tuple(x + t for x, t in zip(a, c))

    def minus(a, c):
        return tuple(x - t for x, t in zip(a, c))

    def fits(a):
        assert all(x <= t for x, t in zip(a, caps)), (a, caps)

    for j in range(min(b, 7) + 1):
        B = (b, j, 0)
        fits(B)
        fits(plus(B, minus(v, y)))
        fits(plus(B, minus(h, v)))
        fits(minus(z, h))
        for i, l in product(range(12), range(6)):
            if i + 2 * l <= 11:
                C0 = (d, i + 2 * l, l)
                fits(plus(B, minus(C0, z)))
            if i + 2 * l <= 8 and l <= r:
                C1 = (d - 1, i + 2 * l, l)
                fits(C1)
    assert (
        max(
            l
            for i, l in product(range(9), range(5))
            if i + 2 * l <= 8 and (i + 2 * l < 8 or i + l + 1 >= 6)
        )
        == 3
    )


def determinant(d, threshold):
    for j in (2, 3, 4):
        a = min(j, 3) * threshold
        assert 2 * a * (2 * a - 1 + 32 + j) <= a * (12 * threshold + 70)
    degree = (4 * (d - 1) * 8**3 - Q(11, 6) * 8**4) / 6
    assert degree == Q(59392 + 3072 * (d - 24), 9)
    return ceil(degree * L**3 * (12 * threshold + 70))


def cofactor(d, threshold, surplus):
    _, weight, degree, last, grade = cd.SUPPORT[11]
    y, i, j, s, r, ell = (pr.hl.LinearForm(b + (0,)) for b in pr.hl.I)
    x = i + j + s + r
    t = y + x
    box = [
        (0, degree),
        (0, weight),
        (0, weight),
        (0, weight),
        (0, last),
        (1, min(degree // d, weight // 11, last)),
    ]
    cuts = [
        t + d * ell - degree,
        i + 2 * j + 3 * s + 4 * r + 11 * ell - weight,
        r + ell - last,
        3 * t + 2 * x + 3 * d * ell - grade,
    ]
    mass = pr.hl.count(box, cuts)
    assert mass == pr.hl.count(box, cuts, k=100003) > 0
    margin = (surplus - 1) // mass - (A - D + 4 - threshold)
    assert margin == (67095, 525573, 45579, 625448)[d - 24]
    charge = ceil(pr.ep.GRAPH * pr.ep.phi(d, 11, degree, weight))
    print(
        "degree, threshold, cofactor mass, margin, charge",
        d,
        threshold,
        mass,
        margin,
        charge,
    )
    return charge


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (cd.N, k, D, R) == (
        2**30,
        2**29,
        2**29 - 1,
        146759943553630590310599705471681762236,
    )
    assert pr.ep.GRAPH == Q(8, 3) * (k + 80) ** 3
    assert 6 * A >= 2 * k and 10 * (A - k) >= 2 * k
    assert 10**7 < A - D and 12 * 10**7 + 70 < k and 10**25 < pr.B
    assert 200000000 * (2 * 200000000 + 10) < 10**18
    assert 1000 * (6 * 10**7 + 30) < 10**12
    assert cd.SUPPORT[11] == (480000, 355147, 645868, 66492, 2256774)
    surplus = cd.t.surplus(cd.SUPPORT[11], A)
    assert surplus == 12156041765705604665816970470487405868
    # Top coefficients of I2 and its derivative in the cubic-in-h case.
    coef = -Q(3, 12) + Q(3, 8)
    assert coef == Q(1, 8) and 2 * coef == Q(1, 4) and coef - Q(6, 32) == -Q(1, 16)
    tight = []
    totals = []
    for d in range(24, 28):
        threshold = (10, 8, 5, 3)[d - 24] * 10**6
        low = cofactor(d, threshold, surplus)
        hankel = determinant(d, threshold)
        for e, r in product(range(d), (2, 3)):
            support(d, e, r)
            assert volume(d, d - 1, r) <= volume(d, e, r) <= volume(d, 0, r)
        cutoff = next(e for e in range(d) if ceil(volume(d, e, 3) * L**4) < R)
        assert cutoff == (6, 11, 16, 21)[d - 24]
        costs = [ceil(volume(d, e, 2) * L**4) for e in (0, d - 1)]
        tight.append([max(d - 2, determinant(d, 2600000), cost) for cost in costs])
        totals.append([low + max(d - 2, hankel, cost) for cost in costs])
        print(
            "affine cutoff, determinant, tight, all",
            cutoff,
            hankel,
            tight[-1],
            totals[-1],
        )
    assert ceil(volume(27, 26, 3) * L**4) == 138790099179526312040196770695767039552
    assert list(map(max, zip(*tight))) == [
        134301262254280407205655381958340583424,
        106141320171012754923526415589453324288,
    ]
    assert list(map(max, zip(*totals))) == [
        135338886123788001689749776972162998272,
        123458550372281546404779943183774056448,
    ]
    assert max(map(max, totals)) < R
    print("All linear denominator checks passed.")


if __name__ == "__main__":
    verify()
