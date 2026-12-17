"""Exact checks for logarithmic-jet.md. Run with python3 -B."""
if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: logarithmic_jet.py")

from fractions import Fraction as Q
from itertools import product
from math import ceil, factorial

K = 2**29
L = K + 4
A = 722375000
MIN_PRIME = (
    52435875175126190479447740508185965837690552500527637822603658699938581184513
)
REQUIRED = 146759943553630590310599705471681762236


def test_division():
    # Formal polynomial identity in P, z, T, M, C2, C1, C0, E, A*, D0T, R.
    # Each degree is at most two, so a tensor grid of three values suffices.
    # Eliminate R via R=EM. The -R*z^2 term is common to both sides.
    for P, z, T, M, c2, c1, c0, E, a, b in product(range(3), repeat=10):
        J = P * z - T
        numerator = c2 * J**2 + M * c1 * J + M**2 * c0 + E * P * (a * J + M * b)
        constant = c2 * T**2 - M * c1 * T + M**2 * c0 + E * P * (M * b - a * T)
        linear = M * c1 - 2 * c2 * T
        assert numerator == P**2 * (c2 * z**2 + E * a * z) + P * linear * z + constant


def gradings(d):
    # Each row gives y,v,h,z, increment, B cap, lower and upper P grades,
    # then the three bounds on C2,C1,C0.
    for y, v, h, z, step, cap, lo, hi, c2, c1, c0 in (
        (1, 1, 1, 0, d - 2, d - 1, 1, d - 1, d - 2, d - 1, d),
        (0, 1, 2, 1, 6, 7, 2, 7, 5, 8, 11),
        (0, 0, 1, 1, 1, 1, 1, 1, 0, 2, 3),
    ):
        for p in range(lo, hi + 1):
            m = p - h
            e = cap - p
            r = e + m
            raise0 = max(0, v - y, h - v)
            t = p + raise0
            j = max(p + z, t)
            a = max(m + raise0, t - h)
            # C2 J², MC1 J, M² C0, EP A* J, EP M D0 T.
            terms = (
                c2 + 2 * j,
                m + c1 + j,
                2 * m + c0,
                e + p + a + j,
                e + p + m + t + raise0,
            )
            assert max(terms) - 2 * p - z <= step
            # R*z² partial_z, Vh partial_h, R D0, R, DR.
            assert max(r + z, e + j - h, r + raise0, r) <= step
            # Extra R powers to reach L, tested at both ends of the affine range.
            for i in (0, L - 1):
                assert y + i * step + (L - i) * r <= L * step + y


def triangle(d):
    # Exact moments of the unit triangle with area normalized to one.
    def mean(i, j):
        return Q(2 * factorial(i) * factorial(j), factorial(i + j + 2))

    W = {(0, 0): 6, (1, 0): -2, (0, 1): -1}
    e = d - 2 + Q(1, L)
    w = sum(c * mean(i, j) for (i, j), c in W.items())
    hw = sum(c * mean(i + 1, j) for (i, j), c in W.items())
    ww = sum(
        c * b * mean(i + r, j + s) for (i, j), c in W.items() for (r, s), b in W.items()
    )
    assert (w, hw, ww) == (5, Q(19, 12), Q(151, 6))
    volume = 12 * (e * w - hw - ww / 2)
    assert volume == 60 * e - 170
    assert all(0 <= 6 - 2 * h - z <= e - h for h, z in [(0, 0), (0, 1), (1, 0)])
    return ceil(volume * L**4)


def section(d, split):
    # The proper cofactor for the complementary words uses the published
    # all-grade support. Its source counts are replayed by movable_branches_population.py.
    mass = (
        69237110499554174600911070170,
        68280989182641180372060465301,
        67327963599443231314656139147,
        66379469207178642178413627568,
    )[d - 24]
    surplus = 12156041765705604665816970470487405868
    eta = A - (K - 1) + 4 - split
    assert 0 < eta and 480000 * 2 * K + 5 < MIN_PRIME // 2**128
    assert (surplus - 1) // mass - eta == (67095, 525573, 45579, 625448)[d - 24]
    u, z = 645868, 355147
    phi = Q(12**2, 288) * (144 * (d * z + 11 * u) + (36 * d - 25 * 12) * 11 * z)
    assert u < K - 2600 and z < K - 2600 and d >= 12
    return ceil(Q(8, 3) * (K + 80) ** 3 * phi)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert max(K + 3, 31275506287 + 4, 32 * 10**7 + 200) < MIN_PRIME
    assert 6 * A >= 2 * K and 10 * (A - K) >= 2 * K and 10**7 < A - K + 1
    test_division()
    direct = []
    totals = []
    alternatives = []
    for d, split in zip(
        range(24, 28), (10**7, 8 * 10**6, 5 * 10**6, 3 * 10**6), strict=True
    ):
        gradings(d)
        high = triangle(d)
        low = section(d, split)
        degree = (4 * (d - 1) * 8**3 - Q(11, 6) * 8**4) / 6
        hankel = ceil(degree * L**3 * (12 * split + 70))
        direct.append(high)
        totals.append(high + low)
        alternatives.append(max(high, hankel) + low)
        print(
            "d, direct, cofactor, total, either alternative",
            d,
            high,
            low,
            totals[-1],
            alternatives[-1],
        )
    assert max(direct) == 110492080451826223737661327399002128640
    assert max(totals) == 111529704321333818221755722412824543488
    assert max(alternatives) == 123458550372281546404779943183774056448 < REQUIRED


if __name__ == "__main__":
    verify()
