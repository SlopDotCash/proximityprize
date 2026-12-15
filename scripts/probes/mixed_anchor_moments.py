"""Exact half-rate bounds for mixed-anchor-moments.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()


from fractions import Fraction as F
from math import ceil

P_BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
N = 2**30
D = N // 2 - 1
A = 549453857
V = 6 * A - 2 * N
MIN_LIST = P_BLS // 2**128 + 1 - N // A
SCALE = 10**15
# Grid power, anchor power, ceiling of the ordered loss times SCALE.
BANDS = (
    (36, 45, 4),
    (43, 41, 16),
    (49, 38, 64),
    (58, 35, 217),
    (70, 32, 603),
    (86, 29, 1314),
    (103, 27, 2190),
    (125, 25, 2696),
    (165, 22, 1812),
    (245, 19, 267),
)


def mixed():
    """Charge each band of discarded nonidentity pairs at the smallest list."""
    assert N // A == 1 and V == 1149239494 and V > 2 * A > 2 * D
    assert MIN_LIST == 154095187621958656428822154526901524485
    loss = F(1, MIN_LIST)
    left = F(V - D, 2)
    step = (D - left) / len(BANDS)
    for a, b, units in BANDS:
        right = left + step
        assert a > 0 and b > 0 and 0 < left < right <= D and V > 2 * right
        maximum = F(D * a, a + b) ** a * F(D * b, a + b) ** b
        diagonal = A**a * (2 * D) ** b
        assert diagonal > maximum
        moment = maximum + (diagonal - maximum) / MIN_LIST
        floor = min(t**a * (V - 2 * t) ** b for t in (left, right))
        bound = moment / floor
        assert ceil(SCALE * bound) == units
        print("powers, rounded units", a, b, units)
        loss += bound
        left = right
    assert left == D
    assert sum(row[2] for row in BANDS) == 9183
    assert ceil(SCALE * loss) == 9178 and loss < F(1, 10**11)
    coefficient = F("0.499999999995")
    assert (1 - loss) / 2 > coefficient and coefficient * MIN_LIST > 2**125
    print("rounded total including identity", ceil(SCALE * loss))


def centered():
    """Check the centered even-power estimate for smaller lists."""
    c = F(D + 2 * A - N, 2)
    assert 0 < c <= F(A**2, N)
    assert D - c == c - (2 * A - N) > 0
    assert V - D - c > D - c
    for size, r, ppm in (
        (2**30 - 1, 12, 468455),
        (2**31 - 1, 12, 472997),
        (2**40, 16, 489627),
        (2**64, 26, 499229),
        (2**96, 38, 499972),
    ):
        assert r > 0 and r % 2 == 0
        loss = ((size - 1) * (D - c) ** r + (A + 2 * D - c) ** r) / (
            size * (V - D - c) ** r
        )
        rho = (1 + F(1, size) - loss) / 2
        assert ppm < 10**6 * rho < ppm + 1
        print("list, power, coefficient above ppm", size, r, ppm)


def multiplicities():
    """Check distinct-member, square and identity comparisons."""
    for e in (1, 2):
        for k in range(16):
            assert 11 * e * k * (k - 1) >= 222 * e * k - 136 * (e - 1) * k - 1232
    margin = 222 * 30 * A - 136 * 15 * D - 1232 * N - 11 * 15 * 14 * D
    assert margin == 1124297602 and 3 * A - N - D == 37748836
    print("distinct-member and square margins", margin, 3 * A - N - D)
    assert P_BLS > 43 and 0 < A - D and D > 0
    free = N - D - 42 * (A - D)
    assert free == 8387181
    print("identity example, unassigned sites", free)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for certificate verification")
    mixed()
    centered()
    multiplicities()
