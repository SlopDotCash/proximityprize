"""Integer checks for the deformation staircase and the generic projection lift."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

q = 52435875175126190479447740508185965837690552500527637822603658699938581184513
n = 2**30
B = q // 2**128


def test(rate, t, g):
    k = n // rate
    R = B + g
    assert 1 < R < 2**128 and R * (R - 1) // 2 < q
    D = isqrt(2 * R - 1) + 1
    assert D < q and (D + 2) * (D + 1) > 2 * R
    assert n * k > t * t
    mu = Fraction(2 * n * g * (q - n) - n * (6 * k * D + t) * R, (n * k - t * t) * R)
    assert mu > 0
    cap = R // mu
    assert cap < q and mu > cap**2 + cap
    assert mu > cap + 1
    print(
        "rate 1/",
        rate,
        "t",
        t,
        "g",
        g,
        "minimum rows per degree",
        -(-mu.numerator // mu.denominator),
        "degree cap",
        cap,
        "fraction x 10^9",
        int(mu * 10**9 / R),
    )
    return mu, cap


def rigidity(rate, t):
    k = n // rate
    d = k
    A = Fraction(d * n - t * t, n)
    cost = Fraction(t * t * (t - k), n * (n - t + k))
    assert 0 < 2 * cost < A
    g = int((A - cost) * B**2 / (2 * (q - n))) + 1
    R = B + g
    m, cap = test(rate, t, g)
    assert 2 * m > R and cap == 1
    assert 2 * g * (q - n) > (A - cost) * R**2 + (4 * k + t) * R
    print("sufficient rigidity", g, "pair penalty", int(cost))
    return g


if __name__ == "__main__":
    cases = [
        (2, 553650416, 270, 56921205, 55895056),
        (4, 281018368, 349, 44126961, 43929497),
        (8, 146800640, 596, 25845526, 25791641),
        (16, 73400320, 1090, 14058860, 14052165),
        (2, 597500238, 332, 46276840, 41771569),
    ]
    for rate, t, floor, J, g in cases:
        m, cap = test(rate, t, 1)
        assert m >= floor * 10**28 and cap == J
        assert n - t + n // rate >= t
        assert rigidity(rate, t) == g
