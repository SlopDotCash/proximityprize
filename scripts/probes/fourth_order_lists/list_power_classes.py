"""Integer checks for the necessary list conditions in list-power-classes.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from math import gcd

N = 1 << 30
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = P >> 128
# Rate denominator, common failure ceiling, conjugate (class cap, rank, bits),
# BLS conjugate (power, cap, rank), BLS ordinary (power, cap, rank).
ROWS = (
    (2, 524287967, (22, 41, 17), (5, 5, 54), (13, 134, 33)),
    (4, 794820609, (39, 31, 13), (9, 17, 39), (23, 254, 27)),
    (8, 931135489, (58, 25, 10), (15, 119, 31), (29, 2148, 24)),
    (16, 1002438657, (124, 20, 9), (29, 624, 25), (61, 9723, 20)),
)


def rank_bound(m, cap, population):
    """Least rank whose coset capacity reaches population."""
    assert m >= 2 and cap > 0 and population > cap
    r = 1
    while cap * m**r < population:
        r += 1
    assert cap * m ** (r - 1) < population <= cap * m**r
    return r


def conjugate(a, d, m, roots):
    """Use the number of norm-one roots of unity and the integral map degree."""
    assert 1 < m < P and d < a <= N and roots >= 1
    common = roots * ((2 * d) // m)
    assert a * a > N * common
    cap = N * (a - common) // (a * a - N * common)
    return cap, rank_bound(m, cap, B + 1)


def ordinary(a, d, m):
    """Optimize the intersection bound over all common divisor degrees."""
    assert d < a < N and 1 < m < P and gcd(m, P - 1) == 1
    u, v = N - a, a - d

    def minimum(limit):
        # limit times denominator minus numerator. Evaluate the convex
        # quadratic at the two nearest integers after clipping its vertex.
        lead = (limit - 1) * (m - 1)
        linear = limit * (u - v) + (m - 1) * u + v
        x0 = min(a, max(v, linear // (2 * lead)))

        def value(x):
            return limit * (m * x * x - (x + u) * (x - v)) - (x + u) * ((m - 1) * x + v)

        return min(value(x0), value(min(a, x0 + 1)))

    lo, hi = 2, 1 << 22
    assert minimum(lo) <= 0 < minimum(hi)
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if minimum(mid) > 0:
            hi = mid
        else:
            lo = mid
    assert minimum(lo) <= 0 < minimum(lo + 1)
    return lo, rank_bound(m, lo, B)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions to check the inequalities")
    assert P % N == 1 and B == 154095187621958656428822154526901524485
    for q, ceiling, uniform, special, plain in ROWS:
        k = N // q
        a, d = N - ceiling + 1, k - 1
        m = 4 * q
        j = m.bit_length() - 1
        assert m == 1 << j and N % m == 0 and gcd(m, 2) == 2
        cap, r = conjugate(a, d, m, 2)
        assert (cap, r) == uniform[:2]
        bits = uniform[2]
        remaining = B + 1 - N // a
        assert (
            cap * 2 ** ((2 * j + 1) * bits)
            < remaining
            <= cap * 2 ** ((2 * j + 1) * (bits + 1))
        )
        power = special[0]
        assert gcd(power, P + 1) == 1
        assert conjugate(a, d, power, 1) == special[1:]
        assert ordinary(a, d, plain[0]) == plain[1:]
        extra = [ordinary(k + slack, d, 5) for slack in (N // 16, N // 8)]
        assert extra[0][1] >= 53 and extra[1][1] >= 54
        print(q, a, uniform, special, plain, extra)


if __name__ == "__main__":
    main()
