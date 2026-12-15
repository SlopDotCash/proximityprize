"""Half-rate mixed moments of arbitrary order. See higher-anchor-moments.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from functools import cache
from math import log2

P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
N = P // 2**128
LENGTH = 2**30
D = LENGTH // 2 - 1
A = 549453857
C = 3 * A - LENGTH
B = C - D
SCALE = 1 << 480


def ceil_div(x, y):
    return (x + y - 1) // y


def increase(x, num, den, exponent):
    """Multiply a nonnegative scaled bound by (num/den)^exponent and round up."""
    return ceil_div(x * num**exponent, den**exponent)


@cache
def simplex(a, b):
    return ceil_div(SCALE * a**a * b**b, (a + b) ** (a + b))


def check_bin(m, j, lo, hi, d, b, powers):
    """For [lo/d,hi/d] return an upper bound in units of 2^-480."""
    assert 2 <= j <= m and len(powers) == j - 1
    assert b > 0 and all(a >= 0 for a in powers)
    # T and U have common denominator md.
    t, u = m * d * C - hi, m * d * C - lo
    assert 0 < lo < hi <= 2 * d * D and 0 < t < u <= D * m * d
    # Track R_i / D^b with the same denominator T^a at every stage,
    # including the last, where we keep the pre-Markov numerator divided by T^a.
    bound = SCALE * m**b
    for i, a in enumerate(powers, 2):
        off = increase(simplex(a, b), D * m * d, t, a)
        diag = ceil_div(increase(bound, A * m * d, t, a), N)
        bound = (m - i + 1) ** b * (off + diag)
    return max(
        increase(bound, D * d, hi, b),
        increase(increase(bound, t, u, powers[-1]), D * d, lo, b),
    )


def propose(m, j, lo, hi, d, b):
    """Choose integer witnesses by a log-scale search. Only check_bin certifies them."""
    t = C - hi / (m * d)
    g, c = log2(D / t), log2(A / t)
    slope = log2((C - lo / (m * d)) / t)
    jump = b * log2(hi / lo)
    value = b * log2(m)
    powers = []
    for i in range(2, j + 1):

        def score(a, value=value, i=i):
            off = b * log2(b / (a + b))
            if a:
                off += a * (g + log2(a / (a + b)))
            diag = value - log2(N) + a * c
            penalty = max(0, jump - a * slope) if i == j else 0
            return max(off, diag) + log2(1 + 2 ** (-abs(off - diag))) + penalty

        left, right = 0, 3000
        while left + 1 < right:
            mid = (left + right) // 2
            if score(mid) > score(mid + 1):
                left = mid
            else:
                right = mid
        value, a = min((score(a), a) for a in range(left, right + 1))
        powers.append(a)
        value += b * log2(m - i + 1)
    return value + b * log2(d * D / hi), b, powers


def interval(m, r, d):
    """Charge rD < h <= (r+1)D, using the first m-r positions and completion."""
    bottom, top = max(m * B, r * D), (r + 1) * D
    if bottom >= top:
        assert bottom > top
        return 0
    j = m - r
    if j == 1:
        return ceil_div(SCALE, N)
    total = 0
    for k in range(d):
        lo = d * bottom + k * (top - bottom)
        args = (m, j, lo, lo + top - bottom, d)
        _, b, powers = min(propose(*args, b) for b in range(5, 76))
        total += check_bin(*args, b, powers)
    assert r in (0, 1)
    return ceil_div(total, N**r)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions to verify the inequalities")
    assert LENGTH // A == 1 and B == 37748836
    assert 14 * B < D < 15 * B and 28 * B < 2 * D < 29 * B and 42 * B < 3 * D < 43 * B
    assert N**2 > 2 * 2**252
    assert 6**2 * B > 2 * D
    # No collisions with both multiplier degrees <= D from order 13 on.
    for m, c in ((13, Fraction(13, 168)), (14, Fraction(1, 13))):
        scores = [k - c * k * (k - 1) / 2 for k in range(m + 1)]
        assert scores == sorted(scores)
        beta = max((2 * scores[k] - scores[m]) / k for k in range(1, m + 1))
        margin = 2 * m * A - c * m * (m - 1) * D - scores[m] * LENGTH - beta * D
        assert margin > 0
        print("order, slope, margin", m, beta, margin)
    bits = (36, 77, 105, 126, 142, 155, 167, 179, 190, 202, 215)
    for m in range(2, 29):
        first = interval(m, 0, 7 if m <= 3 else 4 if m == 5 else 5) if m <= 12 else 0
        second = interval(m, 1, 3 if m <= 14 else 1)
        loss = first + second + ceil_div(2 * SCALE, N**2)
        exponent = bits[m - 2] if m <= 12 else 252
        assert loss * 2**exponent < SCALE
        if m >= 15:
            assert first == 0 and second * 2**268 < SCALE
        if m == 2:
            assert loss * 10**14 < 792 * SCALE
            assert (SCALE - loss) * N > 2 * SCALE * 2**125
        if m == 3:
            assert loss * 10**26 < 534 * SCALE
            assert (SCALE - loss) * N**2 > 6 * SCALE * 2**251
            assert (SCALE - loss) * 10**24 > 6 * SCALE * 166666666666666666666665
        print(m, exponent, ceil_div(10**6 * loss * 2**exponent, SCALE))


if __name__ == "__main__":
    verify()
