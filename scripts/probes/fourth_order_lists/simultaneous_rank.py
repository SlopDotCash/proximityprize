"""Bound the rank of all site conditions at once. See simultaneous-rank.md.

All computations are on integer dimensions. The saving already includes
the number of sites, so it must be subtracted from n * R, not R.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

import itertools
from math import comb

if __package__:
    from . import compressed_contact as cc
else:
    import compressed_contact as cc

N = cc.N


def triangular(n):
    return n * (n + 1) // 2


def ceiling_sum(n, d):
    """Sum ceil(i/d) over 1 <= i <= n, including empty ranges."""
    q, r = divmod(max(0, n), d)
    return d * triangular(q) + (q + 1) * r


def height_sum(a, C):
    """Sum max(ceil(i/5), ceil((i-C)/4)) for positive i through a."""
    if a <= 5 * C:
        return ceiling_sum(a, 5)
    return triangular(C) + ceiling_sum(a - C, 4)


def quartic_sum(f, lo, hi):
    """Sum an integer quasi-polynomial of period four and degree <=4."""
    if hi - lo < 20:
        return sum(f(r) for r in range(lo, hi))
    total = 0
    for r in range(lo, lo + 4):
        length = (hi - r + 3) // 4
        diff = [f(r + 4 * j) for j in range(5)]
        for k in range(1, 6):
            total += comb(length, k) * diff[0]
            diff = [b - a for a, b in itertools.pairwise(diff)]
    return total


def batch(y, c, a):
    """Sum the height for one x, y=W-x, through remaining contact a."""
    if a <= 0:
        return 0
    stop = min(c, y // 3) + 1
    split = max(0, min(stop, c - (a + 4) // 5 + 1))

    def count(r):
        return (y - 3 * r + 2) ** 2 // 4

    return ceiling_sum(a, 5) * quartic_sum(count, 0, split) + quartic_sum(
        lambda r: count(r) * height_sum(a, c - r), split, stop
    )


def discount(m, W, v, c, L, D, tilt=False):
    """Return rank saving and smallest x used in a closed discarded set."""
    limit = L + (W if tilt else 0)
    assert min(m, W, v, c) >= 0 and D > 0 and D * v <= limit
    gain = 0
    start = min(v, W) + 1
    for x in range(min(v, W), (W + 1) // 2 - 1, -1):
        first = x
        if 5 * D > N:
            first = max(x, (5 * limit - N * (m + x)) // (5 * D - N) + 1)
        if first > v:
            break
        count = quartic_sum(
            lambda r, x=x: (W - x - 3 * r + 2) ** 2 // 4, 0, min(c, (W - x) // 3) + 1
        )
        widths = (v - first + 1) * limit - D * (triangular(v) - triangular(first - 1))
        h = batch(W - x, c, m + x - first) - batch(W - x, c, m + x - v - 1)
        part = N * h - widths * count
        if part <= 0:
            break
        start = x
        gain += part
    return gain, start


def verify():
    """Compare with explicit heights, local Taylor matrices and finite sums."""
    if not __debug__:
        raise RuntimeError("Run checks with assertions enabled")

    def height(b, C):
        return max(0, (b + 4) // 5, (b - C + 3) // 4)

    for a in range(-3, 211):
        for C in range(46):
            assert height_sum(a, C) == sum(height(i, C) for i in range(1, a + 1))
    for y, c, a in itertools.product(
        range(0, 191, 5), (0, 2, 27, 64), (1, 7, 56, 151, 198)
    ):
        expected = sum(
            ((y - 3 * r + 2) ** 2 // 4) * sum(height(i, c - r) for i in range(1, a + 1))
            for r in range(min(c, y // 3) + 1)
        )
        assert batch(y, c, a) == expected

    def monomials(x, W, c):
        for r in range(min(x, c) + 1):
            for a in range(x - r + 1):
                for j in range(x - r - a + 1):
                    h = x + j + 2 * a + 3 * r
                    if h <= W:
                        yield h, r

    cases = 0
    for x, extra, m, c in itertools.product(
        range(1, 7), (0, 2, 4), (1, 4, 5, 7, 10), range(3)
    ):
        W = x + extra
        direct = cc.mp.tq.direct
        delta = direct(m, x, W, c)[1] - direct(m - 1, x - 1, W, c)[1]
        bound = sum(max(height(m, c - r), m - x + h - W) for h, r in monomials(x, W, c))
        assert delta >= bound, (x, W, m, c, delta, bound)
        cases += 1

    positive = 0
    for rate, tilt, offset in itertools.product(
        (2, 4, 8, 16), (False, True), (0, N // 4, N, 2 * N)
    ):
        m, W, v, c = 5, 6, 4, 1
        D = N // rate - 1
        L = D * v + offset
        gain, start = discount(m, W, v, c, L, D, tilt)
        limit = L + (W if tilt else 0)
        pairs = {
            (t, x)
            for x in range(start, min(v, W) + 1)
            for t in range(x, v + 1)
            if 5 * D <= N or 5 * (limit - D * t) < N * (m - t + x)
        }
        assert all((t + 1, x) in pairs for t, x in pairs if t < v)
        assert all((t, x + 1) in pairs for t, x in pairs if x < min(t, W))
        expected = sum(
            N * height(m - t + x, c - r) - (limit - D * t)
            for t, x in pairs
            for h, r in monomials(x, W, c)
        )
        assert gain == expected >= 0
        positive += gain > 0
    assert positive > 0
    print(f"Passed {cases} local matrix checks and 32 finite sums ({positive} strict)")


if __name__ == "__main__":
    verify()
