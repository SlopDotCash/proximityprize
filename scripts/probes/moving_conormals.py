"""Multiplicity bounds and conormal degree inequalities for moving-conormals.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: moving_conormals.py")

from fractions import Fraction
from functools import cache
from math import comb

N = 1 << 30
T = 9
D = T - 1
CASES = (
    (32, 77, 278921216, 278924872, 278832534),
    (64, 107, 142606336, 142635478, 142586875),
    (128, 244, 71303168, 71305195, 71294104),
)


def verify_inclusion(q):
    """Uniform counts over every choice of omitted exponents and every sum."""
    counts = [[0] * q for _ in range(T + 1)]
    counts[0][0] = 1
    for i in range(q):
        for b in range(T, 0, -1):
            counts[b] = [
                v + counts[b - 1][(x - i) % q] for x, v in enumerate(counts[b])
            ]
    assert all(sum(c) == comb(q, i) for i, c in enumerate(counts))

    @cache
    def bounds(size, b):
        if not b:
            return 0, 1
        if size == q:
            return min(counts[b]), max(counts[b])
        a, z = bounds(size + 1, b)
        low, high = bounds(size, b - 1)
        return max(0, a - high), min(z - low, comb(size, b - 1) // b)

    assert bounds(q - 1, T)[0] > 0
    diag, off = bounds(q - 2, T - 1), bounds(q - 3, T - 2)
    delta = Fraction(sum(diag) - sum(off), 2)
    width = diag[1] - diag[0]
    error = width + (q - 2) * (off[1] - off[0])
    assert error < delta and T * width / (delta - error) < Fraction(1, 50)
    # After exposing at least one root, the weights distort the probabilities
    # by at most 51/49. Use disjoint pairs to improve small remaining sizes.
    upper = []
    for b in range(2, T):
        size = q - 1 - T + b
        pairs = size - b + 1 - q // 2
        den = max(
            bounds(size, b)[0],
            -(-comb(size, b - 2) * pairs // comb(b, 2)),
        )
        assert pairs > 0 and den > 0
        upper.append(Fraction(bounds(size - 1, b - 1)[1], den))
    assert max(upper) * Fraction(51, 49) < Fraction(T, q - 1)
    print(q, "diagonal", diag, "off diagonal", off, "conditional", max(upper))


def cutoff(q, r):
    h = N // q
    a = D * h - 1 - r
    c = 2 * h + r
    hits = 10 * h - 1
    degree = r + (r + D) // D - 1
    assert D <= r and degree == r + r // D
    assert 0 < c < T * h and a > 0 and N == q * h
    assert h * (T * (q - 1) + degree * T) > c * (q - 1 - T)
    slope = a * (q - 1 + degree)
    limit = hits * slope // (slope + c * (T + degree))
    assert D * h - 1 < limit < hits
    assert slope * (hits - limit) >= c * (T + degree) * limit
    assert slope * (hits - limit - 1) < c * (T + degree) * (limit + 1)
    return limit


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for q, r, target, expected, adjacent in CASES:
        verify_inclusion(q)
        assert cutoff(q, r) == expected >= target > adjacent == cutoff(q, r + 1)
        print(q, "order", r, "cutoff", expected, "next order", adjacent)


if __name__ == "__main__":
    verify()
