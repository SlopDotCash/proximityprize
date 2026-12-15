"""Exact arithmetic and small cycle checks for quarter-branch-concentration.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from math import gcd, lcm

D = 2**28 - 2


def threshold(s, q, t, expected_coefficient, expected):
    m, r = D // s, s + 2
    assert 2**30 == 4 * s * m + 8
    coefficient = r * sum(Fraction((q - l) ** 2, l) for l in range(1, q))
    assert coefficient == expected_coefficient

    def gap(L):
        C = (r - 2) * m + 2 + L
        upper = (24 + 4 * L) * m + 2 * C
        return 2 * t * (q * C - r * m) - coefficient * t * t - upper

    assert gap(1) < gap(0)
    assert gap(expected - 1) > 0 >= gap(expected)
    print(
        f"s={s}, degree={m}, retained targets={r}, outside ramification >= {expected}"
    )


def partitions(total, minimum=1):
    if total == 0:
        yield ()
    for first in range(minimum, total + 1):
        for tail in partitions(total - first, first):
            yield (first,) + tail


def verify_cycles(lengths):
    m = sum(lengths)
    points = index = equal = sum_x = sum_y = 0
    for x in lengths:
        for y in lengths:
            g, e = gcd(x, y), lcm(x, y)
            alpha, beta = e // x, e // y
            points += g
            index += g * (e - 1)
            equal += g * (alpha == beta == 1)
            sum_x += g * alpha
            sum_y += g * beta
            assert 1 - Fraction(1, e) <= 2 - Fraction(1, x) - Fraction(1, y)
    assert index + points == m * m
    assert index <= 2 * m * (m - len(lengths))
    assert sum_x == sum_y == m * len(lengths)
    assert equal == sum(l * lengths.count(l) ** 2 for l in set(lengths))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    threshold(1, 14, 2920968, Fraction(4508441, 4290), 8350693)
    threshold(2, 7, 6418779, Fraction(1141, 5), 17512595)
    assert (8350693 - 2 + 1) // 2 == 4175346
    assert (D * D + 28 * D + 3) // (28 * D + 4) == 9586981
    count = 0
    for size in range(1, 17):
        for cycles in partitions(size):
            verify_cycles(cycles)
            count += 1
    print(f"Verified pair identities on {count} cycle types through degree 16")
