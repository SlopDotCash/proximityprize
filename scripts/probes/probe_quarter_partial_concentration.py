"""Exact arithmetic for quarter-partial-concentration.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F

K = 2**28
FIRST = 447392428
LAST = 449088962
D = 6 * LAST - 10 * K - 1
assert D == 10179211 and LAST - FIRST + 1 == 1696535
assert 21 * D < K
assert -(-(K - 3 * D) // 6) == 39649638
rows = [
    (3, 15, 5),
    (4, 8, 6072475),
    (6, 5, 1254081),
    (8, 4, 3462675),
    (13, 3, 72586),
    (18, 3, 394733),
]
for s, (r, q, lower) in enumerate(rows, 1):
    num = q * (r - 2) - r
    assert num > 0
    c = num**2 / (r * sum(F((q - j) ** 2, j) for j in range(1, q)))
    excess = c - (r - 2 - s)
    assert excess > 0

    def bound(d, excess=excess, s=s):
        return -(-(excess * F(3 * K - d, 3 * s) - F((8 + s) * d, 3) - 8) // 4)

    assert bound(D) == lower
    if s == 1:
        assert bound(D + 6) == 0
    print(s, r, q, c, lower)
