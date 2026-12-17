"""Exact arithmetic for the secant proof at combined dimension 132."""

import argparse
from functools import cache
from math import comb

N = 2**30
D = 2**29 - 1
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = BLS // 2**128
MIN_HITS = 546127307
MAX_SIZE = 152338837105796110652869396330325928600


@cache
def cap(i, j, corner=7):
    """Pascal contraction, with the two pencil boundaries and two small cells."""
    assert min(i, j) >= 1
    if min(i, j) == 1:
        return j
    if j == 2:
        return 2 + max(0, i - 5)
    if i == 2:
        return j + comb(1 + max(0, j - 4), 2)
    if (i, j) == (3, 3):
        return 4
    if (i, j) == (3, 4):
        return corner
    return cap(i - 1, j, corner) + cap(i, j - 1, corner)


def paths(i, j):
    """Sum terminal values over paths stopped on first reaching a boundary."""
    assert i >= 4 and j >= 5

    def ways(x, y):
        return comb(x + y, x) if min(x, y) >= 0 else 0

    # To (3,4) from either direction. Paths to (3,3) must come through (4,3).
    result = 7 * ways(i - 3, j - 4) + 4 * ways(i - 4, j - 3)
    # All other exits to i=2 and j=2.
    for y in range(5, j + 1):
        result += ways(i - 3, j - y) * (y + (y - 3) * (y - 4) // 2)
    for x in range(4, i + 1):
        result += ways(i - x, j - 3) * max(2, x - 3)
    return result


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    assert MIN_HITS == D + D // 58 + 1 <= 549453955
    assert B == 154095187621958656428822154526901524485
    assert comb(130, 65) < MAX_SIZE < B
    assert B - MAX_SIZE == 1756350516162545775952758196575595885
    for total in (131, 132):
        eligible = [r for r in range(total + 1) if comb(total, r) > B]
        assert eligible == list(range(62, 70) if total == 131 else range(59, 74))
        discarded = max(comb(total, r) for r in range(total + 1) if r not in eligible)
        assert discarded <= MAX_SIZE
        rows = []
        for r in eligible:
            s = total - r
            assert max(D // (r - 1), (N - MIN_HITS) // s) < MIN_HITS - D
            # d_U <= (r-1)+2, d_V <= s+3, respectively.
            u = comb(s + r - 1 + 2 + 3, s) // (s + 1)
            v = comb(r + s + 3 + 1, r) // (r + 1)
            high = cap(r, s + 1)
            assert high == paths(r, s + 1)
            assert max(u, v, high) <= MAX_SIZE
            rows.append((u, v, high))
        maxima = tuple(map(max, zip(*rows, strict=True)))
        print(total, "low U, low V, secants", maxima)
    assert cap(66, 67) == MAX_SIZE == maxima[-1]
    # Both tempting relaxations leave the balanced range open.
    assert cap(66, 67, 8) > B
    assert comb(132 + 5, 68) // 69 > B
    print("maximum, margin", MAX_SIZE, B - MAX_SIZE)


if __name__ == "__main__":
    main()
