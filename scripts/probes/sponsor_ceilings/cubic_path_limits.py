"""Hölder bound and an extra-anchor obstruction. See new-quotient-limits.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from functools import cache

BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = BLS // 2**128


def bound(depth, size, a, b):
    """Evaluate the uniform-tree generating functions exactly at a/b."""
    assert 0 < a <= b and 0 <= size < 2**depth
    f = [1]
    for j in range(1, depth + 1):
        f = [
            (b * f[u] ** 2 if u < len(f) else 0) + (a * f[u - 1] ** 2 if u else 0)
            for u in range(j + 1)
        ]
    return max(f) // (a**size * b ** (2**depth - 1 - size))


def direct():
    profiles = Counter()
    for mask in range(1 << 15):
        paths = []
        for leaf in range(8, 16):
            j, v = leaf, 0
            while j:
                v += (mask >> (j - 1)) & 1
                j //= 2
            paths.append(v)
        profiles[tuple(paths), mask.bit_count()] += 1
    for a in range(1, 5):
        for (_, size), pop in profiles.items():
            assert pop <= bound(4, size, a, 4)
    print("32768 binary trees checked")


@cache
def balanced(d, v, w, t, r):
    """Oriented paths with equal occupancies at sibling pairs."""
    if min(v, w, t, r) < 0 or max(v, w) > d or r > 2 or t > 2 * ((1 << d) - 1) or t < r:
        return 0
    if d == 1:
        return int(v in (0, 1) and w in (0, 1) and v + w == r == t)
    total = 0
    for a in range(2):
        b = r - a
        if b not in (0, 1):
            continue
        for s in range(3):
            for i in range(t - r + 1):
                total += balanced(d - 1, v - a, w - b, i, s) * balanced(
                    d - 1, v - a, w - b, t - r - i, s
                )
    return total


def check_anchor():
    n = 16
    ordinary = [j for j in range(1, n) if j != n // 2]
    hist = Counter()
    for mask in range(1 << len(ordinary)):
        chosen = {j for i, j in enumerate(ordinary) if mask >> i & 1}
        if any(
            len(chosen & {j, n - j}) != len(chosen & {n // 2 + j, n // 2 - j})
            for j in range(1, n // 4)
        ):
            continue
        paths = set()
        for leaf in range(1, n, 2):
            j, u = leaf, 0
            while j:
                u += j in chosen
                j = -2 * j % n
            paths.add(u)
        if len(paths) == 1:
            hist[paths.pop(), len(chosen)] += 1
    for u in range(4):
        for size in range(15):
            assert hist[u, size] == sum(balanced(3, u, u, size, r) for r in range(3))
    top = max((sum(balanced(8, u, u, 133, r) for r in range(3)), u) for u in range(9))
    assert top == (125085568660620120726918196, 3) and top[0] < BUDGET
    print("16384 extra-anchor controls and size 133 maximum", top)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    direct()
    check_anchor()
    for depth, a, b, expected in [
        (8, 5, 8, 364594550741293673588645),
        (9, 5, 11, 56954197073393723021530462709),
        (10, 5, 13, 68511969486012970977760712644471),
    ]:
        upper = bound(depth, 68, a, b)
        assert upper == expected
        assert 2 * (1 << (30 - depth)) * upper < BUDGET
        print("order", 2**depth, "upper", upper, "minimum vectors", BUDGET // upper + 1)
    pop = 780065740149614783437684101026995903093214576
    assert (pop + 255) // 256 == 3047131797459432747803453519636702746457870
