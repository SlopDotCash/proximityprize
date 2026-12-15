#!/usr/bin/env python3
"""Two-anchor MCA certificate. See padded-deep-mca.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, prod

from probe_sponsor_mca_shortened_jets import BLS


def check(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


@lru_cache(None)
def classes(depth, cost):
    """Represent signed sibling differences up to exchanging child subtrees."""
    if depth == 0:
        return [(1, None)] if cost == 0 else []
    result = []
    # At the very bottom the two leaves have the same occupancy.
    for diff in range(1 + (depth >= 2) * min(2, cost)):
        for left in range(cost + 1 - diff):
            right = cost - left - diff
            for i, (a, u) in enumerate(classes(depth - 1, left)):
                for j, (b, v) in enumerate(classes(depth - 1, right)):
                    if diff == 0 and (left, i) > (right, j):
                        continue
                    mult = 2 if diff or (left, i) != (right, j) else 1
                    result.append((a * b * mult, (diff, u, v)))
    nodes = 2 ** (depth - 1) - 1
    expected = sum(comb(nodes, cost - j) * comb(cost - j, j) * 2**(cost - j)
                   for j in range(cost // 2 + 1))
    check(sum(n for n, _ in result) == expected, (depth, cost))
    return result


@lru_cache(None)
def count(tree, height):
    """Evaluate the size enumerator at 2^256. There are at most 252 sites."""
    if height < 0:
        return 0
    if tree is None:
        return int(height == 0)
    diff, u, v = tree
    return sum((comb(2, x + diff) * comb(2, x) *
                count(u, height - x - diff) * count(v, height - x))
               << (256 * (2 * x + diff)) for x in range(3 - diff))


def coefficient(tree, height, size):
    return (count(tree, height) >> (size * 256)) & (2**256 - 1)


def control():
    """Independently enumerate the 12-site tree (six pairs) by occupancy."""
    raw = Counter()
    for a, b, i, j, k, l in product(range(3), repeat=6):
        if a + i == a + j == b + k == b + l:
            occ = a, b, i, j, k, l
            raw[a - b, a + i, sum(occ)] += prod(comb(2, x) for x in occ)
    for diff in range(-2, 3):
        ((mult, tree),) = classes(2, abs(diff))
        check(mult == 1 + (diff != 0), diff)
        for h in range(5):
            for s in range(13):
                check(raw[diff, h, s] == coefficient(tree, h, s), (diff, h, s))


def certificate():
    weights = []
    for c in (0, 1):
        for cost in range(c, 6, 2):
            weights.extend((coefficient(tree, 7 - c, 130 - c), n)
                           for n, tree in classes(6, cost))
    weights.sort(reverse=True)
    cases = (
        ("BLS", BLS // 2**128, (40507, 51, 39448442184007482210018428443518441365432)),
        ("2^127", 2**127, (53327, 39, 43556212692594058811658358742361113083288)),
        ("2^128", 2**128, (285334, 7, 87112310521212340405584373399683915964760)),
    )
    for name, budget, expected in cases:
        target = 256 * (budget + 256)
        total = patterns = 0
        for weight, n in weights:
            check(weight > 0, name)
            used = min(n, (target - total + weight - 1) // weight)
            total += weight * used
            patterns += used
            if total >= target:
                break
        check(total >= target, total)
        gain = 2**22 // (2 * patterns)
        check((patterns, gain, total) == expected, (name, patterns, gain, total))
        print(f"budget {name}: {patterns} patterns, {total} masks, "
              f"{gain} extra agreements, failure at {124 * 2**22 + 1 - gain} errors")


if __name__ == "__main__":
    control()
    certificate()
