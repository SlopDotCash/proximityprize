#!/usr/bin/env python3
"""Check signed inversions and exact two-by-two sampling with a nonuniform law."""

import argparse
from itertools import combinations, product
from math import isqrt, prod


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def cover(p):
    """Construct a balanced square cover, checking the full order directly."""
    order = (p - 1) // 2
    for h in range(2, p):
        g = h * h % p
        powers = {1}
        x = g
        while x not in powers:
            powers.add(x)
            x = x * g % p
        if len(powers) == order:
            break
    check(len(powers) == order, "square generator")
    width = isqrt(order - 1) + 1
    height = (order + width - 1) // width
    extra = width * height - order
    return (
        [pow(g, i, p) for i in range(width)],
        [pow(g, extra - width * j, p) for j in range(height)],
    )


def trade(subset):
    """On transversals, switching the choice in any pair reverses this sign."""
    if len({i // 2 for i in subset}) != 3:
        return 0
    return prod(1 if i % 2 == 0 else -1 for i in subset)


def run(p):
    check(all(p % j for j in range(2, isqrt(p) + 1)), "prime modulus")
    squares = {j * j % p for j in range(1, p)}
    first, second = cover(p)
    rows, cols = range(6), range(6, 12)

    def chi(x):
        return 0 if x % p == 0 else (1 if x % p in squares else -1)

    def admissible(u, v, pole, signs):
        a = [pow(x - pole, -1, p) for x in u]
        b = [pow(y - pole, -1, p) for y in v]
        differences = [(x - y) % p for x, y in product(a, b)]
        check([chi(d) for d in differences] == signs, "retained signs")
        if len(set(differences)) != 9:
            return False
        left = {s * d % p for s, d in product(first, differences)}
        right = {s * d % p for s, d in product(second, differences)}
        if len(left) != 9 * len(first) or len(right) != 9 * len(second):
            return False
        check(2 * len(left & right) == 81 + sum(signs) ** 2, "intersection count")
        return True

    def sample_law():
        for u, v in product(combinations(rows, 3), combinations(cols, 3)):
            # Any prescription on at most two labels misses at least one pair.
            weight = 1 + trade(u) * trade(v)
            signs = [chi(x - y) for x, y in product(u, v)]
            yield (frozenset(u), frozenset(v), weight, signs)

    outcomes = list(sample_law())
    check(len(outcomes) == 400, "uniform support size")
    count = 0
    for u, v, weight, signs in outcomes:
        if weight == 0:
            continue
        witnesses = 0
        for r in range(12, p):
            if not all(chi(x - r) == 1 for x in u):
                continue
            if not all(chi(y - r) == chi(-1) for y in v):
                continue
            if admissible(sorted(u), sorted(v), r, signs):
                witnesses += 1
                if witnesses == 2:
                    break
        check(witnesses == 2, "two distinct admissible poles for every outcome")
        count += witnesses

    events = 0
    for i, j in product(range(3), repeat=2):
        for d, e in product(combinations(rows, i), combinations(cols, j)):
            check(
                sum(w - 1 for u, v, w, _ in outcomes if u.issuperset(d) and v.issuperset(e))
                == 0,
                "joint mass",
            )
            events += 1
    delta = [
        sum((w - 1) * sum(signs) ** r for _, _, w, signs in outcomes)
        for r in range(4)
    ]
    check(delta[:3] == [0, 0, 0], "moments through order two")
    check(delta[3] != 0, "third moment separates the two laws")
    print(f"p={p} events={events} inversions={count} moment_differences={delta}")


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    for prime in (65537, 65539):
        run(prime)
