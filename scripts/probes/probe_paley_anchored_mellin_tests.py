#!/usr/bin/env python3
"""Check exact anchored moment matrices against actual projective four-set counts."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from math import comb, perm

from probe_paley_quartic_design_relaxation import pair_psd


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def bracket(p, x, y):
    """Use p for infinity, with lift (1, 0)."""
    if x == p:
        return int(y != p)
    if y == p:
        return -1
    return (x - y) % p


def ratio(p, a, b, c, d):
    numerator = bracket(p, c, a) * bracket(p, d, b)
    denominator = bracket(p, c, b) * bracket(p, d, a)
    return numerator * pow(denominator, -1, p) % p


def is_singular(p, sites):
    """Compute the determinant mod 3 on the given four sites."""
    def sign(x, y):
        value = pow(bracket(p, x, y), (p - 1) // 2, p)
        return -1 if value == p - 1 else value

    a, b, c, d = sites
    cycles = ((a, b, c, d), (a, b, d, c), (a, c, b, d))
    total = sum(sign(i, j) * sign(j, k) * sign(k, l) * sign(l, i)
                for i, j, k, l in cycles)
    return (3 - 2 * total) % 3 == 0


def orbit_histogram(p, support, k):
    remaining = set(support)
    histogram = Counter()
    while remaining:
        representative = min(remaining)
        orbit = Counter(ratio(p, *order) for order in permutations((p, 0, 1, representative)))
        require(orbit.keys() <= remaining, "orbit crosses a support boundary")
        count, remainder = divmod(comb(k, 4) * len(orbit), len(support))
        require(not remainder, "fractional orbit count")
        for value, multiplicity in orbit.items():
            histogram[value] += count * multiplicity
        remaining.difference_update(orbit)
    require(sum(histogram.values()) == perm(k, 4), "incorrect total count")
    require(len(set(histogram.values())) == 1, "unequal weights on support")
    return histogram


def anchored_matrices(p, k, law, check_local):
    v = p + 1
    moments = [Fraction(perm(k, j), perm(v, j)) for j in range(4)]
    local = {}
    for value in range(2, p):
        quartic = moments + [Fraction(perm(k, 4), perm(v, 3)) * law[value]]
        local[value] = [
            sum((-1) ** h * comb(4 - j, h) * quartic[j + h] for h in range(5 - j))
            for j in range(5)
        ]
        if check_local:
            masses = local[value]
            require(min(masses) >= 0, "negative assignment")
            require(sum(comb(4, j) * masses[j] for j in range(5)) == 1, "bad local mass")
            require(all((q * perm(v, 3)).denominator == 1 for q in masses),
                    "fractional ordered color count")

    tests = []
    for ones in range(3):
        probability = Fraction(perm(k, ones) * perm(v - k, 2 - ones), perm(v, 2))
        single = Fraction(k - ones, p - 1)
        matrix = [[Fraction(1)] + [single] * (p - 1)]
        for z in range(1, p):
            row = [single]
            for w in range(1, p):
                if w == z:
                    row.append(single)
                else:
                    value = w * pow(z, -1, p) % p
                    row.append(local[value][ones + 2] / probability)
            require(sum(row[1:]) == (k - ones) * single, "size contraction failed")
            matrix.append(row)
        require(matrix == [list(row) for row in zip(*matrix)], "asymmetric conditional matrix")
        tests.append(pair_psd(matrix))
    return tests


def count_extreme_sets(p, support, k, target):
    """Normalize three sites. Remaining sites must have supported ratios with this triple."""
    fixed = (p, 0, 1)
    count = 0
    for tail in combinations(sorted(support), k - 3):
        if all(is_singular(p, sites) == target for sites in combinations(fixed + tail, 4)):
            count += 1
    return count


def check(p):
    target = p % 4 == 1
    support = {x for x in range(2, p) if is_singular(p, (p, 0, 1, x)) == target}
    histogram = orbit_histogram(p, support, 7)
    law = {x: Fraction(histogram[x], perm(7, 4)) for x in range(2, p)}
    require(all(anchored_matrices(p, 7, law, True)), "anchored PSD failed at size seven")
    require(not anchored_matrices(p, 8, law, False)[2], "missed indefinite control")
    six = count_extreme_sets(p, support, 6, target)
    require(six > 0, "no six-site witness")
    require(count_extreme_sets(p, support, 7, target) == 0, "unexpected seven-site witness")
    print(f"p={p}, support={len(support)}, count per ratio={histogram[min(support)]}, "
          f"all anchored tests pass at 7, normalized six-site sets={six}, seven-site sets=0")


def check_three_anchors():
    """Use uniform compatible five-sets and normalize the three anchors by projectivities."""
    p, k = 83, 10
    fixed = (p, 0, 1)
    others = range(2, p)
    edges = {
        tail for tail in combinations(others, 2)
        if all(not is_singular(p, quad) for quad in combinations(fixed + tail, 4))
    }
    degree = Counter(z for edge in edges for z in edge)
    # Each five-set contains ten triples, and each triple lies in the same number of five-sets.
    top = Fraction(10 * comb(k, 5), comb(p + 1, 3) * len(edges))
    lower = [Fraction(perm(k, i), perm(p + 1, i)) for i in range(4)]

    @cache
    def moment(sites):
        if len(sites) < 4:
            return lower[len(sites)]
        if len(sites) == 4:
            return top * degree[ratio(p, *sites)] / (k - 4)
        return top if sites[3:] in edges else Fraction(0)

    for c in range(4):
        def conditioned(tail):
            return sum((-1)**r * moment(fixed[:c] + extra + tail)
                       for r in range(4 - c) for extra in combinations(fixed[c:], r))

        block = [[conditioned(())] + [conditioned((z,)) for z in others]]
        for z in others:
            row = [conditioned((z,))]
            row.extend(conditioned(tuple(sorted({w, z}))) for w in others)
            block.append(row)
        require(all(sum(row[1:]) == (k - c) * row[0] for row in block), "three-anchor size")
        require(pair_psd(block), "indefinite three-anchor block")
        for i, j in combinations(range(1, len(block)), 2):
            pair = block[i][j]
            first, second = block[i][0], block[j][0]
            masses = pair, first - pair, second - pair, block[0][0] - first - second + pair
            require(min(masses) >= 0, "negative five-site assignment")

    squares = {x*x % p for x in range(1, p)}
    outgoing = [frozenset((x - a) % p for a in squares) for x in range(p)]

    @cache
    def longest_order(remaining):
        return max((1 + longest_order(remaining & outgoing[x]) for x in remaining), default=0)

    # A projective extremizer becomes a transitive tournament after removing a pivot.
    # A square affine dilation and translation place the first directed edge at 1 -> 0.
    maximum = 3 + longest_order(outgoing[1] & outgoing[0])
    require(maximum == k - 1, "incorrect projective maximum")
    print(f"p={p}, three anchors, all assignment and PSD tests pass at {k}, true maximum={maximum}")


if __name__ == "__main__":
    for prime in (23, 89):
        check(prime)
    check_three_anchors()
