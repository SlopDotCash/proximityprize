#!/usr/bin/env python3
"""Count signed difference patterns with one forbidden root in a marked child.

No finite-field arithmetic and no external dependencies. Python 3.10+.
Pass --all-costs for the all-pattern upper bound.
"""
import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb

BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
CAPS = (2**128, 2**127, BLS // 2**128)


def check(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


@cache
def classes(depth, cost):
    """Unmarked pattern classes (multiplicity, representative)."""
    if depth == 0:
        return [(1, None)] if cost == 0 else []
    result = []
    # The two bottom leaves have identical occupancy.
    for diff in range(1 + (depth > 1) * min(2, cost)):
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


@cache
def poly(tree, height):
    """Weight by number of sites strictly below the node. No forbidden site here."""
    if height < 0:
        return {}
    if tree is None:
        return {0: 1} if height == 0 else {}
    d, u, v = tree
    result = defaultdict(int)
    for b in range(3 - d):
        a = b + d
        mult = comb(2, a) * comb(2, b)
        for i, x in poly(u, height - a).items():
            for j, y in poly(v, height - b).items():
                result[a + b + i + j] += x * y * mult
    return dict(result)


def top_score(tree, size, height, marked):
    """marked 0/1 forbids one site on that side, None at the root instead."""
    d, u, v = tree
    score = 0
    for c in range(2 if marked is None else 3):
        for b in range(3 - d):
            a = b + d
            mult = (comb(2 - (marked is None), c) * comb(2 - (marked == 0), a)
                    * comb(2 - (marked == 1), b))
            if not mult:
                continue
            left = poly(u, height - c - a)
            right = poly(v, height - c - b)
            score += mult * sum(x * right.get(size - c - a - b - i, 0)
                                for i, x in left.items())
    return score


def rows(depth, cost, size, height, root=False):
    """At the top restore left/right order, conserving the multiplicity."""
    for n, tree in classes(depth, cost):
        d, u, v = tree
        if root:
            yield top_score(tree, size, height, None), n
        elif d == 0 and u == v:
            yield top_score(tree, size, height, 0), n
        else:
            check(n % 2 == 0, n)
            for side in (0, 1):
                yield top_score(tree, size, height, side), n // 2


def control():
    """Independent enumeration at depth two, all 8192 allowed masks."""
    for root in (False, True):
        grouped = Counter()
        for bits in product((0, 1), repeat=13):
            bits = bits[:1] + (0,) + bits[1:] if root else bits[:3] + (0,) + bits[3:]
            c, a, b, i, j, k, l = [sum(bits[x:x + 2]) for x in range(0, 14, 2)]
            if a + i == a + j == b + k == b + l:
                grouped[sum(bits), c + a + i, a - b] += 1
        for size in range(14):
            for height in range(7):
                for d in range(3):
                    actual = sorted(grouped[size, height, diff] for diff in {d, -d})
                    expected = sorted(w for w, n in rows(2, d, size, height, root)
                                      for _ in range(n))
                    check(actual == expected, (root, size, height, d))


def best(scores, cap):
    target = 256 * (cap + 256)
    n = total = 0
    for weight, count in scores:
        if weight == 0:
            break
        used = min(count, (target - total + weight - 1) // weight)
        total += used * weight
        n += used
        if total >= target:
            check(total - weight < target, n)
            return n, total, 2**21 // n
    raise ArithmeticError("too few masks")


def most(scores, slots):
    total = 0
    for weight, count in scores:
        used = min(slots, count)
        total += used * weight
        slots -= used
        if slots == 0:
            return total, weight
    raise ArithmeticError("too few patterns")


@cache
def bound(d, h, c):
    """Coefficientwise upper envelope. Different summands may use different patterns."""
    if h < 0 or c < 0 or c > 2 * (2 ** max(0, d - 1) - 1):
        return {}
    if d == 0:
        return {0: 1} if h == 0 else {}
    best = defaultdict(int)
    for r in range(3):
        for u in range(c - r + 1):
            v = c - r - u
            if r == 0 and u > v:
                continue
            group = defaultdict(int)
            for b in range(3 - r):
                a = b + r
                m = comb(2, a) * comb(2, b)
                for i, x in bound(d - 1, h - a, u).items():
                    for j, y in bound(d - 1, h - b, v).items():
                        group[i + j + a + b] += x * y * m
            for k, x in group.items():
                best[k] = max(best[k], x)
    return dict(best)

def upper(c):
    """Top fork with the left child marked. Restore both signs of its difference."""
    best = 0
    for r in range(-2, 3):
        for u in range(c - abs(r) + 1):
            v = c - abs(r) - u
            score = 0
            for t in range(c % 2, 3, 2):
                for a in range(2):
                    b = a - r
                    if not 0 <= b <= 2:
                        continue
                    A = bound(5, 7 - t - a, u)
                    B = bound(5, 7 - t - b, v)
                    score += comb(2, t) * comb(2, b) * sum((x * B.get(130 - t - a - b - i, 0) for i, x in A.items()))
            best = max(best, score)
    return best


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--all-costs", action="store_true")
    args = parser.parse_args()
    control()
    for root in (True, False):
        scores = sorted((entry for cost in range(6)
                         for entry in rows(6, cost, 130, 7, root)), reverse=True)
        result = [best(scores, cap) for cap in CAPS]
        print("top" if root else "child", result)
        if root:
            check([n for n, _, _ in result] == [285334, 53327, 40507], result)
    check(result == [
        (264194, 87112434815454863876611534877170997379932, 7),
        (50419, 43556354438380575729474275752375748749180, 41),
        (39285, 39448756288237218612320098099094909885788, 53),
    ], result)
    check(2**30 - (132 * 2**22 - 1) == 520093697, "base")
    for cap, (n, total, gain) in zip(CAPS, result):
        check(2 * n * gain <= 2**22, n)
        print("cap", cap, "failure at", 520093697 - gain, "errors")
    mass, cutoff = most(scores, 2**18)
    check(mass < 256 * (CAPS[0] + 256), mass)
    print("top 262144 patterns:", mass, "masks, cutoff", cutoff)
    print("eight sites hold through field size", (mass // 256 - 255) * 2**128 - 1)
    if args.all_costs:
        for cost in (6, 7):
            maximum = max(w for w, _ in rows(6, cost, 130, 7))
            check(maximum <= cutoff, maximum)
            print("cost", cost, "maximum", maximum)
        maximum, at = max((upper(c), c) for c in range(8, 63))
        print("upper bound for all costs 8 to 62:", maximum, "at cost", at)
        check(maximum <= cutoff, maximum)


if __name__ == "__main__":
    main()
