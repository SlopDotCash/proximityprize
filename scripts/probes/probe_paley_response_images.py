#!/usr/bin/env python3
"""Check finite identities behind the Paley response and direction arguments."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod


def check(condition, *message):
    if not condition:
        raise AssertionError(message)


def affine_words(p):
    """Compare conditional translations for every unequal equal-product pair."""
    by_slope = defaultdict(list)
    for a in product(range(1, p), repeat=3):
        by_slope[prod(a) % p].append(a)
    checked = 0
    for center in (0, 1):
        alphabet = [u for u in range(p) if (1 - center*u) % p]
        for words in by_slope.values():
            for a, c in combinations(words, 2):
                pivot = max(i for i in range(3)
                            if (prod(a[:i+1]) - prod(c[:i+1])) % p)
                collisions = set()
                for b in product(alphabet, repeat=3):
                    def translation(word):
                        t = 0
                        for z, u in reversed(list(zip(word, b))):
                            t = z*((1 - center*u)*t + u) % p
                        return t

                    gap = (translation(a) - translation(c)) % p
                    formula = sum(
                        (prod(a[:i+1]) - prod(c[:i+1])) *
                        prod(1 - center*u for u in b[:i]) * b[i]
                        for i in range(3))
                    check(gap == formula % p, "prefix shift", p, a, c, b)
                    if not gap:
                        other = b[:pivot] + b[pivot+1:]
                        check(other not in collisions, "nonunique letter", p, a, c, b)
                        collisions.add(other)
                    checked += 1
    return checked


def directions(p):
    """Enumerate every matrix line through the identity in small prime fields."""
    def normalized(t):
        k = pow(next(x for x in t if x % p), -1, p)
        return tuple(k*x % p for x in t)

    def perm(matrix):
        a, b, c, d = matrix
        image = []
        for x in range(p+1):
            u, v = (a, c) if x == p else (a*x+b, c*x+d)
            image.append(p if v % p == 0 else u*pow(v, -1, p) % p)
        return tuple(image)

    identity = tuple(range(p+1))
    lines = defaultdict(lambda: {identity})
    for a, b, c, d in product(range(p), repeat=4):
        if (a*d - b*c) % p and (b or c or a != d):
            lines[normalized((a-d, b, c))].add(perm((a, b, c, d)))
    check(len(lines) == p*p+p+1, "number of directions", p)
    total = 0
    for left, right in combinations(lines.values(), 2):
        quotients = set()
        for g in left:
            inv = tuple(g.index(x) for x in identity)
            for h in right:
                quotients.add(tuple(h[y] for y in inv))
        check(len(quotients) == len(left)*len(right), "quotient injection", p)
        for x in identity:
            if all(g[x] == x for g in left | right):
                continue
            counts = Counter(q[x] for q in quotients)
            check(max(counts.values()) <= max(len(left), len(right)),
                  "point stabilizer", p, x)
        total += 1
    return total


def degree_bound():
    """Use fractional weights, zeros, diagonals and repeated copies."""
    rows = range(4)
    test = [[(x*y+x+y) % 5 for y in rows] for x in rows]
    norm = sum(v*v for row in test for v in row)
    examples = list(product(range(3), repeat=4))
    for u, v in product(examples, repeat=2):
        copies = [u, u, v]
        degree = max(sum(w[x] for w in copies) for x in rows)
        count = [[sum(w[x]*w[y] for w in copies) for y in rows] for x in rows]
        total = sum(sum(w)**2 for w in copies)
        check(total == sum(map(sum, count)), "pair mass")
        # Use integer numerators for weights w/2. Then lambda <= 2*degree.
        paired = sum(test[x][y]*count[x][y] for x in rows for y in rows)
        check(paired*paired <= norm*2*degree*total, "low degree")
    return len(examples)**2


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    print(degree_bound(), "fractional incidence examples")
    print(sum(directions(p) for p in (3, 5, 7)), "pairs of projective directions")
    print(sum(affine_words(p) for p in (3, 5, 7)), "conditional affine products")
