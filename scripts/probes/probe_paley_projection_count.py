#!/usr/bin/env python3
"""Check the projection count and sharpness examples over small prime fields."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import combinations, product
from math import perm, prod

from probe_paley_shift_multiplicities import require


def pole_check():
    p = 17
    labels = (0, 1, 2, 3)
    roots = (4, 5, 6, 8)
    coeff = [
        prod(x-y for y in roots) * pow(prod(x-y for y in labels if y != x), -1, p) % p
        for x in labels
    ]
    require(sum(coeff) % p == 0 and all(coeff), "affine relation")
    histogram = Counter(
        sum(c * pow(t-x, -1, p) for c, x in zip(coeff, labels)) % p
        for t in range(p) if t not in labels
    )
    require(histogram[p-1] == max(histogram.values()) == len(labels), "sharp pole count")
    print("p=17, four roots at nonzero level, residues", coeff)


def charts(labels, p):
    yield labels
    for t in range(p):
        yield [pow(t-u, -1, p) for u in labels if t != u]


def images(labels, p):
    return {
        frozenset((c*u+b) % p for u in chart)
        for chart in charts(labels, p) for c in range(1, p) for b in range(p)
    }


def example(p, labels):
    m = len(labels)
    poles = [c for c in range(p) if c not in labels]
    rows = [(u, pow(u-poles[0], -1, p)) for u in labels]
    for (x, a), (y, b), (z, c) in combinations(rows, 3):
        require(((y-x)*(c-a)-(z-x)*(b-a)) % p != 0, "collinear")
    orbit = images(labels, p)
    for power in (0, 2, 3):
        first = second = full = 0
        for a, b in product(range(p), repeat=2):
            counts = Counter((x**power+a*x+b*y) % p for x, y in rows)
            largest = max(counts.values())
            matched = max(sum(counts.get(u, 0) for u in image) for image in orbit)
            first += max(0, largest-2)**3
            second += max(0, matched-3*largest-2)**4
            full += (matched == m)
        require(first <= m**3, "fiber moment")
        require(0 < second <= m**4*5*(p-1)*perm(m, 4), "image moment")
        if power == 0:
            require(full >= 2*(p-1)+1, "full projective copies")
        print(f"p={p}, m={m}, offset u^{power}, numerators {first}, {second}, full {full}")


if __name__ == "__main__":
    pole_check()
    example(13, (0, 1, 2, 4, 5, 7, 9, 10))
    example(17, (0, 1, 2, 3, 5, 6, 9, 12, 13))
