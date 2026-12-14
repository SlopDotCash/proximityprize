#!/usr/bin/env python3
"""Check two pairwise independent selections on the same Paley comparisons."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import combinations, product
from math import isqrt

from probe_paley_shift_multiplicities import require


def check():
    p, c, d, t = 100003, 19, 35, 18
    require(all(p % q for q in range(2, isqrt(p)+1)), "prime")
    a, b, h = range(1, 5), range(5, 9), range(9, 13)

    def chi(x):
        z = pow(x % p, (p-1)//2, p)
        return -1 if z == p-1 else z

    def g(x):
        return (x-c)*pow(x-d, -1, p) % p

    def k(x, y, w):
        return chi((x-c-t*(x-d))*((w-c)*(x-y)-t*(x-d)*(w-y)))

    triples = list(product(a, b, h))
    roots = {(w-c)*(x-y)*pow((x-d)*(w-y), -1, p) % p for x, y, w in triples}
    chart = {g(x) for x in range(1, 13)}
    require(len(roots) == 64 and not roots & chart and t not in roots | chart, "roots")
    for x, y, w in triples:
        require(k(x, y, x) == chi(x-y), "diagonal")
        moved = t + (1-t*pow(g(w), -1, p))*g(y)
        row = (x-c-t*(x-d))*(x-d)
        col = (w-c)*(y-d)*pow(c-d, -1, p)
        require(k(x, y, w) == chi(row*col*(g(x)-moved)) != 0, "Paley entries")
    require(sum(k(*q) for q in triples) == 16, "independent mean")
    tables = [
        ((10, 12, 9, 11), (12, 10, 11, 9), (11, 9, 12, 10), (9, 11, 10, 12)),
        ((11, 12, 10, 9), (9, 11, 12, 10), (10, 9, 11, 12), (12, 10, 9, 11)),
    ]
    for j, table in enumerate(tables):
        chosen = [(x, y, table[x-1][y-5]) for x, y in product(a, b)]
        for i, l in combinations(range(3), 2):
            pairs = Counter((q[i], q[l]) for q in chosen)
            require(all(pairs[q[i], q[l]] == 1 for q in triples), "pair law")
        require(all(k(x, y, w) == (1 if j else chi(x-y)) for x, y, w in chosen), "target")
        require(sum(k(*q) for q in chosen) == (16 if j else 2), "coupled sum")
    print("64 distinct zeros, 2 exact targets, 6 uniform pair marginals")


if __name__ == "__main__":
    check()
