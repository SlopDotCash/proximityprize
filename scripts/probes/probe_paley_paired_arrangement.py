#!/usr/bin/env python3
"""Finite checks for mixed coefficients and projected Paley character sums.

Run python3 scripts/probes/probe_paley_paired_arrangement.py.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations, product
from math import comb, prod

from probe_paley_shift_multiplicities import require


def words(n, t, j):
    for indices in combinations(range(n), j):
        for colors in product(range(t), repeat=j):
            yield tuple(zip(indices, colors))


def rank(n, t, j, mixed=False):
    # Row vectors are packed into integers with one bit per degree j-1 word.
    columns = {key: k for k, key in enumerate(words(n, t, j-1))}
    pivots = {}
    for a in words(n, t, j):
        if mixed and len({c for _, c in a}) < 2:
            continue
        row = sum(1 << columns[a[:i]+a[i+1:]] for i in range(j))
        while row:
            bit = row.bit_length()-1
            if bit not in pivots:
                pivots[bit] = row
                break
            row ^= pivots[bit]
    return len(pivots)


def ranks():
    for D, n, t in [(3, 4, 2), (4, 6, 2), (4, 6, 3), (5, 6, 2), (6, 7, 2)]:
        before = rank(n, t, D-1)
        after = rank(n, t, D, mixed=True)
        size = comb(n, D-1)*t**(D-1)
        require(before+after == size, ("mixed exactness", D, n, t))
        print(f"D={D}  N={n}  colors={t}  ranks {before}+{after}={size}")
    # At N=D the unused-index argument is unavailable.
    require(rank(4, 2, 3)+rank(4, 2, 4, mixed=True) < 4*2**3, "boundary check")


def good(sites, p):
    # The unique affine dependence on five points of the cubic curve has
    # the Lagrange weights as its coefficients. Check all proper subsums.
    for group in combinations(sites, 5):
        weights = [pow(prod(x-y for y in group if x != y), -1, p) for x in group]
        require(sum(weights) % p == 0, "dependence")
        if any(sum(sub) % p == 0 for k in (1, 2) for sub in combinations(weights, k)):
            return False
    return True


def example(p):
    sites = next(c for c in combinations(range(p), 6) if good(c, p))
    char = [0]+[1 if pow(i, (p-1)//2, p) == 1 else -1 for i in range(1, p)]
    paired = [char[x]*char[x-1] for x in range(p)]
    total = direct = 0
    for a, b, c in product(range(p), repeat=3):
        row = [((a*x+b)*x+c)*x % p for x in sites]
        total += sum(prod(paired[(x-y) % p] for x in row) for y in range(p))
        cols = [prod(char[x-y] for x in row) for y in range(p)]
        direct += sum(cols)**2-sum(v*v for v in cols)
    require(direct == (p-1)*total, ("normalization", p))
    print(f"p={p}  sites={sites}  paired sum={total}  ordered sum={direct}")


def identity_obstruction(p):
    def chi(x):
        return pow(x, (p-1)//2, p)

    a = [x for x in range(p) if chi(x*(x-1)) == 1]
    require(len(a) == (p-3)//2, "size of agreement set")
    require(all(chi(x) == chi(x-1) != 0 for x in a), "identical columns")
    print(f"p={p}  identical columns on {len(a)} sites of the identity projection")


if __name__ == "__main__":
    ranks()
    example(17)
    example(23)
    identity_obstruction(1009)
