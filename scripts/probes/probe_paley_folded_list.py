#!/usr/bin/env python3
"""Enumerate k+1 agreement supports, construct their scalar messages and count lists."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations
from math import isqrt

from probe_paley_shift_multiplicities import require


def evaluate(f, z, p):
    total = 0
    for coefficient in reversed(f):
        total = (total*z+coefficient) % p
    return total


def locator(T, p):
    f = [1]
    for z in T:
        f = [(a-z*b) % p for a, b in zip([0]+f, f+[0])]
    return f


def check(p, u):
    require(p > (13*u+12)*u and all(p % j for j in range(2, isqrt(p)+1)), p)
    k, c = 4*u, 12*u
    square = {j*j % p for j in range(1, p)}
    roots = set(range(1, 2*u+1)) & square
    roots.update(range(2*u+1, 2*u+1+k-len(roots)))
    require(len(roots) == k and max(roots) <= 6*u, roots)
    positions = range(1, u+1)
    supports = rows = listed = 0
    for n in range(1, u+1):
        for W in combinations(positions, n):
            grid = sorted(roots | {0} | {c+y for y in W})
            answers = {x: set() for x in positions}
            for T in combinations(grid, k+1):
                supports += 1
                x = (sum(roots)+c-sum(T)) % p
                if x not in answers:
                    continue
                received = [0]*k+[(x-c-sum(roots)) % p, 1]
                f = [(a-b) % p for a, b in zip(received, locator(T, p))]
                require(f[k:] == [0, 0], ("degree", p, W, T, x))
                hits = tuple(z for z in grid if evaluate(f, z, p) == evaluate(received, z, p))
                require(hits == T, ("agreements", p, W, x, T))
                answers[x].add(hits)
                listed += 1
            for x, actual in answers.items():
                expected = {tuple(sorted((roots-{x+y}) | {0, c+y}))
                            for y in W if x+y in square}
                require(actual == expected, ("list", p, W, x, actual, expected))
                charsum = sum(1 if x+y in square else -1 for y in W)
                require(2*len(actual)-n == charsum, ("row", p, W, x))
                for T, V in combinations(actual, 2):
                    require(len(set(T) & set(V)) == k-1, ("intersection", p, W, x))
                rows += 1
    print(f"p={p} u={u} supports={supports} rows={rows} listed={listed}")


if __name__ == "__main__":
    for prime, size in ((79, 2), (157, 3), (257, 4), (389, 5)):
        check(prime, size)
