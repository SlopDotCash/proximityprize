#!/usr/bin/env python3
"""Signed evaluation span tests over prime fields, with exact modular elimination."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import combinations, product

from probe_paley_shift_multiplicities import require


def rank(p, rows):
    pivots = {}
    for y in rows:
        for i in range(len(y)):
            a = y[i]
            if a % p == 0:
                continue
            if i not in pivots:
                inv = pow(a, -1, p)
                pivots[i] = [inv*b % p for b in y]
                break
            y = [(u-a*v) % p for u, v in zip(y, pivots[i])]
    return len(pivots)


def check(p, A, columns):
    m, h = len(A), len(A)//2
    patterns = Counter(tuple(t*row[0] for t in row) for row in zip(*columns))
    g = max(patterns.values())
    # All columns use the same invertible barycentric diagonal.
    matrix = [[w*pow(u, k, p) % p for u, w in zip(A, col)]
              for col in columns for k in range(h)]
    codim = m-rank(p, matrix)
    require(codim == max(g-h, 0), ("span", p, m, g, codim))
    if len(columns) == 2:
        gram = sum(u*v for u, v in zip(*columns))
        require(abs(gram) == 2*codim-m % 2, ("gram", p, m, gram))
    return codim


def paley(p, m):
    A = range(m)
    sq = {i*i % p for i in range(1, p)}
    cols = [[1 if (b-x) % p in sq else -1 for x in A] for b in range(m, p)]
    count = 0
    for k in range(1, min(len(cols), 4)+1):
        for block in combinations(cols, k):
            check(p, A, block)
            count += 1
    return count


def binary(r, biased):
    words = range(2**r)
    cols = []
    for j in range(1, 2**r, 2):
        def sign(x, y):
            a, b = (j & x).bit_count() % 2, (j & y).bit_count() % 2
            bit = a*b if biased else a
            return 1-2*bit

        cols.append([sign(x, y) for x, y in product(words, repeat=2)])
    return cols


def obstruction():
    p, m = 131, 64
    for biased in (False, True):
        cols = binary(3, biased)
        for u, v in combinations(cols, 2):
            require(check(p, range(m), [u, v]) == (8 if biased else 0), "pair")
        for k in (3, 4):
            for block in combinations(cols, k):
                require(check(p, range(m), block) == 0, "shared")
        trace = sum(sum(a*b for a, b in zip(u, v))**2 for u, v in product(cols, repeat=2))
        require(trace == m*m*len(cols)+(3072 if biased else 0), "trace")
        print(f"biased={biased} m={m} n={len(cols)} trace={trace}")


if __name__ == "__main__":
    for prime in (5, 7, 11, 13, 17):
        total = sum(paley(prime, m) for m in range(2, (prime+1)//2+1))
        print(f"p={prime} restrictions={total}")
    obstruction()
