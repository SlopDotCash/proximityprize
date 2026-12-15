#!/usr/bin/env python3
"""Exact finite checks for the 24-label graph and the four-row exception."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

from probe_paley_shift_multiplicities import require


# Labels are in consecutive pairs R1,R2,R3,T1,T2,J,Y11,...,Y32.
LINKS = tuple(product(range(3), range(3, 5)))


def configuration():
    # Core weights have denominator 100.
    w = [[0] * 24 for _ in range(24)]
    adj = [set() for _ in range(24)]

    def add(i, j, weight, edge=False):
        w[i][j] += weight
        w[j][i] += weight
        if edge:
            adj[i].add(j)
            adj[j].add(i)

    for i, j in combinations(range(12), 2):
        add(i, j, 35 if i < 6 <= j else -2, i < 6 and j >= 10)
    for k, (r, t) in enumerate(LINKS):
        for z in (12 + 2*k, 13 + 2*k):
            for i in (2*r, 2*r+1):
                add(i, z, 50, True)
                for j in (2*t, 2*t+1):
                    add(i, j, -25)
            for j in (2*t, 2*t+1):
                add(j, z, 50, True)
    require(all(sum(row) == 200 for row in w), "weighted degrees")
    require([len(s) for s in adj] == [6]*12 + [4]*12, "determinant degrees")
    # Swapping any pair must preserve both the graph and the weights.
    for i in range(0, 24, 2):
        for j in range(24):
            if j not in (i, i+1):
                require(w[i][j] == w[i+1][j], "pair weight")
                require((j in adj[i]) == (j in adj[i+1]), "pair edge")
    return w, adj


def clusters(w, adj):
    tested = represented = 0
    minima = [10000]*13
    for core_count in product(range(3), repeat=6):
        core = [2*i + j for i, c in enumerate(core_count) for j in range(c)]
        h = len(core)
        base = 100*(h - 2) - sum(w[i][j] for i, j in combinations(core, 2))
        edges = sum(j in adj[i] for i, j in combinations(core, 2))
        # No auxiliary-auxiliary edges or weights.
        step = [(100 - sum(w[i][z] for i in core), len(adj[z].intersection(core)))
                for z in range(12, 24, 2)]
        data = [(base, edges, h, 2**core_count.count(1))]
        for delta, inc in step:
            data = [(v + c*delta, e + c*inc, n + c, mult*(2 if c == 1 else 1))
                    for v, e, n, mult in data for c in range(3)]
        for value, count, size, mult in data:
            if not 2 <= size <= 22:
                continue
            coeff = value + 50*(count % 2)
            require(coeff >= 0, "negative boundary")
            if h <= 10:
                require(11*256*coeff >= 100*comb(h, 2), "core height payment")
            minima[h] = min(minima[h], coeff)
            tested += 1
            represented += mult
    require(represented == 2**24 - 50, "cluster coverage")
    require(minima == [0, 0, 2, 32, 64, 98, 134, 98, 64, 32, 2, 0, 0], "minima")
    print(f"{tested} orbit representatives, {represented} labeled clusters, minima x100 {minima}")


def four_rows():
    # Rational checks on the duplication identity. The proof is polynomial.
    checked = 0
    for t, x in product(map(Q, (-6, -3, -1, 2, 3, 8)), map(Q, range(-19, 20))):
        def f(z):
            return z*(z-1)*(z-t)
        if not f(x):
            continue
        r = (x*x - t)**2 / (4*f(x))
        factor = (x*x - t)*(x*x - 2*x + t)*(x*x - 2*t*x + t) / (8*f(x)**2)
        require(f(r) == f(x)*factor**2, "duplication identity")
        checked += 1
    print(f"{checked} rational checks on the four-row exception")


if __name__ == "__main__":
    clusters(*configuration())
    four_rows()
