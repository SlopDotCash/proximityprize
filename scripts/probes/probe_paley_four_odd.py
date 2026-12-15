#!/usr/bin/env python3
"""Exhaust the 22-label boundary and verify the sparse four-site identity."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

from probe_paley_shift_multiplicities import require


ROW_PAIRS = tuple((2*i, 2*i+1) for i in range(4))
AUX = tuple(combinations(range(4), 2))


def geometry():
    # All weights multiplied by 84.
    w = [[0]*22 for _ in range(22)]
    adj = [0]*22

    def add(i, j, weight, edge=False):
        w[i][j] += weight
        w[j][i] += weight
        if edge:
            adj[i] |= 1 << j
            adj[j] |= 1 << i

    for i, j in combinations(range(10), 2):
        if j < 8:
            add(i, j, 16)
        elif i < 8:
            add(i, j, 28, True)
        else:
            add(i, j, -56)
    for h, (i, j) in enumerate(AUX):
        for z in (10+2*h, 11+2*h):
            rows = ROW_PAIRS[i]+ROW_PAIRS[j]
            for x in rows:
                add(x, z, 42, True)
            for x, y in combinations(rows, 2):
                add(x, y, -14)
    require(all(sum(weights) == 168 for weights in w), "weighted degrees")
    require([bits.bit_count() for bits in adj] == [8]*10+[4]*12, "graph degrees")
    return w, adj


def clusters(w, adj):
    tested = 0
    # Build each cluster by adding auxiliary labels to a core mask.
    for mask in range(1 << 10):
        core = [i for i in range(10) if mask & (1 << i)]
        h = len(core)
        weights = [sum(w[i][j] for i, j in combinations(core, 2))]
        edges = [sum(bool(adj[i] & (1 << j)) for i, j in combinations(core, 2))]
        for z in range(10, 22):
            delta = sum(w[z][i] for i in core)
            count = (adj[z] & mask).bit_count()
            weights += [x+delta for x in weights]
            edges += [x+count for x in edges]
        for extra, (weight, count) in enumerate(zip(weights, edges, strict=True)):
            k = h+extra.bit_count()
            if not 2 <= k <= 20:
                continue
            coeff = 84*(k-2)-weight+42*(count % 2)
            require(coeff >= 0, "negative cluster")
            if 2 <= h <= 8:
                require(coeff >= 12, "core margin")
            if h <= 8:
                require(3*coeff >= comb(h, 2), "effective divisor")
            tested += 1
    require(tested == 2**22-46, "all clusters")
    return tested


def combinations_of_pairs(adj):
    target = {(i, j) for i in range(8) for j in range(8, 22) if adj[i] & (1 << j)}
    require(len(target) == 64, "edge count")
    for mask in range(64):
        rectangles = [(pair, (8, 9)) for pair in ROW_PAIRS]
        for h, (i, j) in enumerate(AUX):
            u, v = 10+2*h, 11+2*h
            pairs = [(8, u), (8, v)] if mask & (1 << h) else [(u, v)]
            for r in (i, j):
                rectangles.extend((ROW_PAIRS[r], pair) for pair in pairs)
        edges = set()
        for rows, columns in rectangles:
            edges.symmetric_difference_update(product(rows, columns))
        require(edges == target and len(rectangles) == 16+2*mask.bit_count(), "binary sum")
    return 64


def check_cross_ratios():
    tested = 0
    for t, y, r in product(map(Q, range(-8, 10)), repeat=3):
        if len({0, 1, t, y, r}) != 5:
            continue
        a = y/t
        g = (y-1)*(t-r)/((y-r)*(t-1))
        b = -a*r-1+g*(a+r)
        require(a*(1-g) and a*(1-g)*t*t+b*t+r*(1-g) == 0, "quadratic")
        tested += 1
    return tested


def main():
    w, adj = geometry()
    print(f"{clusters(w, adj)} clusters, {combinations_of_pairs(adj)} decompositions, "
          f"{check_cross_ratios()} cross-ratio tests")


if __name__ == "__main__":
    main()
