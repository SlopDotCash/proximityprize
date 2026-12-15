#!/usr/bin/env python3
"""Reconstruct cross-ratio charts and check exact marked-point averages."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import combinations, permutations
from math import comb, isqrt
from random import Random


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def chi(x, p):
    return 1 if pow(x, (p-1)//2, p) == 1 else -1


def normalize(points, anchors, p):
    a, b, c = anchors
    return frozenset((z-b)*(c-a)*pow((z-a)*(c-b), -1, p) % p
                     for z in points if z not in anchors)


def support(points, p):
    charts = [normalize(points, anchors, p) for anchors in permutations(points, 3)]
    counts = Counter(x for c in charts for x in c)
    require(len(counts) == 6*comb(len(points), 4), "four-site orbit collision")
    require(set(counts.values()) == {4}, "wrong multiplicity")
    return set(counts), set(charts)


def recover(h, r, p):
    """Use only support membership, the pole-free ratio test, and the requested size."""
    require(not h.intersection({0, 1}), "domain")
    inv = {x: pow(x, -1, p) for x in h}
    require(set(inv.values()) == h and {(1-x) % p for x in h} == h, "symmetry")
    nbr = {x: {y for y in h if x != y and y*inv[x] % p in h} for x in h}
    charts = set()
    for x, neighbors in nbr.items():
        require(len(neighbors) == 4*(r-1), "degree")
        require({(1-y) % p for y in neighbors} == nbr[(1-x) % p], "reflection")
        remaining = neighbors.copy()
        for _ in range(4):
            y = min(remaining)
            part = {y} | (nbr[y] & neighbors)
            require(len(part) == r-1 and part <= remaining, "component size")
            require(all(nbr[z] & neighbors == part-{z} for z in part), "local clique")
            remaining -= part
            charts.add(frozenset(part | {x}))
        require(not remaining, "other component")
    multiplicities = Counter(x for c in charts for x in c)
    require(set(multiplicities) == h and set(multiplicities.values()) == {4}, "flag count")
    scores = Counter(1+sum(chi(x, p) for x in c) for c in charts)
    for t in range(1, r+2):
        require((r+1-t)*scores[t] == (r+1+t)*scores[-t], "absolute-score balance")
    for c in charts:
        require(frozenset((1-x) % p for x in c) in charts, "flipped chart")
        require(frozenset(inv[x] for x in c) in charts, "inverted chart")
        for x in c:
            new = frozenset(y*inv[x] % p for y in (c | {1}) - {x})
            require(new in charts and inv[x] in new, "marked swap")
            back = frozenset(y*x % p for y in (new | {1}) - {inv[x]})
            require(back == c, "swap involution")
    return charts


def rank_count(points, p):
    # Actual determinant expansion in the 3-element field.
    count = 0
    for sites in combinations(points, 4):
        m = [[chi(x-y, p) if x != y else 0 for y in sites] for x in sites]
        det = 0
        for order in permutations(range(4)):
            term = (-1)**sum(order[i] > order[j] for i, j in combinations(range(4), 2))
            for i, j in enumerate(order):
                term *= m[i][j]
            det += term
        count += det % 3 == 0
    return count


def fixture(points, p):
    h, charts = support(points, p)
    rebuilt = recover(h, len(points)-3, p)
    require(charts == rebuilt, "wrong reconstructed charts")
    bias = sum(chi(x, p) for x in h)
    count = rank_count(points, p)
    require(bias == 2*chi(-1, p)*(4*count-comb(len(points), 4)), "rank identity")
    degree = 4*(len(points)-4)
    require(sum(sum(chi(x, p) for x in c)**2 - len(c) for c in charts)
            == degree*bias, "degree-weighted character identity")
    print(f"p={p}, sites={len(points)}, ratios={len(h)}, charts={len(charts)}, "
          f"signed sum={bias}, singular minors={count}")


def monochromatic(rng, p, length):
    sites = []
    while len(sites) < length:
        x = rng.randrange(p)
        if x not in sites and all(chi(x-z, p) == 1 for z in sites):
            sites.append(x)
    return sites


if __name__ == "__main__":
    rng = Random(32768)
    for prime in (998244353, 2147483647):
        require(all(prime % d for d in range(2, isqrt(prime)+1)), "prime")
        for size in (6, 7, 8):
            fixture(rng.sample(range(prime), size), prime)
        fixture(monochromatic(rng, prime, 7), prime)
    # Fourteen disjoint six-site spectra match the 10-site count.
    p = 998244353
    union, charts = set(), set()
    for _ in range(comb(10, 4)//comb(6, 4)):
        values, blocks = support(monochromatic(rng, p, 6), p)
        require(union.isdisjoint(values), "mixture collision")
        union.update(values)
        charts.update(blocks)
    require(len(union) == 6*comb(10, 4) and all(chi(x, p) == 1 for x in union), "mixture")
    require(recover(union, 3, p) == charts, "mixture partition")
    print(f"Fully biased union: {len(union)} ratios, {len(charts)} charts of size 3.")
