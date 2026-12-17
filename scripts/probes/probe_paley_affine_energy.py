#!/usr/bin/env python3
"""Check the weighted affine and cell identities on small prime fields."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from probe_paley_shift_multiplicities import require


def add(U, V, p):
    return {(u+v) % p for u, v in product(U, V)}


def trial(p, P, B):
    X = add(P, add(P, {-x for x in P}, p), p)
    group = list(product(range(1, p), range(p)))

    def overlaps(U, V):
        return {(c, t): sum((c*v+t) % p in U for v in V) for c, t in group}

    rx, rp, rb = [overlaps(U, U) for U in (X, P, B)]
    G = [(a, b) for a, b in group if rx[a, b] >= 2 and rb[a, b] >= 2]
    counts = Counter()
    images = []
    for a, b in G:
        inv = pow(a, -1, p)
        images.append({(a*x+b) % p for x in B})
        for c, d in G:
            counts[c*inv % p, (d-b)*inv % p] += 1
    mass = sum(w*rb[g] for g, w in counts.items())
    require(mass == sum(len(U & V) for U, V in product(images, repeat=2)), ("maps", p, B))
    require(len(B)*mass >= sum(rb[g] for g in G)**2, ("outputs", p, B))
    heavy = [g for g in counts if rb[g] >= 2]
    large = sum(counts[g]*rb[g] for g in heavy)
    require(large**3 <= len(G)**2*sum(w*w for w in counts.values()) *
            sum(rb[g]**3 for g in heavy), ("energy", p, B))

    cells = []
    left = set(B)
    while left:
        cell = max((left & add(P, {t}, p) for t in range(p)), key=len)
        cells.append(cell)
        left -= cell
    nu = Counter()
    for U in cells:
        for b, b1 in product(U, repeat=2):
            if b == b1:
                continue
            for x in P:
                nu[(x-b)*pow((b-b1) % p, -1, p) % p] += Fraction(1, len(U))
    rhs = expanded = cubic = Fraction(0)
    for U, V in product(cells, repeat=2):
        r = overlaps(U, V)
        w = Fraction(1, len(U)*len(V))
        for g, count in r.items():
            if count < 2:
                continue
            require(not rp[g] or rx[g] >= 2, ("second witness", p, g, U, V))
            pairs = w*count*(count-1)
            rhs += rp[g]*pairs
            if rx[g] >= 2:
                expanded += rx[g]*pairs
                cubic += w*w*count*(count-1)**2
    require(sum(v*v for v in nu.values()) == rhs, ("weighted ratios", p, B))

    def mixed(r, y):
        return sum(v*v*y[g] for g, v in r.items() if v >= 2)

    first = mixed(rx, rb)
    require(rhs <= expanded and expanded**2 <= first*cubic, ("cell Cauchy", p, B))
    XP, BP = add(X, P, p), add(B, P, p)
    cap = max(rb_count for (c, _), rb_count in overlaps(B, P).items() if c == 1)
    translated = mixed(overlaps(XP, XP), overlaps(BP, BP))
    require(first*len(P)**2 <= cap**2*translated, ("translations", p, B))
    return mass, rhs


def check_intervals():
    p, m, h = 1009, 24, 8
    B = {(10*m+h+1)*j+i for j in range(m//h) for i in range(h)}
    P = set(range(m))
    X = add(P, add(P, {-x for x in P}, p), p)
    D = range(1, m//2)
    lower = 0
    for t in range(-h//2, h//2+1):
        rx = len(X & add(X, {t}, p))
        rb = len(B & add(B, {t}, p))
        lower += len(D)*rx*rb*(rb-1)
    require(lower > m**4, ("slope one", lower))
    print(f"slope_one_lower={lower} m^4={m**4}")


if __name__ == "__main__":
    for prime in (5, 7, 11, 13):
        results = [trial(prime, {0, 1, 3}, set(B)) for B in combinations(range(prime), 4)]
        print(f"p={prime} partners={len(results)} mass={sum(x for x, _ in results)} "
              f"cell_energy={sum(y for _, y in results)}")
    check_intervals()
