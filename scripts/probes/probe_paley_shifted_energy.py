#!/usr/bin/env python3
"""Exact affine-copy, ratio-energy and Gram incidence tests for shifted rectangles."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import permutations, product

from probe_paley_paired_involutions import character
from probe_paley_shift_multiplicities import require


def ratio(p, x, y, z):
    return (x-y)*pow(x-z, -1, p) % p


def populations(p, A, t):
    return Counter(ratio(p, t, a, b) for a, b in product(A, repeat=2))


def affine(p, A, t, copies):
    require(t not in A and all(s % p for s, u in copies), "admissible inputs")
    Y = {(s*a+u) % p for a in A | {t} for s, u in copies}
    require(len({(s*t+u) % p for s, u in copies}) == len(copies), "distinct pins")
    triples = Counter(ratio(p, x, y, z) for x, y, z in permutations(Y, 3))
    r = populations(p, A, t)
    require(r.pop(1) == len(A), "diagonal")
    require(all(v*len(copies) <= triples[k] for k, v in r.items()), "amplification")
    lines = 0
    for s, u in product(range(1, p), range(p)):
        hits = sum((s*y+u) % p in Y for y in Y)
        lines += hits*(hits-1)*(hits-2)
    require(lines == sum(v*v for v in triples.values()), "triple energy")
    require(len(copies)**2*sum(v*v for v in r.values()) <= lines, "energy bound")


def grams(p, A, t, B, I, k):
    X = {b*pow(i, -1, p) % p for b, i in product(B, I)}
    reps = Counter(x*i % p for x, i in product(X, I) if x*i % p in B)
    require(reps == Counter({b: len(I) for b in B}), "flat product representations")
    lam = Counter()
    for x in X:
        Z = {(a-t)*pow(x, -1, p) % p for a in A}
        lam.update(product(Z, repeat=2))
    r = populations(p, A, t)
    count = sum(v*v for v in lam.values())
    slopes = populations(p, X, 0)
    require(count == sum(slopes[y]*v*v for y, v in r.items()), "second moment")
    require(count <= len(X)*sum(v*v for v in r.values()), "pinned energy")
    kernel = {(a, b): sum(character(p, (a-i)*(b-i)) for i in I)
              for a, b in product(range(p), repeat=2)}
    moment = sum(v**(4*k) for v in kernel.values())
    mixed = sum(v*kernel[key]**(2*k) for key, v in lam.items())
    require(mixed**2 <= count*moment, "Gram comparison")
    direct = 0
    for seq in product(I, repeat=4*k):
        total = 0
        for a in range(p):
            term = 1
            for i in seq:
                term *= character(p, a-i)
            total += term
        direct += total**2
    require(moment == direct, "complete character moment")
    print(f"p={p} center={t} size={len(A)}x{len(B)} labels={len(X)} overlap={count}")


if __name__ == "__main__":
    for prime in (7, 11, 13, 17, 29, 41):
        for center in (0, 1, 2):
            rows = {pow(2, i, prime) for i in range(7)}-{center}
            cols = {pow(3, i, prime) for i in range(5)}
            affine(prime, rows, center, {(1, j) for j in range(4)})
            if center:
                affine(prime, rows, center, {(j, 0) for j in rows})
            grams(prime, rows, center, cols, {1, 2}, 2)
    H = {pow(i, 4, 17) for i in range(1, 17)}
    require(sum(v*v for v in populations(17, H, 0).values()) == len(H)**3,
            "unshifted subgroup has maximal energy")
