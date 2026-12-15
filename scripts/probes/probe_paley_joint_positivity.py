#!/usr/bin/env python3
"""An exact mixed Gram certificate on four selected sites of F_31."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, lcm

from probe_paley_shift_multiplicities import require


def certify_positive(M):
    """Integer lower bounds on successive Schur complements, lower triangle only."""
    n = len(M)
    scale = 1 << 48
    A = [[v*scale for v in row[:i+1]] for i, row in enumerate(M)]
    for k in reversed(range(n)):
        last = A[k]
        pivot = last[k]
        require(pivot > 0, ("nonpositive pivot", k, pivot))
        for i in range(k):
            row = A[i]
            x = last[i]
            for j in range(i+1):
                # Floor the exact Schur complement, even for negative numerators.
                row[j] += (-x*last[j])//pivot
            # The discarded symmetric error has entries in [0,1).
            # Adding k to its diagonal makes it positive semidefinite.
            row[i] -= k


def verify():
    p, m, w = 31, 4, Fraction(5, 2)
    K, pair = (p-1)//2, (p-3)//4
    full = range(p)
    squares = {a*a % p for a in range(1, p)}
    c = [[0 if x == y else 1 if (x-y) % p in squares else -1 for x in full]
         for y in full]
    positive = [{x for x in full if row[x] == 1} for row in c]
    require(all(len(U) == K for U in positive), "column size")
    require(all(len(U & V) == pair for U, V in combinations(positive, 2)), "intersection")
    # Translations and square dilations act transitively on unordered pairs.
    require({frozenset((a, (a+b) % p)) for a in full for b in squares} ==
            {frozenset(T) for T in combinations(full, 2)}, "pair symmetry")
    half = w*w*Fraction(p-1, 2*p)
    coefficients = ((1-w+half)/comb(p, m), (w-2*half)/(p*comb(K, m)),
                    half/(comb(p, 2)*comb(pair, m)))
    denom = lcm(*(a.denominator for a in coefficients))
    a, b, e = (int(z*denom) for z in coefficients)
    # The basis X_x, X_x Y_y contains all feasible monomials of bidegree (1,1)
    # after replacing 1 and each Y_y by their exact cardinality contractions.
    indices = [(x, None) for x in full]+[(x, y) for y in full for x in positive[y]]
    index = {key: i for i, key in enumerate(indices)}
    gram = [[0]*len(index) for _ in index]
    histogram = Counter()
    masses = Counter()
    for A in combinations(full, m):
        Y = [y for y in full if positive[y].issuperset(A)]
        t = len(Y)
        weight = a+b*t+e*comb(t, 2)
        masses[t] += weight
        histogram[tuple(sorted((c[0][x], c[1][x]) for x in A))] += weight
        active = [index[x, y] for x in A for y in [None]+Y]
        for i in active:
            row = gram[i]
            for j in active:
                row[j] += weight
    require(sum(masses.values()) == denom, ("normalization", masses))
    require(len(histogram) == 85 and min(histogram.values()) > 0, "histogram")
    require(min(masses.values()) < 0, "signed law")

    def moment(k):
        return Fraction(sum(n**k*v for n, v in masses.items()), denom)

    variance = moment(4)-moment(2)**2
    require(-300 < 1000*variance < -299, ("variance", variance))
    require(len(index) == 496, len(index))
    certify_positive(gram)
    print(f"p={p} m={m} weight={w} subsets={comb(p, m)} histograms={len(histogram)}")
    print(f"positive pivots={len(index)} variance of N^2={variance}")


if __name__ == "__main__":
    verify()

