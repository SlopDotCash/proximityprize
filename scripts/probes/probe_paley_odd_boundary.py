#!/usr/bin/env python3
"""Exact regression checks for the odd-boundary calculation."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial

from probe_paley_shift_multiplicities import require


def boundary(r, s):
    n = r+s
    v = Q(2, r) + Q(1, 6*r*s)
    u = (s*v-2)/(r-1)
    w = (r*v-2)/(s-1)
    require(s*v-(r-1)*u == r*v-(s-1)*w == 2, "degree")

    def coeff(i, j):
        return i+j-2 + comb(i, 2)*u + comb(j, 2)*w - i*j*v + Q(i*j % 2, 2)

    tests = 0
    for i, j in product(range(r+1), range(s+1)):
        if 2 <= i+j <= n-2:
            c = coeff(i, j)
            require(c == coeff(r-i, s-j), "partition")
            require(c >= Q(1, 6*n**2), "uniform coefficient")
            require(c >= Q(comb(i+j, 2), 3*n**3*(n-1)), "effective difference")
            if 3 <= i+j <= n-3:
                require(c >= Q(1, 12), "large cluster")
            tests += 1
    return tests


def check_supports(m, t):
    # Parity masks of all ordered tuples. Compare direct and recursive counts.
    def odd_support(labels):
        mask = 0
        for x in labels:
            mask ^= 1 << x
        return mask

    counts = Counter(odd_support(a) for a in product(range(m), repeat=2*t))
    distribution = Counter({0: 1})
    for _ in range(2*t):
        nxt = Counter()
        for mask, multiplicity in distribution.items():
            for x in range(m):
                nxt[mask ^ (1 << x)] += multiplicity
        distribution = nxt
    require(counts == distribution, "parities")
    for mask, count in counts.items():
        k = mask.bit_count()
        require(k % 2 == 0 and count <= factorial(2*t)*m**(t-k//2), "pairing")
    require(counts[0] >= m**t, "paired lower bound")
    return sum(counts.values())


def graph(m, t):
    # Model the separated rectangles by a binary matrix on all but four
    # coordinates of each side. A product is its outer product over F_2.
    def subsets(k):
        return [sum(1 << x for x in s) for s in combinations(range(m), k)]

    masks = {k: subsets(k) for k in range(2, 2*t+1, 2)}
    large = [x for k in range(6, min(4*t, m)+1, 2) for x in subsets(k)]
    require(all(x >> 4 for x in large), "large supports")
    tests = 0
    for k in masks:
        for d in masks:
            if k > d:
                continue
            for target in (None, (1, 1), (3, 3)):
                # None is the zero matrix. A nonzero binary outer product
                # determines each of its two factors.
                def edge(i, j):
                    a, b = i >> 4, j >> 4
                    return ((a, b) if a and b else None) == target

                nbr = {j: {i for i in masks[k] if edge(i, j)} for j in masks[d]}
                e = sum(map(len, nbr.values()))
                near = 1+d*(m-d)+comb(d, 2)*comb(m-d, 2)
                energy = 0
                for j, neighbors in nbr.items():
                    for z, other in nbr.items():
                        common = neighbors & other
                        if (j ^ z).bit_count() >= 6:
                            used = 0
                            for i in common:
                                used |= i
                            require(used.bit_count() <= 8 and len(common) <= 256, "far")
                        energy += len(common)
                        tests += 1
                require(e*e <= len(masks[k])*energy, "Cauchy")
                require(energy <= near*e+256*len(nbr)**2, "codegrees")
                require(-2*t+2+Q(k-d, 2) <= -t and -2*t+Q(d, 2) <= -t, "powers")
    return tests


def main():
    clusters = sum(boundary(r, s) for r in range(6, 41, 2) for s in range(r, 61, 2))
    tuples = sum(check_supports(m, t) for m, t in [(9, 2), (7, 3), (5, 4)])
    tests = graph(9, 3)
    for i, j in product(range(32), repeat=2):
        n = i+j
        require(2*int(n > 0) <= n+n % 2, "truncation")
    print(f"{clusters} clusters, {tuples} tuples, {tests} ordered graph tests, 1024 crossings")


if __name__ == "__main__":
    main()
