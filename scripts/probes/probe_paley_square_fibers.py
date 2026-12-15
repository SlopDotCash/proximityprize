#!/usr/bin/env python3
"""Small exact checks for the square-product transfer and its limitations."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, isqrt, prod

from probe_paley_shift_multiplicities import require


def legendre(x, p):
    v = pow(x, (p-1)//2, p)
    return -1 if v == p-1 else v


def det(u, v):
    return u[0]*v[1] - u[1]*v[0]


def square_class(x):
    # Every determinant has modulus at most 32 for this input grid.
    code = int(x < 0)
    x = abs(x)
    for bit, d in enumerate((2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31), 1):
        while x % d == 0:
            x //= d
            code ^= 1 << bit
    require(x == 1, "factor base")
    return code


def configurations():
    pts = [(a, b) for b in range(1, 5) for a in range(-4, 5)
           if gcd(a, b) == 1] + [(1, 0)]
    primes = (7, 11, 13, 17, 19, 23, 29, 31)
    stats = Counter()
    for s in (2, 3, 4, 5, 6):
        h = 2*s+4
        for offset in range(3):
            ordered = pts[offset:] + pts[:offset]
            anchors = ordered[:h]
            columns = ordered[h:h+5]
            values = [prod(det(a, t) for a in anchors) for t in columns]
            require(all(values) and len(values) == 5, "nonvanishing")
            classes = list(map(square_class, values))
            distribution = Counter({0: 1})
            for _ in range(s):
                new = Counter()
                for q, n in distribution.items():
                    for a in classes:
                        new[a ^ q] += n
                distribution = new
            brute = Counter()
            sums = {p: 0 for p in primes}
            for t in product(range(len(columns)), repeat=s):
                x = prod(values[i] for i in t)
                u = square_class(x)
                brute[u] += 1
                require((x >= 0 and isqrt(x)**2 == x) == (u == 0), "class")
                for p in primes:
                    sums[p] += legendre(x, p)
                stats["tuples"] += 1
            require(distribution == brute, "square-class convolution")
            for p in primes:
                require(sums[p] == sum(legendre(x, p) for x in values)**s, "moment")
                stats["moments"] += 1
            if s % 2 == 0:
                require(brute[0] >= len(columns)**(s//2), "paired diagonal")
    return stats


def binary_rank(columns):
    basis = {}
    for c in columns:
        while c:
            bit = c.bit_length()
            if bit not in basis:
                basis[bit] = c
                break
            c ^= basis[bit]
    return len(basis)


def ranks():
    counts = Counter()
    for n in range(1, 7):
        for cols in combinations(range(1, 8), n):
            bad = next((u for k in range(1, n+1) for u in combinations(cols, k)
                        if 2*binary_rank(u) <= k), None)
            if bad is not None:
                require(2*binary_rank(bad) + n-len(bad) <= n, "projection budget")
                counts["small projections"] += 1
                continue
            for ordered in permutations(cols):
                for length in range(1, n+1):
                    r = binary_rank(ordered[:length])
                    require(2*n*r >= (n+1)*length, "prefix inequality")
                    h = 2*n+4
                    require(2*(h-2)*r > h*length, "positive divisor")
                counts["orders tested"] += 1
    return counts


def private_primes():
    # Give one edge a private divisor and avoid it on all other edges.
    checks = 0
    for p in (7, 11, 13, 17):
        n = min(9, p)
        edges = list(combinations(range(n), 2))
        primes = []
        t = 1009
        while len(primes) < len(edges):
            if all(t % d for d in range(2, isqrt(t)+1)):
                primes.append(t)
            t += 2
        private = dict(zip(edges, primes, strict=True))
        lifts = []
        for i in range(n):
            x, step = i, p
            for edge, ell in private.items():
                if i in edge:
                    target = 0 if i == edge[0] else ell
                    x += step*((target-x)*pow(step, -1, ell*ell) % (ell*ell))
                    step *= ell*ell
            x = next(z for j in range(1009) for z in [x+j*step]
                     if all(z % ell and all((z-y) % ell for y in lifts)
                            for edge, ell in private.items() if i not in edge))
            lifts.append(x)
        for f, ell in private.items():
            for i, j in edges:
                diff = lifts[i]-lifts[j]
                require(legendre(diff, p) == legendre(i-j, p), "fixed residue")
                require((diff % ell == 0) == (f == (i, j)), "private prime")
                require(diff % (ell*ell) != 0, "valuation one")
                checks += 1
    return checks


def main():
    counts = configurations() + ranks()
    # The exceptional exponent and the union over the template library.
    eps, alpha, lam, delta = map(Fraction, ("1/10", "1/8", "1/4", "1/4096"))
    r, h = 4, 20
    tau = max(1-r*eps, Fraction(1, 2)+alpha) + 2*h*r*delta + lam
    require(tau == Fraction(117, 128) and tau < 1, "library exponent")
    # No implication from a non-square integer to a nonsquare residue at one prime.
    for p in (101, 211, 419):
        x = p*p+1
        require(isqrt(x)**2 != x and legendre(x, p) == 1, "pointwise obstruction")
    counts["private divisor checks"] = private_primes()
    print(dict(counts), "exceptional exponent", tau)


if __name__ == "__main__":
    main()
