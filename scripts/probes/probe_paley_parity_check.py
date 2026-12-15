#!/usr/bin/env python3
"""Exact projective Reed–Solomon sign moments, including infinity and all zero sites."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations_with_replacement, product
from math import comb, factorial, perm, prod

from probe_paley_shift_multiplicities import require


def forms(p, h):
    """Represent each class by a polynomial monic on the finite chart."""
    Q = {x*x % p for x in range(1, p)}

    def sign(u):
        return 0 if u == 0 else (1 if u in Q else -1)

    for d in range(h+1):
        for coeff in product(range(p), repeat=d):
            col = []
            for x in range(p):
                v = 1
                for c in coeff:
                    v = (x*v+c) % p
                col.append(sign(v))
            yield tuple(col + [int(d == h)])


def count(p, h):
    return (p**(h+1)-1)//(p-1)


def avoid(p, h, ell):
    return sum((-1)**j * comb(ell, j) * count(p, h-j) for j in range(min(ell, h)+1))


def check_top(p, r, A):
    h, m = 2*r-2, len(A)
    require(p >= 2*r and len(set(A)) == m, ("input", p, r))
    distinct = perm(m, 2*r)*p**(r-1)
    even = 0
    for picks in combinations_with_replacement(range(m), r):
        multiplicities = [2*picks.count(i) for i in set(picks)]
        ways = factorial(2*r)//prod(factorial(n) for n in multiplicities)
        even += ways*avoid(p, h, len(multiplicities))
    actual = sum(sum(col[i] for i in A)**(2*r) for col in forms(p, h))
    require(distinct+even == actual, ("threshold", p, r, A, distinct, even, actual))
    print(f"p={p} r={r} m={m} distinct={distinct} all-even={even} total={actual}")


def check_projective(p):
    q = p+1
    # Classify by the number of projective zeroes. A double root is a square class.
    split, nonsplit = [], []
    for col in forms(p, 2):
        if col.count(0) == 1:
            continue
        require(sum(col) == 0, ("balance", p, col))
        (split if 0 in col else nonsplit).append(col)
    require(len(split)*2 == p*q and len(nonsplit)*2 == p*(p-1), ("counts", p))
    # Independent input to the Lean tensor contraction. Check every multiplicity type.
    for sites in combinations_with_replacement(range(q), 4):
        mult = sorted(sites.count(i) for i in set(sites))
        pairs = sum(comb(a, 2) for a in mult)
        triples = sum(comb(a, 3) for a in mult)
        matchings = 3 if mult == [4] else int(mult == [2, 2])
        kernel = 3-q*pairs+(2*p+1)*triples+p*p*matchings-q*(2*p+1)*(mult == [4])
        correlation = sum(prod(col[i] for i in sites) for col in split+nonsplit)
        require(correlation == kernel, ("four-site tensor", p, sites, correlation, kernel))
    tests = 0
    # All supports including infinity, then signed weights with nonconstant magnitudes.
    for alphabet in [(0, 1), (-2, 0, 1)]:
        if p > 7 and len(alphabet) > 2:
            break
        for weights in product(alphabet, repeat=q):
            W = sum(weights)
            v = tuple(q*x-W for x in weights)
            E = sum(x*x for x in v)
            F = sum(x**4 for x in v)

            def squares(cols):
                return [sum(x*y for x, y in zip(v, col))**2 for col in cols]

            S, N = squares(split), squares(nonsplit)
            require(sum(S) == sum(N) == (p*p-1)*E//2, ("second", p, weights))
            V = 2*sum(x*x for x in S)
            T = sum(x*x for x in N)
            require(V+2*T == 6*p*p*E*E-2*q*(2*p+1)*F, ("fourth", p, weights))
            require(p*V <= (6*p**3-q*q*(p-1))*E*E-2*p*q*(2*p+1)*F,
                    ("off diagonal", p, weights))
            tests += 1
    print(f"p={p} projective weights={tests} split={len(split)} nonsplit={len(nonsplit)}")


if __name__ == "__main__":
    for prime in (5, 7, 11):
        check_projective(prime)
    check_top(5, 2, (0, 1, 2, 3, 5))
    check_top(7, 3, (0, 1, 3, 4, 5, 7))
    check_top(11, 3, (0, 1, 2, 4, 7, 8, 10, 11))
    check_top(11, 4, (0, 2, 3, 5, 6, 7, 9, 11))
