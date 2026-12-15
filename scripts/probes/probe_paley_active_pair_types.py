#!/usr/bin/env python3
"""Exact orbit form of the active-type spectral bound."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random

from probe_paley_pair_representations import group, permutation


def key(s,t,p):
    if s == t:
        return -2
    if set(s).intersection(t):
        return -1
    a,x = s
    b,y = t

    def det(i,j):
        if i == p:
            return 1
        if j == p:
            return -1
        return i-j

    ratio = det(a,b)*det(x,y)*pow(det(a,y)*det(x,b),-1,p) % p
    return min(ratio,pow(ratio,-1,p))


def check(p,A,B,perms,sizes):
    m,n = len(A),len(B)
    L = m*(m-1)*n*(n-1)
    h = Counter(key(s,t,p) for s,t in product(combinations(A,2),combinations(B,2)))
    ratios = Counter((a-b)*(x-y)*pow((a-y)*(x-b),-1,p) % p
                     for (a,x),(b,y) in product(permutations(A,2),permutations(B,2)))
    energy = sum(v*v for v in ratios.values())
    assert sum(ratios.values()) == L
    orbit = sum(Fraction(v*v,sizes[k]) for k,v in h.items())
    assert 4*orbit*len(perms) == energy
    # Independent averaging in the group: inner products of an indicator
    # with its translates on each side.
    average = 0
    for perm in perms:
        x = sum(perm[a] in A for a in A)
        y = sum(perm[b] in B for b in B)
        average += x*(x-1)*y*(y-1)
    assert average == energy

    def chi(a):
        return 1 if pow(a,(p-1)//2,p)==1 else -1

    trace = sum(sum(chi(a-b)*chi(x-b) for b in B)**2 for a,x in product(A,repeat=2))
    cycle = sum(v*chi(k) for k,v in ratios.items())
    assert trace-m*n*(m+n-1) == cycle == 4*sum(v*chi(k) for k,v in h.items())


def main():
    rng = Random(70512)
    cases = orbits = 0
    for p in (5,7,11,13,17,19,23):
        perms = [permutation(g,p) for g in group(p)]
        pairs = list(combinations(range(p+1),2))
        sizes = Counter(key(s,t,p) for s,t in product(pairs,repeat=2))
        assert len(sizes)==(p+3)//2
        for k,v in sizes.items():
            if k>0:
                assert 4*v == len(perms)*(1 if k==p-1 else 2)
        orbits += len(sizes)
        for m,n in ((2,2),(2,3),(3,3),(3,4),(4,5),(5,5),(5,8)):
            if m+n <= p:
                x = rng.sample(range(p),m+n)
                check(p,x[:m],x[m:],perms,sizes)
                cases += 1
    print(f'{orbits} pair orbits, {cases} exact cross-ratio and group averages')


if __name__ == '__main__':
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    main()
