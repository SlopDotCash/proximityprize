#!/usr/bin/env python3
"""Check reciprocal witnesses, including agreement at their pole."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from itertools import combinations
from math import prod

from probe_paley_grid_partition import ETA, H, PRIMES, exp_lower, require


def estimates():
    for j, exponent in [(2, 24), (4, 12)]:
        n, r = H//j-1, H//(16*j)-2
        v = F(r*(n-r), n)
        require(v*ETA > exponent and F(".03")*v > 400, "angular decay")
        require(36*F(22, 7)/(8*F(".97")) < 16, "angular prefactor")
        upper = 228*4/exp_lower(F(exponent))+F(100000*H**2, 2**400)
        require(upper < (F("0.0000001") if j == 2 else F(".0057")), "pair tail")
    require(2/F(".996")+F(".0000001") < F(100, 49), "atom")
    require(2/F(".996") < F("2.009"), "factor")
    require(F(".001")*H**2 > F("5.01")**2, "rounding")
    p = max(PRIMES)
    m = H**2//6
    require(m**3 > 30*p and F(1, m) < F(".00001")**3, "sixth moment")
    require(17*1050*p < (F(".452")*H)**6, "leading term")
    require(F(".452")**2*F("5.01") > 1, "large tail")
    require(F(".452")**2*(F("2.01")+4*F(".0057")) <
            (F(".81")**2-F(".00001"))**2, "average")
    for p, b in zip(PRIMES, [43, 44]):
        gap = (1-F(".81")**2)*(F(".49")*H**2)**2
        require(p < (1-F(1, 2**b))**2*(p+gap), "supersets")
        require(F(".49")*H**2 > F(p, 2**128), "budget")


def evaluate(poly, x, p):
    return sum(a*pow(x, i, p) for i, a in enumerate(poly)) % p


def witness(p, z, sites):
    t = len(sites)
    loc = [1]
    for x in sites:
        loc = [((loc[i-1] if i else 0)-x*(loc[i] if i < len(loc) else 0)) % p
               for i in range(len(loc)+1)]
    require(loc[0] == pow(z, t, p) and loc[-1] == 1, "end coefficients")
    f = [-k % p for k in loc[1:-1]]
    scalar = -evaluate(f, z, p) % p
    q = [0]*(t-2)
    for j in range(t-3, -1, -1):
        q[j] = (f[j+1]+(z*q[j+1] if j < t-3 else 0)) % p
    require((2*z*evaluate(q, z, p)-(2-t)*scalar) % p == 0, "pole")
    for x in sites:
        u = (pow(x, t, p)+pow(z, t, p))*pow(x, -1, p)
        require(((x-z)*evaluate(q, x, p)-u-scalar) % p == 0, "ordinary sites")
    return scalar


def examples(p, h):
    grid = {x for x in range(1, p) if pow(x, h, p) == 1}
    count = 0
    for z in grid:
        pairs = [(x, z*z*pow(x, -1, p) % p) for x in grid if x < z*z*pow(x, -1, p) % p]
        require(2*len(pairs)+2 == h, "orbits")
        for t in range(3, h):
            labels = set()
            for chosen in combinations(pairs, t//2):
                sites = [x for pair in chosen for x in pair]+([p-z] if t % 2 else [])
                require(len(set(sites)) == t and z not in sites, "support")
                labels.add(witness(p, z, sites))
                count += 1
            require(labels, "nonempty label family")
    return count


if __name__ == "__main__":
    estimates()
    print("reciprocal supports", sum(examples(p, h) for p, h in
          [(7, 6), (13, 12), (17, 16), (31, 10), (37, 12), (41, 20)]))
