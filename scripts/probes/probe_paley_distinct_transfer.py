#!/usr/bin/env python3
"""Verify the locator estimate with arbitrary deletions and a dependence witness."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

from probe_paley_grid_partition import ETA, FACTORS, H, PRIMES, exp_lower, require

DELETIONS = 2**16


def retained():
    require(195**2*ETA+F(2*DELETIONS, H) < F("0.03"), "capped spectrum on the full grid")
    require(F(3*122, 391) < F("0.945"), "no subgroup")
    for j, width, bound in [(2, H//128, F("0.983")), (3, H//128, F("0.98")),
                            (195, H//4, F("0.52"))]:
        e = DELETIONS + 2*j*j*ETA*H
        degree = H*(width-e)*(H-width-e)/width-H+2*width
        require(e < width <= H//2 and e/H <= F("0.06"), "errors")
        require(degree > bound*H**2, "Wronskian lower bound")
    require(F(5, 3)*F("0.945")*F("0.98") > 1, "third power")
    require(F(7, 3)*F("0.945")*F("0.52") > 1, "higher powers")
    for p, factors, target in zip(PRIMES, FACTORS, [1164561880800690176, 1148337494340280240]):
        require(prod(q**e for q, e in factors) == p-1, "factorization")
        ds = [prod(q**a for (q, _), a in zip(factors, exps))
              for exps in product(*(range(e+1) for _, e in factors))]
        require(min(d for d in ds if d > F("0.983")*H**2) == target, "first divisor")
        require(target > F("0.996")*H**2, "period")
        print("prime bits", p.bit_length(), "period at least", target)


def fourier():
    for k, exponent in [(1, 48), (2, 24)]:
        n = (H-DELETIONS)//k
        r = (H//16-DELETIONS)//k-1
        v = F(r*(n-r), n)
        require(0 < 2*r <= n and v*ETA > exponent, "variance")
        require(v*F(".029") > 400 and 9*H <= 100000**2, "far characters")
        require(F(2*DELETIONS, H) < F(".001"), "change in means")
        require(v >= 4 and (F(4, 3)*(4+F(1, 2)))**2 <= 6**2, "mode")
        require(12*122/exp_lower(F(exponent))+F(100000*H**3, 2**400) < F(1, 10**7),
                "absolute Fourier tail")
    require(F(100000*H, 2**400) < F(1, 10**20*H), "pure grid tail")
    bad = 2*F("0.0000001")/F("0.01")
    require((bad*F("1.001")+F(2, 10**17))/F("0.999") < F("0.0001"), "conditioning")
    require((1/F("0.996")+F("0.01"))/F("0.999") <= F(100, 98), "factor cap")
    require((1/F("0.996")+F("0.0000001"))/F("0.999") <= F(100, 99), "whole law")


def norm():
    m = 98*H**2//100
    u = F("0.99")*H**2
    require(m**2 < min(PRIMES) and m < exp_lower(F(42)), "incidence range")
    require(18+3+24*42+1 <= 1050, "cubic coefficient")
    for p, b in zip(PRIMES, [40, 41]):
        require(100**2 <= p and 15*p < F(".5")*m**3, "even tuples")
        require((4+F(1, 100))**2+F(".5") < 17, "infinity")
        require(17*1050*F(p, m**3) < (F("0.679")**6-F(1, m))**2, "sixth moment")
        require(F("0.679")**2+2*F("0.0001") < F("0.68")**2, "recombination")
        gap = (1-F("0.68")**2)*u**2
        require(p < (1-F(1, 2**b))**2*(p+gap), "distinct transfer")
        print("prime bits", p.bit_length(), "norm below 0.68, distinct gap above 2^-", b)


def dependent():
    grid = {x*x % 17 for x in range(1, 17)}
    half = {1, 4, 8, 15}

    def labels(sites, t, c):
        return [prod(6-x for x in s) % 17 for s in combinations(sorted(sites), t)
                if prod(s) % 17 == c]

    counts = Counter(labels(grid, 4, 4))
    require(sum(counts.values()) == 10 and len(counts) == 8, "support fibers")
    a, b = labels(half, 2, 15), labels(grid-half, 2, 15)
    out = [[x*y % 17 for y in b] for x in a]
    require(out == [[15, 7], [7, 1]], "local labels")
    w = [[F(1, counts[y]) for y in row] for row in out]
    require(w[0][0]*w[1][1]-w[0][1]*w[1][0] == F(3, 4), "dependence")
    print("inverse-fiber determinant 3/4")


if __name__ == "__main__":
    retained()
    fourier()
    norm()
    dependent()
