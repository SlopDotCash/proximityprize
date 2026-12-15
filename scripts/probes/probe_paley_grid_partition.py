#!/usr/bin/env python3
"""Exact constants for near-constant characters and the balanced partition."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod

from probe_paley_locator_shifts import H, exp_lower
from probe_paley_shift_multiplicities import require


ETA = F(78, 10**8)
FACTORS = [
    [(2, 36), (7, 3), (26407, 1), (279991, 1), (4533259, 1), (462478642316479903, 1)],
    [(2, 30), (3, 1), (5, 2), (7, 1), (71, 1), (202172094073993, 1), (90308905535905320959, 1)],
]
PRIMES = [365375409332725729550921208179070755120141565953,
          730750818665451459101842416358141509841924915201]


def spectrum():
    loss = F(4, H-1) + F(8*H, 28*(H-1))
    r = 1-F(12*H, 100*(H-1))
    require(r > loss and 60*(1-loss) < 122*(r-loss)**2, "capped spectrum")
    require(195**2*ETA <= F("0.03") and F(3*122, 391) < F("0.945"), "growth")
    for j, width, bound in [(2, H//512, F("0.994")), (3, H//128, F("0.99")),
                            (195, H//4, F("0.52"))]:
        e = 2*min(F("0.03"), j*j*ETA)*H
        degree = H*(width-e)*(H-width-e)/width-H+2*width
        require(e < width <= H//2 and degree > bound*H**2, "Wronskian width")
    require(F(5, 3)*F("0.945")*F("0.99") > 1, "third power")
    require(F(7, 3)*F("0.945")*F("0.52") > 1, "later powers")
    require((F(241, 256)/F("0.994")+F("0.000001"))/F("0.999") < F("0.95"),
            "coset split")
    require((F("0.945")+F("0.000001"))/F("0.999") < F("0.95"), "small spectrum")


def fields():
    floor = (H-1)**2+1
    require(floor == 1152921502459363330, "universal support")
    for p, factors, count, target in zip(PRIMES, FACTORS, [2368, 2976],
                                        [1164561880800690176, 1205754369057294252]):
        require(prod(q**e for q, e in factors) == p-1, "certified factorization")
        ds = [prod(q**a for (q, _), a in zip(factors, exps))
              for exps in product(*(range(e+1) for _, e in factors))]
        require(len(ds) == count and min(d for d in ds if d >= floor) == target, "divisors")
        require(target < F(20, 19)*H**2, "nonperiodic case")
        print("prime bits", p.bit_length(), "divisors", count, "labels at least", target)


def coefficients():
    for n, exponent, threshold in [(H//2, 24, F("0.00033")), (H, 48, F("0.000001"))]:
        t = n//16
        var = F(t*(n-t), n)
        require(var*ETA > exponent and var*F("0.03") > 400, "decay")
        # A rational upper bound for 3 sqrt(n).
        pre = 70000 if n == H//2 else 100000
        require(pre**2 >= 9*n, "prefactor")
        require(122*pre/exp_lower(F(exponent))+F(pre*H**3, 2**400) < threshold, "tail")
        require(F(pre*H, 2**400) < F(1, H*10**20), "pure grid characters")
    bad = 2*F("0.00033")/F("0.1")
    require((bad*F("1.001")+F(2, 10**17))/F("0.999") < F("0.01"), "conditioning")
    require((1/F("0.994")+F("0.1"))/F("0.999") < F(8, 7), "factor cap")


def operator():
    m = 7*H**2//8
    p = max(PRIMES)
    require(m*m < min(PRIMES), "small grid")
    require(m < exp_lower(F(42)), "natural logarithm")
    require(18+3+24*42+1 <= 1050, "integrated excess")
    require(15*p < m**3, "even tuples")
    require(26*1050*F(p, m**3) < (F("0.73")**6-F(1, m))**2, "sixth moment")
    require(F("0.73")**2+F("0.02") < F(3, 4)**2, "recombination")
    print("factor size", m, "normalized operator below 3/4")


def split(p, h, t):
    grid = {x for x in range(1, p) if pow(x, h, p) == 1}
    n, r = h//2, t//2
    require(len(grid) == h, "grid size")
    counts = Counter()
    for half in combinations(grid, n):
        for s, u in product(combinations(half, r), combinations(grid-set(half), t-r)):
            counts[frozenset(s+u)] += 1
    require(len(counts) == comb(h, t), "all supports")
    require(set(counts.values()) == {comb(t, r)*comb(h-t, n-r)}, "uniform splitting")
    for z in set(range(1, p))-grid:
        expected = Counter((prod(s) % p, prod(z-x for x in s) % p) for s in combinations(grid, t))
        actual = Counter()
        for s, w in counts.items():
            actual[prod(s) % p, prod(z-x for x in s) % p] += w
        require(all(actual[k] == v*comb(t, r)*comb(h-t, n-r) for k, v in expected.items()),
                "conditional split law")


if __name__ == "__main__":
    spectrum()
    fields()
    coefficients()
    operator()
    for prime, order in [(13, 6), (17, 8), (31, 10), (37, 12)]:
        for size in range(1, order):
            split(prime, order, size)
    print("verified 32 split laws")
