#!/usr/bin/env python3
"""Check projective collision counts and arithmetic in the rich-map argument."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import comb, isqrt, perm
from random import Random

from probe_paley_shift_multiplicities import require


def projectivities(p):
    for a in range(1, p):
        for b in range(p):
            yield a, b, 0, 1
    for a in range(p):
        for b in range(p):
            for d in range(p):
                if (a*d - b) % p:
                    yield a, b, 1, d


def ratios(p, a_set):
    r = Counter()
    for a, b, c, d in permutations(a_set, 4):
        x, y, z = (pow(t-d, -1, p) for t in (a, b, c))
        r[(z-x)*pow(y-x, -1, p) % p] += 1
    return r


def check_maps(p, rng):
    m = isqrt(p)
    a_set = set(rng.sample(range(p), m))
    b_set = set(range(m))
    inv = [pow(x, p-2, p) for x in range(p)]
    ra, rb = ratios(p, a_set), ratios(p, b_set)
    triples = cross = same = count = five = 0
    shapes = Counter()
    for a, b, c, d, e in permutations(a_set, 5):
        x, y, z, w = (inv[(t-d) % p] for t in (a, b, c, e))
        s = inv[(y-x) % p]
        shapes[((z-x)*s % p, (w-x)*s % p)] += 1
    for a, b, c, d in projectivities(p):
        count += 1
        images = {(a*t+b)*inv[(c*t+d) % p] % p for t in a_set if (c*t+d) % p}
        hit = len(images & a_set)
        triples += perm(hit, 3)
        same += perm(hit, 4)
        five += perm(hit, 5)
        cross += perm(len(images & b_set), 4)
        # Shift the input so the denominator is nonzero at the new origin.
        s = (a+b+c) % p
        if not (c*s+d) % p:
            s += 1
        b1, d1 = a*s+b, c*s+d
        w = b1*inv[d1 % p] % p
        u = (a*d1-b1*c)*inv[d1 % p]**2 % p
        v = -2*c*u*inv[d1 % p] % p
        scale = 2*u*inv[d1 % p] % p
        jet = (2*u*u-w*v, 2*w*u, -v, 2*u)
        require(scale and all((x-scale*y) % p == 0
                              for x, y in zip(jet, (a, b1, c, d1), strict=True)),
                "projective two-jet")
    require(count == p**3-p, "projective group order")
    require(triples == perm(m, 3)**2, "three-transitivity")
    require(same == sum(v*v for v in ra.values()), "cross-ratio energy")
    require(cross == sum(v*rb[l] for l, v in ra.items()), "mixed energy")
    require(five == sum(v*v for v in shapes.values()), "five-label energy")
    return count


def constants(n, k):
    # n is the number of point constraints. p >= n, so p = n is worst here.
    e, d = 3*k//5, 5*n//k
    r, j, h = (2*k+4)//5, (4*k+24)//25, (2*k+24)//25
    require((e+1)*(d+3) > 3*n, "interpolation")
    require(e+r-1 < k and 2*(h-1) < j, "orders")
    require(1+5*d < n, "inseparable identity excluded")
    require(comb(2*h, 2) - comb(h, 2) - comb(h+1, 2) == h*(h-1), "local length")
    costs = [Fraction(d, comb(r-j+2, 2)), Fraction(n, (k-2)*h*(h-1)),
             Fraction(1, k-2), Fraction(2, j-1)]
    require(k**3 * max(costs[:2]) <= 174*n, "isolated points and high multiplicity")
    require(k * max(costs[2:]) <= 14, "remaining curves")
    if k*k <= n:
        require(k**5*(d + max(costs)*d**2) <= 4375*n**3, "rich-map estimate")


def main():
    rng = Random(20261212)
    total = sum(check_maps(p, rng) for p in (17, 19, 23, 29, 31, 37, 41, 43, 53, 59, 67))
    pairs = 0
    for k in list(range(141, 1025)) + [2**e + t for e in (20, 30, 80) for t in (-1, 0, 1)]:
        for n in (k, 2*k, k*k, k**3, k**4, rng.randrange(k, k**3)):
            constants(n, k)
            pairs += 1
    print(f"{total} projectivities, {pairs} parameter checks")


if __name__ == "__main__":
    main()
