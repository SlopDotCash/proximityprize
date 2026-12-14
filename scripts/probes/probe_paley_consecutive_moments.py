#!/usr/bin/env python3
"""Check two consecutive elementary symmetric character statistics."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations, product
from fractions import Fraction as F
from math import comb

from probe_paley_shift_multiplicities import require


def symmetric(signs, k):
    v = [1]+[0]*(k+1)
    for x in signs:
        for j in range(k+1, 0, -1):
            v[j] += x*v[j-1]
    s = sum(signs)
    nz = sum(x*x for x in signs)
    for j in range(1, k+1):
        require((j+1)*v[j+1] == s*v[j]-(nz-j+1)*v[j-1], "recurrence")
    return v


def gram(p, a, weights, k):
    m = len(a)
    c = [pow(i, (p-1)//2, p) for i in range(p)]
    c = [z if z < 2 else -1 for z in c]
    rows = [symmetric([w*c[(x-y) % p] for x, w in zip(a, weights)], k) for y in range(p)]
    for j in (k, k+1):
        den = comb(m, j)
        s = sum(v[j]**2 for v in rows)
        require(max(0, s-p*den-den**2)**2 <= (2*j-2)**2*p*den**4, "diagonal Gram")
    den = comb(m, k)*comb(m, k+1)
    s = sum(v[k]*v[k+1] for v in rows)
    require(s*s <= (2*k)**2*p*den**2, "mixed Gram")


def large_rows():
    count = 0
    for m in (64, 127, 256):
        for z in (0, 1):
            for r in range(m-z+1):
                for k in (1, 2, 3, 4, 5, 6, 7):
                    s = 2*r-(m-z)
                    if s <= 0 or s*s < 8*k*m:
                        continue
                    v = symmetric([1]*r+[-1]*(m-z-r)+[0]*z, k)
                    f = F(s, m)
                    loss = F(4*k*m, s*s)
                    for j in range(1, k+2):
                        bound = (1-loss)**(j-1)*f**j
                        require(v[j] >= comb(m, j)*bound, "positive row")
                    count += 1
    return count


def constants():
    z = F(".8556")
    require(z**2+z**4/2 > 1, "first transition")
    t, u, r = F(3, 2), F(1, 10), F(3, 23)**2
    a = t*u
    require(r > a**2*((1-a)**2+r), "tail beyond one")
    lower = (1+r)*u-F(3, 2)*t*u**2+F(2, 3)*t*t*u**3
    bound = 10*(1+r)+4*t+2*t*t-10*lower+50*u*u*((1-a)**2+r)
    z = F(".3973")
    require(50*z*z*((1+t*z)**2+r) > bound, "square root")
    print("square-root upper cost", bound)


if __name__ == "__main__":
    constants()
    print("positive row tests", large_rows())
    count = 0
    for p in (3, 5, 7, 11):
        for m in range(2, p+1):
            for sites in combinations(range(p), m):
                for w in (product((-1, 1), repeat=m) if p <= 7 else [(1,)*m]):
                    for order in range(1, min(m, 5)):
                        gram(p, sites, w, order)
                        count += 1
    print("consecutive Gram tests", count)
