#!/usr/bin/env python3
"""Exact certificates and small-grid controls for mca-jet-entropy.md."""

from fractions import Fraction as Q
from math import factorial, isqrt

from probe_mu64_unit_lattice import require

N = 2**30
D = N//2-1
A = 132*2**22+2452


def entropy():
    require(Q(A, 2*D) < Q(515628, 10**6), "ordinary or projective mean")
    require(Q(262, D) < Q(1, 2000000), "missing slots")
    a = Q(707, 1000)
    require(a*(1-a) >= (2*a-1)/2, "tilt")
    price = (2*a*Q(15628, 10**6)+Q(1, 2000000))/(2*a-1)
    require(price < Q(267, 5000) and 350*Q(267, 5000)**2 < 1, "cost")
    require(175**43 > 2**145 * factorial(43), "first 43 slots")
    total = 0
    for j in range(44, 176):
        u = isqrt(j*175*10**12)+1
        require(u*u >= j*175*10**12, "upper square root")
        total += 2*(1-Q(u, 175*10**6))
    require(total > Q(117, 2), "last 132 slots")
    print("first 43 > 72.5 bits, last 132 at least", total,
          "bits, total > 131 bits")


def chains():
    for length in range(1, 24):
        for y in range(-1, 11):
            for t in range(4):
                lhs = sum(max(0, y-t*i) for i in range(length))
                for a in [Q(0), Q(1, 2), Q(707, 1000), Q(1)]:
                    require(lhs >= length*(a*y-a*a*t*(length-1)/2), "chain")


if __name__ == "__main__":
    entropy()
    chains()
