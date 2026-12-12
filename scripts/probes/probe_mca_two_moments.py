#!/usr/bin/env python3
"""Exact scalar inequalities for the two endpoint and triple-sum tests."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb

from probe_mu64_unit_lattice import require
from probe_padded_deep_mca import BLS as P

L = P//2**128 - 40


def triple():
    n, a = 255, 25
    g = F(1, (2**a)*comb(n, a))
    prob = F(comb(2*a, a), (4**a)*(n+1-a))
    c = (F(3, 8)**n * F(2, 3)**(2*a)
         * sum(F(comb(a, j)*comb(n-a, a-j), comb(n, a))*F(21, 16)**j
               for j in range(a+1)))
    require(c*L**3 > 5*prob + 2*g*L, "signed triple inequality")
    require(24*256**255 < 70**255 * L**4, "fourth sum")
    print("Triple and fourth-sum inequalities passed")


def endpoints():
    extra = (7, 119, 125, 18, 22, 52)
    sites = set(range(128)) | {128+j for j in extra}
    require(len(sites) == 134 and sites.isdisjoint({128, 129}), "puncture")
    signatures = Counter((sum(v), sum(j*t for j, t in zip(extra, v)) % 128)
                         for v in product(range(-1, 2), repeat=6))
    require(Counter(signatures.values()) == {1: 505, 2: 112}, "double sites")
    require(P > 249**32, "two reductions")
    for r, cap in [(146-3*56//4, 5), (146-3*36//4, 20), (122, 41)]:
        require(125//(125-r) == cap, "squared radius")
    d = F(L, 2*(L-2**121))
    require(8**125 < 3**125 * 2**177 and d < F(51, 100), "log estimate")
    cost = 134*((1-2*d+F(3, 2)*d*d)*F(177, 125)+4*d-2*d*d)
    require(cost < 274 and (F(L**2, 2**121)-L)**2 > 2**265, "input size")
    # For paired factors cos^4(theta) cos^4(theta + pi/4) at odd frequency.
    require(F(5, 7)**2 > F(1, 2) and F(6, 7)**4 < F(9, 16), "phase")
    phase = F(comb(536, 268), 256*16**134) + F(9, 16)**64

    def tail(k):
        return F(sum(comb(134, j)*5**j*3**(134-j) for j in range(k)), 8**134)

    mass = 10*phase + 40*tail(56) + 41*3**12*tail(36)
    require(mass < F(1, 2**9), "total reference mass")
    print("Endpoint test passed with 505 singletons and 112 double bins")


if __name__ == "__main__":
    triple()
    endpoints()
