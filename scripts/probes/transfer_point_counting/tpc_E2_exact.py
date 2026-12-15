#!/usr/bin/env python3
"""Exact (mod p) confirmation of the branching of the mu_16 quartic pencils E2:
W = ZA' ZB - ZA ZB' is squarefree of degree 6 and the critical-value polynomial
D(t) = Res_x(ZA - t ZB, W) (degree 6) is squarefree, so phi = ZA/ZB has six simple branch points,
monodromy S_4 and an irreducible genus-4 fibre correspondence.  Also checks phi(0) != phi(inf),
phi unramified at 0 and inf (so |S| = 12).  Usage: python3 tpc_E2_exact.py"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import sys
sys.path.insert(0, __import__('os').path.dirname(__file__))
from tpc_verify import padd, pscale, pmul, pdivmod, pder, ev, locator, trim, root_of_unity

def pgcd(a, b, p):
    a, b = trim(a[:]), trim(b[:])
    while b != [0]:
        _, r = pdivmod(a, b, p)
        a, b = b, r
    return a

def resultant(a, b, p):
    # Euclidean resultant over F_p
    a, b = trim(a[:]), trim(b[:])
    res = 1
    while True:
        da, db = len(a) - 1, len(b) - 1
        if db == 0:
            return res * pow(b[0], da, p) % p
        _, r = pdivmod(a, b, p)
        if r == [0]:
            return 0
        dr = len(r) - 1
        res = res * pow(b[-1], da - dr, p) % p
        if da % 2 == 1 and db % 2 == 1:
            res = (-res) % p
        a, b = b, r

def interpolate(xs, ys, p):
    n = len(xs); coeffs = [0] * n
    for i in range(n):
        num = [1]; den = 1
        for j in range(n):
            if j != i:
                num = pmul(num, [(-xs[j]) % p, 1], p); den = den * (xs[i] - xs[j]) % p
        c = ys[i] * pow(den, p - 2, p) % p
        for k, v in enumerate(num):
            coeffs[k] = (coeffs[k] + c * v) % p
    return trim(coeffs)

p, N = 1000000033, 16
z = root_of_unity(N, p)
dom = [pow(z, i, p) for i in range(N)]
for A, B in [((0, 1, 2, 9), (3, 11, 12, 14)), ((0, 1, 6, 9), (4, 7, 10, 15))]:
    ZA = locator([dom[e] for e in A], p); ZB = locator([dom[e] for e in B], p)
    W = padd(pmul(pder(ZA, p), ZB, p), pscale(p - 1, pmul(ZA, pder(ZB, p), p), p), p)
    sqf = pgcd(W, pder(W, p), p) == [W[0] * 0 + pgcd(W, pder(W, p), p)[0]] and len(pgcd(W, pder(W, p), p)) == 1
    ts = list(range(2, 12))
    Ds = [resultant(padd(ZA, pscale(p - t, ZB, p), p), W, p) for t in ts]
    D = interpolate(ts, Ds, p)
    Dsq = len(pgcd(D, pder(D, p), p)) == 1
    diff = padd(ZA, pscale(p - 1, ZB, p), p)
    e_inf = 4 - (len(diff) - 1)
    phi0 = ZA[0] * pow(ZB[0], p - 2, p) % p
    print(f"A={A}: deg W={len(W)-1}, W squarefree={sqf}, deg D={len(D)-1}, D squarefree={Dsq}, "
          f"e_inf={e_inf}, W(0)!=0: {W[0] != 0}, phi(0) != phi(inf)=1: {phi0 != 1}, "
          f"phi(0), phi(inf) not critical: {ev(D, phi0, p) != 0 and ev(D, 1, p) != 0}")
