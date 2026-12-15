#!/usr/bin/env python3
"""Exact primary-interpolation surplus with the kernel-checked exact local rank
(PrimeHDQuotientContact.exactRankD1 / exactDimD1, transcribed literally), at n = 2^30, rate 1/2."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from math import isqrt
n = 2**30
d = 2**29 - 1          # message degree bound w (natDegree <= w)

def exactDimD1(w, D, s):
    tot = 0
    for b1 in range(s + 1):
        top = ((D - 1 - (w - 1)*b1)//w + 1) if (w - 1)*b1 < D else 0
        for b0 in range(top):
            tot += D - w*b0 - (w - 1)*b1   # Nat subtraction; positive here
    return tot

def exactRankD1(m, s, w, D):
    tot = 0
    for i in range(m):
        for j in range(i + s + 1):
            if i + (w - 1)*j < D:
                a = min(min(m - 1 - i, j) + 1, min(i, j) + 1 - max(j - s, 0))
                tot += a
    return tot

def C(r, h):  # closed form local rank of the notes (unrestricted space)
    return (h+1)*r*(r+1)//2 - sum(max(2*l+1-r,0)*max(l+h+1-r,0) for l in range(r))

def surplus(r, h, t):
    D = r*t
    return exactDimD1(d, D, h) - n*exactRankD1(r, h, d, D)

rows = [("314,991,700 chain (coeff-derivatives)", 11, 2, isqrt(n*d) - 500000),
        ("P1 319,373,768 chain (cubic primary)", 15, 3, -(-4391*n//6250)),
        ("P2 321,048,805 chain (second Darboux)", 16, 4, -(-701*n//1000))]
for name, r, h, t in rows:
    D = r*t
    print(name, "r", r, "h", h, "t", t, "errors", n - t)
    print("   exactRankD1 =", exactRankD1(r, h, d, D), " C(r,h) =", C(r, h))
    print("   exactDimD1  =", exactDimD1(d, D, h))
    print("   surplus     =", surplus(r, h, t))
    print("   jet degree cap b0 = floor((D-1)/(d-1)) =", (D - 1)//(d - 1))
