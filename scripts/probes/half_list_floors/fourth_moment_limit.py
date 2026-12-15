#!/usr/bin/env python3
"""Exact limit of the kernel-checked fourth-moment criterion (SupportDeficitMatrix.interleaved_at_errors)
at rate 1/2, n = 2^30, budget 2n.  Finds the smallest agreement t for which hstrict holds."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from fractions import Fraction as Fr
from math import isqrt
n = 2**30
k = 2**29
s = k - 1
m = 2*n + 1
def ok(t, l):
    a = Fr(t - s)
    L = 1 + Fr(m) * (Fr(n)*s - t*t) / (n*a)
    lhs = 2*L*(L-1)*(L+1)**2
    rhs = m*(1 - (Fr(s - l)/a)**2)
    return lhs < rhs
J = isqrt(n*s)
while J*J <= n*s: J += 1
print("Johnson t (first t with t^2 > n s):", J, "errors", n - J)
best = None
for t in range(J, J - 40, -1):
    l = 2*t - n
    if ok(t, l):
        best = t
    else:
        print("fails at t =", t, "errors", n - t)
        break
print("smallest t passing:", best, "errors", n - best, "first failure >=", n - best + 1)
