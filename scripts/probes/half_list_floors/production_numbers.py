#!/usr/bin/env python3
"""Exact constants for HalfListKernelFloors production theorems (n = 2^30, rate 1/2)."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
n = 2**30; w = 2**29 - 1
P1 = 2**30*(2**128+192)+1; P2 = 2**30*(2*2**128+13)+1
assert P1 == 365375409332725729550921208179070755120141565953
assert P2 == 730750818665451459101842416358141509841924915201
c = 1024
for name, P, r, s, t in [("first prime, cubic chain", P1, 15, 3, 754368056),
                         ("second prime, cubic chain", P2, 15, 3, 754368056),
                         ("second prime, quartic chain (primary only)", P2, 16, 4, 752693019)]:
    B = P // 2**128
    D = r*t
    b0 = (D - 1)//w
    K = (s + 1)*n//(2*c) + 1
    L = (B - 2*b0)//s - K
    total = 2*b0 + s*(K + L)
    print(name, "B", B, "e", n - t, "D", D, "b0", b0, "K", K, "Lmax", L, "total", total, total <= B)
    assert total <= B and 2*b0 + s*(K + L + 1) > B
    # light threshold: factors with wdeg - (w-1) + c <= t are light
    print("   light iff wdeg <=", t + w - 1 - c, " normalized", (t + w - 1 - c)/n)
