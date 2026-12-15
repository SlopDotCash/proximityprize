#!/usr/bin/env python3
"""Exact check in Z[zeta_8] that E5: F(x,Y) = (1 + z x^2) Y^2 - (z + z^3) x Y + (z^3 - x^2) is saturated
on mu_8^2: for each x = z^k there are exponents a != b with F(z^k, Y) = (1 + z^(1+2k))(Y - z^a)(Y - z^b)."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import sys
sys.path.insert(0, __import__('os').path.dirname(__file__))
from tpc_cyclo import Cyc
C = Cyc(8)
z = lambda k: C.root(k)
ok = True
for k in range(8):
    x = z(k); x2 = z(2 * k)
    A = C.add(C.one(), C.mul(z(1), x2))
    B = C.neg(C.mul(C.add(z(1), z(3)), x))
    Cc = C.sub(z(3), x2)
    hit = None
    for a in range(8):
        for b in range(a + 1, 8):
            # A (Y - z^a)(Y - z^b) = A Y^2 - A (z^a + z^b) Y + A z^(a+b)
            if C.neg(C.mul(A, C.add(z(a), z(b)))) == B and C.mul(A, z(a + b)) == Cc:
                hit = (a, b)
    print(f"x = z^{k}: roots z^{hit}" if hit else f"x = z^{k}: NOT split")
    ok &= hit is not None
print("E5 saturated on mu_8^2 in characteristic 0:", ok)
