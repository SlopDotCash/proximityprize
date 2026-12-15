#!/usr/bin/env python3
"""Least n = 2^nu (n <= 8192) at which theta_far(n,k) < PC(n,k) (inverse form of Theorem A forces an anchored product
centre for every list at exact agreement k+1 larger than theta_far), per rate; exact rational comparison."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from fractions import Fraction
from theoremA_constants import PC, theta_far
for den in [2, 4, 8, 16]:
    for nu in range(4, 14):
        n = 2 ** nu; k = n // den
        if n - k - 1 < 4: continue
        pc = PC(n, k); tf = theta_far(n, k)
        ratio = tf / pc
        # print ratio with 4 significant digits without float overflow
        num, dnm = ratio.numerator, ratio.denominator
        r = Fraction(num * 10000 // dnm, 10000)
        print(f"rate 1/{den} n={n}: theta_far/PC ~ {float(r):.4f}  {'<1' if tf < pc else '>=1'}")
        if tf < pc and nu >= 6:
            break
