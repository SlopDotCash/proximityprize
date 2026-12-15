#!/usr/bin/env python3
"""Markdown staircase tables (Task 1): windows of agreement t, plain family, exact list size."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from staircase import count_unreserved, count_reserved, max_class, n
from math import comb, log2, pi
RATES = [(1, 2), (1, 4), (1, 8), (1, 16)]
def lg2(x):
    b = x.bit_length()
    if b < 900:
        return log2(x)
    return b - 900 + log2(x >> (b - 900))
for (a, b) in RATES:
    k = n * a // b
    print(f"\n#### Rate {a}/{b} (k = {k:,})\n")
    print("| h | s | agreement window t - k | errors e | family | list size (exact) | log2 |")
    print("|---:|---:|---|---|---|---:|---:|")
    for hl in range(0, 28):
        h = 1 << hl
        s = n // h
        if s * a % b: continue
        m = s * a // b
        if m < 1 or m + 1 > s - 1: continue
        exact = s <= 1024
        rho = a / b
        H = -(rho * log2(rho) + (1 - rho) * log2(1 - rho))
        # unreserved at t = k + h
        if exact:
            U = max_class(count_unreserved, s, m + 1)[0]
            Us = f"{U:,}" if U < 10 ** 45 else f"{U:.4e}".replace('e+', ' x 10^')
            lU = lg2(U)
        else:
            Us = "-"
            lU = s * H - 0.5 * log2(2 * pi * s * rho * (1 - rho)) - log2(s)
        print(f"| 2^{hl} | {s} | {h} | {n-k-h:,} | U({s}) unreserved | {Us} | {lU:.2f} |")
        if h >= 2:
            if exact:
                R = max_class(count_reserved, s, m + 1)[0]
                Rs = f"{R:,}" if R < 10 ** 45 else f"{R:.4e}".replace('e+', ' x 10^')
                lR = lg2(R)
            else:
                Rs = "-"
                lR = lU + log2((s - m - 1) / s)
            print(f"| 2^{hl} | {s} | {h+1} .. {2*h-1} | {n-k-2*h+1:,} .. {n-k-h-1:,} | R({s}) reserved (Al Kindi) | {Rs} | {lR:.2f} |")
