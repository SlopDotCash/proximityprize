#!/usr/bin/env python3
"""Integer-only profile and obstruction checks for paley-prefix-operator.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from math import comb, isqrt


def budget(p, b, j, x):
    return b*(j-2*x)**2 + 4*x*(p//2+j-2*x)


def certificate(p, n, scale=10**9):
    # Round each prefix bound up, computing all increments of that same profile.
    ticks = [0]
    for j in range(1, n+1):
        squared = min(budget(p, n, j, x) for x in range((j+1)//2))
        ticks.append(1+isqrt(squared*scale**2-1))
    cap = Fraction(sum((x-y)**2 for x, y in zip(ticks, ticks[1:])), scale**2)
    total = n*(n-1)
    if not total/2 <= cap <= total:
        raise ArithmeticError("wrong spectral range")
    trace = cap**2 + (total-cap)**2
    count = (trace-total*(2*n-3)+8*comb(n, 4))//32
    return cap, count


def obstruction(p):
    # Worst positive-part cost, allowing any signs and any zero pattern.
    checks = 0
    d = p//2
    for j in range(2, d+1):
        b = d//j
        for x in range(1, j//2+1):
            for s in range(x+1):
                degree = x*(d+j-2*x)-(x-s)*(j-x-s)
                if b*x*(j-x) > degree or budget(p, b, j, x) < b*j*j:
                    raise ArithmeticError("local row obstruction")
                checks += 1
    return checks


if __name__ == "__main__":
    p, n = 65537, 256
    bound, count = certificate(p, n)
    print(f"p={p} n={n} squared norm <= {bound}")
    print(f"Singular four-sets <= {count} of {comb(n, 4)}")
    print(f"Checked {sum(map(obstruction, [41, 97, 257, 521]))} width/minority cases.")
