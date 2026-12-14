#!/usr/bin/env python3
"""Check progression blocks and the primitive displacement argument exactly."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter, defaultdict
from itertools import product
from math import gcd

from probe_paley_shift_multiplicities import require


def character(x, p):
    a = pow(x, (p-1)//2, p)
    return -1 if a == p-1 else a


def check_blocks(p, v, a, b, c, m, n):
    t = v*a*b
    width = 2*v*max(a*m, b*n)
    size = max(abs(c), v*a*m, v*b*n)
    h = min((m+b-1)//b, (n+a-1)//a)
    require(v*size < m*n and t % p != 0, "nontrivial regime")
    require(t*h <= width and 2*v*m*n <= width*h <= 4*v*m*n, "lengths")
    require(max(width, abs(c)) <= width*h, "approximation scale")

    # Coefficients of the common symbols after an integer cutoff. A block
    # multiplies its symbol by z^(-base), where z = e(theta / t).
    symbols = defaultdict(dict)
    for k in range(c-width, c+width+1):
        symbols[k % t][k] = character(k, p)
    used = set()
    direct = 0
    constant = 0
    entries = 0
    for r, s in product(range(b), range(a)):
        base = c+v*a*r-v*b*s
        require(base % t not in used, "residue collision")
        used.add(base % t)
        kernel = {(k-base)//t: value for k, value in symbols[base % t].items()}
        left = {i: (i+r) % 7-3 for i in range((m-r+b-1)//b)}
        right = {j: (2*j-s) % 9-4 for j in range((n-s+a-1)//a)}
        # Integrating in the common frequency selects exponent zero.
        exponents = Counter()
        for i, j in product(left, right):
            x = c+v*a*(r+b*i)-v*b*(s+a*j)
            require(x == base+t*(i-j), "common step")
            require(kernel[i-j] == character(x, p), "symbol coefficient")
            direct += left[i]*right[j]*character(x, p)
            exponents[j-i] += left[i]*right[j]
            entries += 1
        constant += sum(value*exponents[-k] for k, value in kernel.items())
    require(entries == m*n and direct == constant, "convolution")
    return len(used), entries


def check_slope(p, m, n, slope):
    fibers = defaultdict(list)
    for i, j in product(range(m), range(n)):
        fibers[(i-slope*j) % p].append((i, j))
    line = max(fibers.values(), key=len)
    d = len(line)-1
    require(len(fibers)*(d+1) >= m*n, "size budget")
    if not d:
        return 0
    x, y = line[0]
    dx, dy = line[1][0]-x, line[1][1]-y
    g = gcd(dx, dy)
    b, a = dx//g, dy//g
    require(b > 0 and a and (b-slope*a) % p == 0, "primitive slope")
    for i, j in line:
        require(a*(i-x) == b*(j-y), "collinearity")
    require(d*max(abs(a)*m, b*n) < m*n, "short steps")
    return 1


def main():
    blocks = entries = samples = slopes = repeated = 0
    for p in (37, 47, 67):
        for v, a, b in product((1, 2), range(1, 6), range(1, 6)):
            if gcd(a, b) != 1:
                continue
            for m, n in [(5, 7), (17, 9), (6, 24), (25, 27)]:
                for c in (-p//2+1, -3, 0, 4, p//2):
                    if v*max(abs(c), v*a*m, v*b*n) < m*n:
                        count, cells = check_blocks(p, v, a, b, c, m, n)
                        blocks += count
                        entries += cells
                        samples += 1
        for m, n in product(range(2, p), repeat=2):
            if 2*m*n >= p:
                continue
            for slope in range(1, p):
                repeated += check_slope(p, m, n, slope)
                slopes += 1
    print(f"{samples} cases, {blocks} blocks, {entries} entries, "
          f"{slopes} slopes, {repeated} repeated fibers")


if __name__ == "__main__":
    main()
