#!/usr/bin/env python3
"""Exact character extension and counts of rational Paley offsets."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as Q
from math import gcd

from probe_paley_shift_multiplicities import require


def extension(v, n, c, a):
    # Extract from n its part supported on primes of v.
    n1 = n
    while (divisor := gcd(n1, v)) > 1:
        n1 //= divisor
    n0 = n//n1
    mod = v*n0
    require(n0 % v == 0 and gcd(n1, v) == 1, "principal units")
    coef = a*c*pow(n1, -1, v)
    log = {(1+n0*t) % mod: Q((coef*t) % v, v) for t in range(v)}
    require(len(log) == v, "injection")
    gens = [(1+n0) % mod]
    # Adjoin a unit x by choosing an r-th root of the character on x^r,
    # where r is its order in the quotient by the current subgroup.
    for x in range(mod):
        if gcd(x, mod) != 1 or x in log:
            continue
        gens.append(x)
        ys = [1]
        z = x
        while z not in log:
            ys.append(z)
            z = z*x % mod
        phase = log[z]/len(ys)
        old = len(log)
        log = {y*b % mod: (value+j*phase) % 1
               for j, y in enumerate(ys) for b, value in log.items()}
        require(len(log) == old*len(ys), "coset decomposition")
    for gen in gens:
        for x in log:
            require(log[x*gen % mod] == (log[x]+log[gen]) % 1, "multiplicativity")
    count = 0
    for k in range(c, mod+c, v):
        for h in range(-2, v+2):
            diff = log[(k+n*h) % mod]-log[k % mod]
            require(diff % 1 == Q((a*h) % v, v), "phase")
            count += 1
    return count


def centers(p, h, bound):
    v_max = bound//h
    require(2*v_max*bound < p, "injectivity range")
    fractions = {a*pow(v, -1, p) % p for v in range(1, v_max+1)
                 for a in range(-bound, bound+1) if gcd(a, v) == 1}
    found = set()
    old = set()
    for x in range(p):
        for v in range(1, v_max+1):
            y = x*v % p
            scale = max(min(y, p-y), v*h)
            if v*scale <= bound:
                old.add(x)
            if scale <= bound:
                found.add(x)
    require(found == fractions and old < found, "offset comparison")
    return len(old), len(found)


def main():
    cases = [
        (v, v*m, c, a)
        for v in range(1, 11) for m in range(1, 8)
        for c in range(v) if gcd(v, c) == 1 for a in (-2, 1)
    ]
    tests = sum(extension(*params) for params in cases)
    ranges = [centers(65537, h, h*h//2) for h in (8, 16, 32)]
    print(f"{len(cases)} characters, {tests} phase checks, offset counts {ranges}")


if __name__ == "__main__":
    main()
