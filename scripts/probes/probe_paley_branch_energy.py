#!/usr/bin/env python3
"""Check the joint trace and prescribed energy inequalities by exact arithmetic."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations, product
from math import prod
from random import Random

from probe_paley_integral_rs import matrix
from probe_paley_shift_multiplicities import require


def check(C, sites, signs):
    p = len(C) - 1
    k = len(sites)
    rows = [tuple(row[u] for u in sites) for row in C]
    B = [row for row in rows if 0 in row]
    outside = [row for row in rows if 0 not in row]
    trace = sum(map(prod, outside))
    require(len(B) == k, ("poles", p, sites))
    require(trace**2 <= (k-2)**2 * (p+1-k), ("trace", p, sites))
    sharp = int(trace**2 == (k-2)**2 * (p+1-k))
    gap = (k-2)**2 * (p+1-k) - trace**2
    tests = checks = strong = 0
    for sign in signs:
        def values(part):
            return [sum(a*b for a, b in zip(row, sign)) for row in part]
        energy = sum(x*x for x in values(B))
        excess = energy - k*(k-1)
        require(k*gap >= (k-3)*(k-2)*excess,
                ("joint", p, sites, sign, trace, energy))
        strong += int(excess > 0 and trace != 0 and k > 4)
        tests += 1
        if p <= 13 or tests == 1:
            ys = values(outside)
            for m in range(1, min(p, p-k+2)+1, 2):
                r = (m+1)//2
                sigma = (-1)**(r+k//2)*prod(sign)
                tails = sum(max(0, y*y - (m + (-1)**(r+y//2))**2) for y in ys)
                require(energy + tails + 2*m*sigma*trace <= (k-2)*(p+m*m)+k,
                        ("tail", p, sites, sign, m, trace, energy))
                checks += 1
    return tests, checks, sharp, strong


def equality():
    C = matrix(17)
    sites = [17, 0, 1, 2, 5, 14]
    R = [[C[(-i) % 17 if i != 17 else 17][j] for j in sites] for i in sites]
    T = sum(prod(row[u] for u in sites) for row in C)
    energy = max(sum(sum(w*a for w, a in zip(sign, row))**2 for row in R)
                 for sign in product((-1, 1), repeat=6))
    require(T == 12 and energy == 54, ("sharp joint", T, energy))
    require(T*T + 2*(energy-30) == 16*12, "equality")


def main():
    equality()
    rng = Random(97)
    totals = [0]*4
    sets = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 59, 97):
        C = matrix(p)
        sizes = range(4, p+2, 2) if p <= 31 else (4, 6, 10, 16, p-1, p+1)
        for k in sizes:
            # Projective transformations put three roots at infinity, zero and one.
            if p <= 13:
                groups = [(p, 0, 1, *tail) for tail in combinations(range(2, p), k-3)]
            else:
                groups = [rng.sample(range(p+1), k) for _ in range(8)]
            for sites in groups:
                if p <= 13:
                    signs = ((1, *s) for s in product((-1, 1), repeat=k-1))
                else:
                    signs = [tuple(rng.choice((-1, 1)) for _ in sites) for _ in range(16)]
                result = check(C, sites, signs)
                totals = [a+b for a, b in zip(totals, result)]
                sets += 1
    require(totals[2] and totals[3], "missing sharp or positive-excess examples")
    print(f"{sets} site sets, {totals[0]} signings, {totals[1]} tail inequalities, "
          f"{totals[2]} sharp trace bounds, {totals[3]} positive-excess nonzero traces")


if __name__ == "__main__":
    main()
