#!/usr/bin/env python3
"""Swarm 2026-12-16, lane 24: job list for s16_l24_light_mitm (light ternary accidents).

For each (n, z) the primes p = 1 mod n are the three smallest above 2^L for every integer L in
a range chosen so that the expected number of ternary elements of weight <= wmax in A_z runs
from about 2^12 down to about 2^-12.  Prints one job per line: n p z wmax.
"""
def is_prime(m):
    if m < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if m % q == 0: return m == q
    d, s = m - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, m)
        if x in (1, m - 1): continue
        for _ in range(s - 1):
            x = x * x % m
            if x == m - 1: break
        else: return False
    return True

def primes_above(n, L, k):
    out, m = [], ((2 ** L) // n + 1) * n + 1
    while len(out) < k:
        if is_prime(m): out.append(m)
        m += n
    return out

PLAN = {128: (9, {2: range(16, 29), 3: range(10, 20), 4: range(8, 15), 5: range(8, 13), 6: range(8, 11)}),
        256: (8, {2: range(18, 31), 3: range(12, 21), 4: range(9, 16), 5: range(9, 13)})}
seen = set()
for n, (wmax, zs) in PLAN.items():
    for z, Ls in zs.items():
        for L in Ls:
            for p in primes_above(n, L, 3):
                if (n, p, z) not in seen:
                    seen.add((n, p, z)); print(n, p, z, wmax)
