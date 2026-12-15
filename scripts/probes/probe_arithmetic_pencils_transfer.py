#!/usr/bin/env python3
"""Exact certificates for arithmetic-pencils-transfer.md. No large search or floats."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import product
from math import comb

N, D, L, R = 2**30, 2**28 - 2, 128, 127
P = (365375409332725729550921208179070755120141565953,
     730750818665451459101842416358141509841924915201)
M = N // L
DEG = R * (R + 1) // 2
Q = [3**k for k in (11, 11, 10, 9, 9, 8, 7)]
HEIGHT = (8, 8, 3, 1, 1, 1, 1)
# (Interval, initial row) before periodic repetition, one slot per allowed copy.
SLOTS = (
    [(0, r) for r in (22, 54, 86, 118)],
    [(1, r) for r in range(0, 64, 8)],
    [(0, 6), (0, 9), (2, 4), (2, 12), (2, 20), (2, 28)],
    [(0, r) for r in range(6)],
    [(2, r) for r in range(4)],
    [(3, r) for r in range(4)],
    [(4, 0), (4, 1), (5, 0), (5, 1)],
)


def check(ok):
    if not ok:
        raise ArithmeticError("certificate failed")


def check_fields():
    check((P[0] * P[1])**2 < 2**635)
    for p in (*P, P[0] * P[1]):
        k = next(i for i in range(14) if 6 * comb(D, i) >= p)
        check(k == (13 if p == P[0] * P[1] else 6))
    # Use the repository's named primes. Verify splitting and the seed directly.
    for p in P:
        check((p - 1) % N == 0)
        g = next(pow(a, (p - 1) // N, p) for a in range(2, 100)
                 if pow(a, (p - 1) // 2, p) == p - 1)
        z = pow(g, N // 8, p)
        pairs = [(1, z), (z**2, z**6), (z**3, z**4)]
        products = [a * b % p for a, b in pairs]
        check(products == [z, 1, pow(z, 7, p)] and len(set(products)) == 3)
        w = [z - 1, 1 - z**2, z**2 - z]
        for row in ([1]*3, [a+b for a, b in pairs], products):
            check(sum(u*v for u, v in zip(w, row)) % p == 0)
        for sign in (1, -1):
            check(len({(pow(a, sign, p)+pow(b, sign, p)) % p for a, b in pairs}) == 3)
    print("Seed verified in both fields. Rational-only cutoffs 5, 5, 12.")


def check_count_and_packing():
    # [3*(2/3)^(3/4)/(1+2/3+4/9)]^1000 > 2^68
    check((8 * 3**9)**250 > 2**68 * 19**1000)
    check(len(Q) == len(HEIGHT) == len(SLOTS) == R.bit_length() and R < L)
    occupied, widths = set(), [0]*6
    span = 0
    for j, (q, h) in enumerate(zip(Q, HEIGHT)):
        s = 2**j
        m = 8*q - 1
        check(4*(2*m + 2*q - 2) < 9*m)
        check(68*m > 1000*(635*(R//s) + 32))
        width = (3*m + h - 1)//h
        span += s*((h-1)*M + width-1)
        for lane, start in SLOTS[j]:
            check(0 <= lane < len(widths) and 0 <= start)
            widths[lane] = max(widths[lane], width + DEG)
            for row in range(start, start + h):
                check(row < L//s)
                for shift in range(s):
                    key = lane, row + shift*(L//s)
                    check(key not in occupied)
                    occupied.add(key)
    check(span == 266488520 < N//4 and sum(widths) == 1846472 < M//4)
    check(M - 1 - sum(widths) >= 3*(D//L))
    print(f"Widths {widths}, total {sum(widths)}, span {span}, grid degree {DEG}")


def check_sizes():
    # Each set contains all attainable residues for ONE prefix of the k's.
    # Equal sets have identical extensions. Never union across different k's.
    modulus = 2*L
    family = {frozenset({0})}
    counts = []
    upper = 2
    for j, q in enumerate(Q):
        cap = len(SLOTS[j])
        upper += 7 * (2**j) * q * cap
        following = set()
        for k in range(1, 8):
            shifts = {(2**j)*q*k*c % modulus for c in range(1, cap+1)}
            for residues in family:
                following.add(frozenset((a+b) % modulus for a in residues for b in shifts))
        family = following
        counts.append(len(family))
    target = (D-2) % modulus
    check(counts == [7, 49, 331, 601, 241, 11, 11])
    check(all(target in residues for residues in family))
    check(upper == 59950046 and 3*upper < D)
    print(f"Sumset counts {counts}, common target {target} modulo {modulus}")
    print(f"All {7**len(Q)} size patterns, unpadded size at most {upper}")
    print(f"{2*R+2} rows, {2*R} nonlifting levels, {comb(2*R+2, 3)} vanishing modular minors")


def check_precision():
    power, candidates = 100000, 64000000
    # One parity bit and two moments per prime, using the bound in check_fields.
    bits = 1 + 635*power
    check(bits < candidates < N//8)
    columns = N//2
    seed = {i*(N//8) % columns for i in (0, 1, 2, 6, 3, 4)}
    check(seed == {0, N//8, N//4, 3*N//8})
    check({(N//4 - b) % columns for b in seed} == seed)
    # Fixed columns solve 2b = N/4 modulo N/2. Both are excluded.
    check({N//8, N//8 + columns//2} <= seed)
    available = (columns - len(seed))//2
    h, remainder = divmod(D-2, 4)
    check(remainder == 0 and 3*h <= available)
    # Padding and rank bounds are tightest at the largest possible even t.
    check(candidates % 2 == 0 and candidates//2 <= h)
    check(D-2 > 2*(2 + 2*candidates))
    print(f"Separate r=1 at both ideal powers {power}, colors < 2^{bits}, {candidates} pairs")
    print(f"Groups used {3*h} of {available}, rank test {D-2} > {2*(2+2*candidates)}")


def check_filter():
    # At distance t, the elementary-symmetric filter is C(t-1,q-1) for t>0.
    for q in (1, 3, 9, 27):
        for t in range(8*q):
            value = sum((-1)**i * comb(t, i) for i in range(q))
            check(value % 3 == int(t % q == 0))
    for x, y, z in product(range(3), repeat=3):
        check((1-(x+y+z)**2) % 3 == int(len({x, y, z}) != 2))


if __name__ == "__main__":
    check_fields()
    check_filter()
    check_precision()
    check_count_and_packing()
    check_sizes()
