#!/usr/bin/env python3
"""Exact certificates for arithmetic-pencils-transfer.md. No large search or floats."""

from itertools import product
from math import comb

N, D, L, R = 2**30, 2**28 - 2, 128, 95
P = (365375409332725729550921208179070755120141565953,
     730750818665451459101842416358141509841924915201)
M = N // L
DEG = R * (R + 1) // 2
Q = [3**k for k in (11, 10, 10, 9, 8, 8, 7)]
HEIGHT = (8, 4, 2, 1, 1, 1, 1)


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


def slots(j, c):
    """Lane and initial row of copy c at scale 2^j, before periodic repetition."""
    if j == 0:
        return 0, 32 + 64*(c//4) + 8*(c % 4)
    if j == 1:
        return 0, 4*c
    if j == 2:
        return 1, 8 + 16*(c//4) + 2*(c % 4)
    if j == 3:
        return 1, c
    count = L >> j
    return 1 + 2**(j-4) + c//count, c % count


def check_count_and_packing():
    # [3*(2/3)^(3/4)/(1+2/3+4/9)]^1000 > 2^68
    check((8 * 3**9)**250 > 2**68 * 19**1000)
    occupied, widths = set(), [0]*9
    span = 0
    for j, (q, h) in enumerate(zip(Q, HEIGHT)):
        s = 2**j
        m = 8*q - 1
        check(4*(2*m + 2*q - 2) < 9*m)
        check(68*m > 1000*(635*(R//s) + 32))
        width = (3*m + h - 1)//h
        span += s*((h-1)*M + width-1)
        for c in range(8):
            lane, start = slots(j, c)
            widths[lane] = max(widths[lane], width + DEG)
            for row in range(start, start + h):
                check(row < L//s)
                for shift in range(s):
                    key = lane, row + shift*(L//s)
                    check(key not in occupied)
                    occupied.add(key)
    check(span < N//4 and sum(widths) < M//4)
    check(M - 1 - sum(widths) >= 3*(D//L))
    print(f"Widths {widths}, total {sum(widths)}, span {span}, grid degree {DEG}")


def check_sizes():
    # The least admissible copy count depends only on the residue modulo
    # 512. For every reachable residue keep the largest size and path count.
    states = {2: (2, 1)}
    for j, q in enumerate(Q):
        following = {}
        for used, paths in states.values():
            for k in range(1, 8):
                step = (2**j)*q*k
                copies = next(c for c in range(1, 9)
                              if (D-used-c*step) % (8 << j) == 0)
                total = used + copies*step
                residue = total % 512
                old, count = following.get(residue, (0, 0))
                following[residue] = max(old, total), paths+count
        states = following
    check(set(states) == {D % 512})
    largest, paths = states[D % 512]
    check(paths == 7**len(Q) and 3*largest < D and (D-largest) % (2*L) == 0)
    print(f"All {7**len(Q)} size patterns, maximum unpadded size {largest}")
    print(f"{2*R} nonlifting levels, {comb(2*R+2, 3)} vanishing modular minors")


def check_precision():
    q, power = 3**13, 1365
    m = 8*q - 1
    check(68*m > 1000*(32 + 635*power))
    width = 3*m + 1
    check(2*width < N//4 and 3*m < N//4)
    check(N//2 - 1 - 2*width >= 3*(D//2))
    for k in range(1, 8):
        used = 2 + next(c*k*q for c in range(1, 5) if (D-2-c*k*q) % 4 == 0)
        check(3*used < D and (D-used) % 4 == 0)
    print(f"Separate two-level test at both prime ideal powers {power}, width {2*width}")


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
