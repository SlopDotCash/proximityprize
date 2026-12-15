#!/usr/bin/env python3
"""Checks for mca-surface-rows.md. Python 3.10+, standard library."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd, isqrt, prod

assert __debug__


def height():
    def direct(h, e):
        return sum(h + 1 - c for c in range(e + 1)), sum(c * (h + 1 - c) for c in range(e + 1))

    total = 0
    for d in range(2, 140):
        for j in {d, d + 1, d + 3, 2 * d, 4 * d, 65536, 10**40}:
            e = 2 * d
            h = max(j + 2, 3 * j - 4) if d == 2 else 4 * j - 2 * d
            assert h >= e and h - j >= e - d
            b = (d - 1) * (2 * j - d)
            assert d * h + (j - d) * e <= 5 * b
            _, W = direct(h, e)
            Np, Wp = direct(h - j, e - d)
            z = 5 * d * Np - 2 * (W - Wp)
            if d == 2:
                assert z == 2 * (8 * h - 18 * j + 18)
            else:
                assert 6 * z == d * ((12 * d + 60) * j - 11 * d * d - 33 * d + 26)
            assert z > 0
            total += 1
    print("height checks", total)


def connected(n, edges):
    seen = {0}
    for _ in range(n):
        for x, y in edges:
            if x in seen or y in seen:
                seen.update((x, y))
    return len(seen) == n


def jumps():
    # Connected blocks of residual components. The number of contacts
    # with C can be lower than the local intersection multiplicity.
    tested = 0
    for n in range(1, 5):
        pairs = list(combinations(range(n), 2))
        for mask in product((0, 1), repeat=len(pairs)):
            edges = [p for p, bit in zip(pairs, mask, strict=True) if bit]
            if not connected(n, edges):
                continue
            for weights in product((1, 2, 3), repeat=n):
                incident = [0] * n
                for i, j in edges:
                    incident[i] += weights[j]
                    incident[j] += weights[i]
                for mult in product(range(4), repeat=n):
                    if not sum(mult):
                        continue
                    square = links = 0
                    for i, m in enumerate(weights):
                        a = mult[i] + incident[i]
                        if a % m:
                            break
                        square += a // m
                        links += mult[i] if m == 1 else min(1, mult[i])
                    else:
                        assert square >= links + len(edges)
                        tested += 1
    print("integral blocks", tested)


def layers():
    total = 0
    for N, J in product(range(1, 6), range(1, 9)):
        for drops in product(range(1, J + 1), repeat=N):
            # Give the largest possible number of rows cost below t
            # simultaneously at all t. Exclude this possibility for 8J+1.
            h = sum(drops)
            free = [2 * (J - max(drops[t:])) for t in range(N)]
            if free[0]:
                continue
            rows = 8 * J + 1
            cost = sum(rows - x for x in free)
            assert N * rows + 2 * h <= cost + 2 * N * J and cost > 8 * h
            total += 1
    print("filtration tests", total)


def ranks():
    p = 52435875175126190479447740508185965837690552500527637822603658699938581184513
    B = p >> 128
    n = 2**30
    for den, A in zip((2, 4, 8, 16), (553650580, 281018368, 146800640, 73400320), strict=True):
        D = n // den - 1
        for m in (3, 100, 10**6, 2**59):
            K = max(10 * (m - 1), Fraction(n, A - D))
            rem = B - m * (n - A + 1)
            level = int(rem / K)
            scale = 10 ** (len(str(level)) - 2)
            J = level // scale * scale
            assert p > 4 * m * (m - 1) * D and J * K <= rem < (J + scale) * K
            print("rank", den, A, m, J // scale, len(str(scale)) - 1)
    degree = (1 + isqrt(1 + 4 * (B // 5))) // 2
    assert degree == 5551489667142660843 and p > 4 * degree**2 * n
    assert 5 * (degree - 1) >= n
    assert 5 * degree * (degree - 1) <= B < 5 * degree * (degree + 1)
    print("no value cap", degree)
    # A converse obstruction from ANY M bad scalar labels, including the
    # four established failures. Use the smallest budget in this range.
    M = B + 1
    m = 2**59
    J = (M + m * (m + 1) // 2) // (m + 1)
    assert J >= m and p > J and (m + 1) * (J + 1) - m * (m + 1) // 2 > M
    assert (m + 1) * J - m * (m + 1) // 2 <= M
    assert 1000 * M > 998 * m * J and 998 * m > 1000 * n
    assert 10 * (2**55 - 1) * J < M and p > 4 * m * (m - 1) * n
    print("failure converse", m, J, M // J)


def masks():
    # An explicit instance of distinct labels over the Goldilocks prime.
    n, k, m, r = 512, 256, 21, 10
    p = 2**64 - 2**32 + 1
    primes = [2, 3, 5, 17, 257, 65537]
    assert prod(primes) * 2**31 == p - 1 and pow(7, p - 1, p) == 1
    for q in primes:
        assert all(q % i for i in range(2, isqrt(q) + 1))
        assert gcd(p, pow(7, (p - 1) // q, p) - 1) == 1
    w = pow(7, (p - 1) // n, p)
    grid = [pow(w, i, p) for i in range(n)]
    assert len(set(grid)) == n and pow(w, n, p) == 1
    fixed = prod(1 - x for x in grid[m + 1 : m + 1 + k - r]) % p
    labels = {(1 - fixed * prod(1 - x for x in T)) % p for T in combinations(grid[1 : m + 1], r)}
    assert len(labels) == comb(m, r) == 352716
    assert sum(range(m - r + 1, m + 1)) < n // 2
    print("distinct labels", len(labels))
    for n in (2**14, 2**16, 2**18):
        m = isqrt(n) // 2
        L = comb(m, m // 2)
        e = n * n
        J = (L + e * (e + 1) // 2) // (e + 1)
        assert J >= e and (e + 1) * (J + 1 - e // 2) > L >= (e + 1) * (J - e // 2)
        assert 10 * L > 9 * e * J and e > 2 * n
        print("growing gap price", n, e, J, L // J)


if __name__ == "__main__":
    height()
    ranks()
    masks()
    layers()
    jumps()
