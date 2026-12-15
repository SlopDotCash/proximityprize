#!/usr/bin/env python3
"""Exact checks of mca-signed-hits.md. Requires Python 3.10+ with assertions."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations
from math import comb

assert __debug__


def rank(mat, p):
    mat = [row[:] for row in mat]
    k = 0
    if not mat:
        return 0
    for j in range(len(mat[0])):
        i = next((i for i in range(k, len(mat)) if mat[i][j] % p), None)
        if i is None:
            continue
        mat[k], mat[i] = mat[i], mat[k]
        v = pow(mat[k][j], -1, p)
        for i in range(k + 1, len(mat)):
            b = mat[i][j] * v % p
            mat[i] = [(a - b * c) % p for a, c in zip(mat[i], mat[k])]
        k += 1
    return k


def local(p):
    # Independent chart rank test. Start with monomials of degree r+j
    # Y^a V^(r+j-a), Y=T^s (V+T E) after harmless unit rescalings.
    # Multiply each by T^(u-s*a). Test if column j can be cancelled.
    cases = 0
    for s in range(1, 5):
        for r in range(1, 6):
            for j in range(5):
                for m in range(26):
                    q = min(r, m // (s + 1))
                    lower = max(0, m - r - s * j, (s * (m - s * j) + s) // (s + 1))
                    assert lower + s * j >= m - q
                    if j <= 1:
                        assert lower >= q
                    for v in range(lower + 1):
                        u = v + s * j
                        E = range(min(m - u, r + j + 1))
                        mat = [
                            [comb(a, l) % p for a in range(j, min(u // s, r + j) + 1)] for l in E
                        ]
                        possible = rank(mat, p) == rank([row[1:] for row in mat], p)
                        assert possible == (v == lower), (s, r, j, m, v, lower)
                        cases += 1
    return cases


def arithmetic():
    tested = 0
    for Q in range(1, 37):
        for D in range(Q):
            H = (Q - D + 1) // 2
            assert (2 * H + 1) * (Q + D + 1) > 2 * (H * D + (H + 1) * Q)
            for j in range(1, H + 1):
                b = j - 1
                v = H - j
                assert 2 * j - 1 + v <= Q - D
                for R in range(Q + 1):
                    for N in [max(2 * j, Q - v + 1), max(2 * j, Q - v + 2)]:
                        if b:
                            # Compare lower and upper bounds on L from (3),(4)
                            lo = N * b * (R - D)
                            hi = min(b * R, N * (R - D - 1) // 2)
                            assert lo > (2 * b + 1) * hi
                        elif 2 * R + 1 <= Q + D:
                            assert N * (Q + D + 1) > 2 * N * R + 2 * (Q - R)
                        tested += 1
    print("weighted inequalities", tested)


def sharp(p, n, t):
    # Check division by the monic row locator using its geometric sum.
    assert n % t == 0 and 2 * t <= n and (p - 1) % n == 0
    w = next(y for g in range(2, 100) if pow(y := pow(g, (p - 1) // n, p), n // 2, p) != 1)
    grid = [pow(w, i, p) for i in range(n)]
    assert len(set(grid)) == n
    e = t - 1
    A = n - e
    D = n - 2 * e - 1
    assert A - 1 > D and n + D == 2 * A - 1
    # P_z=-(X-z) sum_{l=1}^{n/t-1} X^{n-t(l+1)}z^{tl}.
    coeffs = []
    for z in grid:
        c = [0] * (D + 1)
        for l in range(1, n // t):
            a = n - t * (l + 1)
            c[a] = pow(z, t * l + 1, p)
            c[a + 1] = -pow(z, t * l, p) % p
        assert c[D]
        coeffs.append(c)
    misses = [0] * n
    for i, z in enumerate(grid):
        marked = []
        for k, x in enumerate(grid):
            y = sum(a * pow(x, j, p) for j, a in enumerate(coeffs[i])) % p
            L = pow(x, n - t, p) * (x - z) % p
            a = sum(pow(x, t - 1 - j, p) * pow(z, j, p) for j in range(t)) % p
            b = (1 - pow(x, n - t, p) * pow(z, t, p)) % p
            assert a * y % p == b == a * L % p
            if y != L:
                misses[k] += 1
                assert not a
            else:
                assert a
                marked.append(x)
        assert len(marked) == A
        # Obstruction on the full marked set, including equality in small k.
        matrix = [[pow(x, j, p) for j in range(D + 1)] + [-pow(x, n - t, p) % p] for x in marked]
        assert rank(matrix, p) == D + 2
    assert misses == [e] * n
    # Coefficient identities in X by more samples than their degrees,
    # and a square minor on the smaller graph for every subset at n <= 8.
    for x in range(n + 1):
        for z, c in zip(grid, coeffs):
            a = sum(pow(x, t - 1 - j, p) * pow(z, j, p) for j in range(t)) % p
            y = sum(u * pow(x, j, p) for j, u in enumerate(c)) % p
            b = 1 - pow(x, n - t, p) * pow(z, t, p)
            assert (a * y - b) % p == 0
            assert (a * (x - z) * pow(x, n - t, p) - b - pow(x, n, p) + 1) % p == 0
    if n <= 8:
        # A nonzero value at one X certifies nonvanishing over F_p(X).
        for ids in combinations(range(n), 2 * e + 1):
            m = [
                [pow(grid[i], j, p) for j in range(e + 1)]
                + [coeffs[i][0] * pow(grid[i], j, p) % p for j in range(e)]
                for i in ids
            ]
            assert rank(m, p) == 2 * e + 1
    print("sharp", p, n, t, "bad labels", n, "first failure at budget n-1", e)


if __name__ == "__main__":
    arithmetic()
    for p in (
        257,
        65537,
        52435875175126190479447740508185965837690552500527637822603658699938581184513,
    ):
        print("coefficient order checks", p, local(p))
        for n in (4, 8, 16, 32):
            for t in (2, 4, 8, 16):
                if 2 * t <= n:
                    sharp(p, n, t)
