#!/usr/bin/env python3
"""Exact elementary checks for mca-plane-population.md. Python 3.10+, no external packages."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from itertools import product
from math import comb


def caps(h, b):
    return [(z, t) for t in range(b + 1) for z in range(h + 1 - t)]


def weights(h, b):
    return (b + 1) * (2 * h + 2 - b) // 2, (h + 1) * comb(b + 1, 2) - b * (b + 1) * (2 * b + 1) // 6


def tests():
    for h in range(27):
        for b in range(h + 1):
            s = caps(h, b)
            assert weights(h, b) == (len(s), sum(t for z, t in s))
    count = 0
    for D, j in product([1, 2, 3, 4, 8, 29, 1024, 2**29 - 1], range(2, 101)):
        for d in range(1, j + 1):
            H = j + 2 * D * (j - 1)
            B = d + 2 * D * (d - 1)
            _r, w = weights(H, B)
            s, v = weights(H - j, B - d)
            moving = H * d + B * (j - d)
            assert moving == d * (2 * j - d) + 2 * D * (2 * j * d - d * d - j)
            assert moving <= j * H and moving >= d * (2 * j - d)
            assert (
                w - v
                == d * s
                + (j - d) * (B - d + 1) * (d + B) // 2
                + (H + 1) * comb(d, 2)
                - (d - 1) * d * (2 * d - 1) // 6
            )
            assert w - v < 3 * d * s
            if d == 2:
                h = 3 * j - 4
                assert h * d + 2 * (j - d) < 8 * (j - 1)
                assert weights(h, 2)[1] == 9 * j - 14
                assert 2 * (9 * j - 14) < 9 * (2 * j - 3)
            count += 1
    print("cap and height checks", count)


def prod(a, b):
    return {
        k: (a.get(k, 0) + b.get(k, 0)) % p
        for k in set(a) | set(b)
        if (a.get(k, 0) + b.get(k, 0)) % p
    }


def scale(a, t):
    return {k: t * v % p for k, v in a.items() if t * v % p}


def mul(a, b):
    c = {}
    for i, u in a.items():
        for j, v in b.items():
            k = tuple(x + y for x, y in zip(i, j))
            c[k] = (c.get(k, 0) + u * v) % p
    return scale(c, 1)


def diff(a, i):
    return {k[:i] + (k[i] - 1,) + k[i + 1 :]: v * k[i] % p for k, v in a.items() if k[i] % p}


def val(a, x, z, y):
    return sum(v * pow(x, i, p) * pow(z, j, p) * pow(y, k, p) for (i, j, k), v in a.items()) % p


def jet(c, D):
    P = diff(c, 2)
    R = scale(diff(c, 0), -1)

    def delta(a):
        return prod(mul(P, diff(a, 0)), mul(R, diff(a, 2)))

    n = R
    for m in range(1, D + 1):
        n = prod(mul(P, delta(n)), scale(mul(n, delta(P)), 1 - 2 * m))
    return n


def rank(a):
    m = 0
    for j in range(len(a[0])):
        for i in range(m, len(a)):
            if a[i][j] % p:
                break
        else:
            continue
        a[i], a[m] = a[m], a[i]
        for i in range(m + 1, len(a)):
            r = a[i][j] * pow(a[m][j], -1, p) % p
            a[i] = [(x - y * r) % p for x, y in zip(a[i], a[m])]
        m += 1
    return m


def examples():
    # Y^2-Z^2*(X+1+Z) on the polar section (0,0), and one ordinary point.
    c = {(0, 0, 2): 1, (1, 2, 0): -1, (0, 2, 0): -1, (0, 3, 0): -1}
    for D in range(1, 5):
        n = jet(c, D)
        assert max(z + y for x, z, y in n) <= 3 + 4 * D
        assert max(y for x, z, y in n) <= 2 + 2 * D
        assert not val(n, 1, 0, 0)
        # Check at Z=1, X=2, Y=2 against derivatives of sqrt(X+2).
        assert val(c, 2, 1, 2) == 0
        t = 2
        for m in range(D + 1):
            t = t * (1 - 2 * m) * pow(8, -1, p) % p
        assert val(n, 2, 1, 2) == t * pow(4, 2 * D + 1, p) % p != 0
    # Y=XZ+t(t^2-1), Z=t^2.  A cusp-like double fiber at Z=1.
    c = {(0, 0, 2): 1, (1, 1, 1): -2, (2, 2, 0): 1, (0, 3, 0): -1, (0, 2, 0): 2, (0, 1, 0): -1}
    n = jet(c, 1)
    M = 32
    rows = [(t * t % p, t * (t * t - 1) % p) for t in range(1, M + 1)]
    assert len({z for z, b in rows}) == M
    assert not val(diff(c, 2), 4, 1, 4)
    for x in range(7):
        mat = []
        for z, b in rows:
            y = (x * z + b) % p
            assert not val(c, x, z, y) and not val(n, x, z, y)
            mat.append([pow(z, i, p) * pow(y, j, p) % p for i, j in caps(3, 2)])
        assert rank(mat) == len(caps(3, 2)) - 1
    # Actual MCA supports. Each three-site set hits with direction X^2.
    grid = [
        ((x * z + b - z * x * x) % p, x * x % p)
        for i, (z, b) in enumerate(rows)
        for x in range(3 * i, 3 * i + 3)
    ]
    for i, (z, b) in enumerate(rows):
        for x in range(3 * i, 3 * i + 3):
            u, v = grid[x]
            assert (x * z + b - u - v * z) % p == 0
        assert rank([[1, x, grid[x][1]] for x in range(3 * i, 3 * i + 3)]) == 3
    # Frobenius obstruction to using derivatives without a height condition.
    assert not jet({(0, 0, 2): 1, (0, 0, 0): -1, (p, 1, 0): -1}, 1)
    # G=(X^2+Z)^2+Z(Z-1) has squares at Z=0,1. Rank of the two binary
    # cubic partials' Sylvester matrix drops there by at least h/2.
    for z in range(8):
        u = [4, 0, 4 * z, 0]
        v = [0, 4 * z, 0, 4 * z * (2 * z - 1)]
        a = [[0] * i + w + [0] * (2 - i) for w in [u, v] for i in range(3)]
        assert 6 - rank(a) == (3 if z == 0 else 2 if z == 1 else 0)
    print("jet, polar, rank, nonjoint, Frobenius and discriminant checks", p)


def budgets():
    n = 2**30
    q = 52435875175126190479447740508185965837690552500527637822603658699938581184513
    budget = q // 2**128
    for den, A in zip((2, 4, 8, 16), (553650580, 281018368, 146800640, 73400320)):
        D = n // den - 1

        def bill(j, A=A, D=D):
            return max(j * (n - A + 1), j * j + 2 * D * j * (j - 1))

        lo, hi = 0, budget + 1
        while hi > lo + 1:
            mid = (lo + hi) // 2
            if bill(mid) > budget:
                hi = mid
            else:
                lo = mid
        assert 3 * D * hi < q and bill(lo) <= budget < bill(hi)
        K = max(Fraction(n + 2 * A, A - D) + 1, 8)
        h = int((budget - 2 * (n - A + 1)) / K)
        assert 2 * (n - A + 1) + h * K <= budget
        print("rate 1/", den, "minimum total degree", hi, "quadratic-cap rank through", h, "K", K)


if __name__ == "__main__":
    assert __debug__
    tests()
    for p in [101, 1009, 2147483647, 2**127 - 1]:
        examples()
    budgets()
