#!/usr/bin/env python3
"""Exact checks for mca-constant-cover.md. Run with Python 3.10+ and assertions enabled."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from itertools import combinations
from math import ceil, isqrt

assert __debug__


def budget(d, N=None):
    if d == 2:
        return F(4)
    r = d - 1
    N = N or 8 * r
    return 1 + F(N + 1, N) * (4 * r + F(d, 2 * r) * sum(F(1, i + 1) for i in range(1, N + 1)))


def counts(h, e):
    # Enumerate levels of the clipped triangle without the closed sum formula.
    return sum(h + 1 - i for i in range(e + 1)), sum(i * (h + 1 - i) for i in range(e + 1))


def cut_checks():
    tests = twists = 0
    for d in range(2, 45):
        r = d - 1
        c = budget(d)
        for j in sorted({d, d + 1, d + 2, 2 * d, 4 * d, 100 * d, 10**8}):
            b = r * (2 * j - d)
            assert c * b < (6 * d * d - 10 * d + 5) * (2 * j - d)
            h, e = 9 * j - 5 * d, 4 * d
            _, w = counts(h, e)
            m, v = counts(h - j, e - d)
            assert 6 * (3 * d * m - 2 * (w - v)) == d * (72 * j + 7 * d * d - 33 * d + 14) > 0
            assert d * h + (j - d) * e == 13 * d * j - 9 * d * d
            if d == 2:
                h, e = max(4, 6 * j - 9), 4
                _, w = counts(h, e)
                m, v = counts(h - j, e - d)
                assert 3 * m - w + v == 2 * (h - 6 * j + 9) >= 0
                assert d * h + (j - d) * e == max(8 * j - 8, 16 * j - 26)
            assert h >= e and h - j >= e - d and d * h + (j - d) * e >= d * (2 * j - d)
            tests += 1
            if j in {d, 2 * d, 10**8}:
                for H in {r, 2 * r, 5 * r + 1, 10**10}:
                    for J in {0, 1, b // 2}:
                        t = ceil(F(2 * H, 3 * r))
                        ell = 2 * J // r
                        assert (H - r * (t - 1)) * (ell + 1) > (t - 1) * J
                        for B in {0, J, 2 * J}:
                            assert b - B + 2 * J + d * ell + (4 * H - 2) * B // t <= (
                                6 * d * d - 10 * d + 5
                            ) * (2 * j - d)
                        # Test a range of twists, including those used for the rank table.
                        for i in range(1, max(512, 8 * r) + 1):
                            t = (i * H + (i + 1) * r - 1) // ((i + 1) * r)
                            ell = i * J // r
                            assert (H - r * (t - 1)) * (ell + 1) > (t - 1) * J
                            assert d * t <= 2 * H
                            twists += 1
        if d <= 7:
            print(
                "d",
                d,
                "j=d cutoff",
                max(8 if d == 2 else 4 * d * d, int(c * r * d)),
                "old",
                max(13 * d * d, (6 * d * d - 10 * d + 5) * d),
            )
    print("clip checks", tests, "functional parameters", twists)


def primitive(p, n):
    assert all(p % i for i in range(2, isqrt(p) + 1)) and (p - 1) % n == 0
    for g in range(2, p):
        a = pow(g, (p - 1) // n, p)
        if all(pow(a, n // i, p) != 1 for i in range(2, n + 1) if n % i == 0):
            return a
    raise AssertionError


def det(M, p):
    A = [row[:] for row in M]
    n = len(A)
    res = 1
    for j in range(n):
        k = next((k for k in range(j, n) if A[k][j] % p), None)
        if k is None:
            return 0
        if k != j:
            res = -res
            A[k], A[j] = A[j], A[k]
        res = res * A[j][j] % p
        for i in range(j + 1, n):
            z = A[i][j] * pow(A[j][j], -1, p) % p
            for k in range(j, n):
                A[i][k] = (A[i][k] - z * A[j][k]) % p
    return res


def pairing():
    p = 2521
    cases = 0
    for d in range(3, 11):
        w = primitive(p, d)
        for a in [1, 2, 4]:
            for x in [1, 2, 7, 99]:
                r = pow(x, a, p)
                ys = [r * pow(w, i, p) % p for i in range(d)]
                # In y^d=x^(ad)-z, lambda is top coefficient times
                # multiplier 1 or y-r. For z=0 compute actual sheet images.
                for z in [0, 1, 3, 11]:

                    def top(i, r=r, d=d, z=z):
                        return pow((r**d - z) % p, i // d, p) if i % d == d - 1 else 0

                    def form(i, which, top=top, r=r):
                        return (top(i + 1) - r * top(i)) % p if which else top(i)

                    vals = [
                        det([[form(i + j, k) for i in range(d)] for j in range(d)], p)
                        for k in [0, 1]
                    ]
                    assert vals[0] and vals[1] == vals[0] * (-1) ** d * z % p
                    if z == 0:
                        for y in ys:
                            e = [pow(d * pow(y, i, p), -1, p) for i in range(d)]
                            assert [sum(e[i] * pow(h, i, p) for i in range(d)) % p for h in ys] == [
                                int(y == h) for h in ys
                            ]
                            images = [sum(e[i] * form(i, k) for i in range(d)) % p for k in [0, 1]]
                            assert (
                                images[0] == pow(d * pow(y, d - 1, p), -1, p)
                                and images[1] == images[0] * (y - r) % p
                            )
                    cases += 1
    print("pairing checks incl. exceptional determinants", cases)


def prod(seq, p):
    r = 1
    for h in seq:
        r = (r * h) % p
    return r


def family(m, q, p):
    # Check by evaluations on more points than the degree of the equations.
    k = m * q
    D = k - 1
    n = 4 * k
    w = primitive(p, 3 * n)
    assert p > 4 * D
    grid = [pow(w, 3 * i, p) for i in range(n)]
    T = [pow(w, 3 * q * i, p) for i in range(1, m + 1)]
    extra = [-pow(w, n * i, p) % p for i in range(3)]
    labels = T + extra
    assert len({t * t % p for t in labels}) == m + 3
    blocks = {t: [x for x in grid if pow(x, q, p) == t] for t in T}
    S = set().union(*blocks.values())
    assert len(S) == k and all(len(B) == q for B in blocks.values())
    S.update([x for x in grid if x not in S][: q - 1])
    assert len(S) == D + q
    # G=g(X^q)R(X) where R has the q-1 filler roots.
    R = S.difference(*blocks.values())
    assert len(R) == q - 1
    c = 1

    # Test coprimality over the closure even for q>1. For each possible
    # common root X^q=u, reduce P_t modulo X^q-u and take a determinant.
    def avoids(c):
        for t, h in combinations(T, 2):
            a, b = (1 + t**3) % p, (1 + h**3) % p
            if a == b:
                continue
            u = (a * h - b * t) * pow(a - b, -1, p) % p
            if u in T:
                continue
            scale = c * a * prod((u - v for v in T if v != t), p) % p
            M = []
            for i in range(q):
                col = [int(j == i) * scale for j in range(q)]
                for root in R:
                    col = [
                        (col[j - 1] * (u if j == 0 else 1) - root * col[j]) % p for j in range(q)
                    ]
                col[i] = (col[i] + 1) % p
                M.append(col)
            if not det(M, p):
                return False
        return True

    while c < p and not avoids(c):
        c += 1
    assert c < p

    def row(t, x):
        if t in extra:
            return 1
        # Direct product over roots omitting the block, no division at poles.
        return (1 + c * (1 + t**3) * prod((x - y for y in rest[t]), p)) % p

    rest = {t: S.difference(blocks[t]) for t in T}
    assert all(len(B) == D for B in rest.values())
    for x in range(2 * (D + q) + 1):
        G = prod((x - y for y in S), p)
        for t in labels:
            v = row(t, x) - 1
            assert ((pow(x, q, p) * v - c * G) ** 2 - t * t * (v + c * G * t * t) ** 2) % p == 0
    word = {x: (1, 0) for x in S}
    fresh = iter(x for x in grid if x not in S)
    A = D + 2 * q
    for t in labels:
        z = t * t % p
        hits = [x for x in S if row(t, x) == 1]
        assert len(hits) == D + q * (t in extra)
        for i in range(A - len(hits)):
            x = next(fresh)
            slope = int(i > 0) if t in T else 1
            word[x] = ((row(t, x) - slope * z) % p, slope)
            hits.append(x)
        assert len(set(hits)) == A and all(
            (word[x][0] + word[x][1] * z - row(t, x)) % p == 0 for x in hits
        )
        assert D < sum(word[x][1] == 0 for x in hits) < A
    assert len(labels) == D // q + 4 and D // (len(labels) - 4) == q
    print("p", p, "n", n, "q", q, "M", len(labels), "gap", A - D, "c", c, "sites", len(word))


def ranks():
    p = 52435875175126190479447740508185965837690552500527637822603658699938581184513
    B = p >> 128
    n = 2**30
    for den, A in zip((2, 4, 8, 16), (553650580, 281018368, 146800640, 73400320), strict=True):
        D = n // den - 1
        for m in (3, 100, 10**6):
            N = 512
            K = max(13 * m, 2 * (m - 1) * budget(m, N), F(n, A - D))
            bound = m * (n - A + 1)
            level = int((B - bound) / K)
            scale = 10 ** (len(str(level)) - 2)
            J = level // scale * scale
            assert p > 2 * m * (m - 1) * D
            assert J * K + bound <= B < (J + scale) * K + bound
            print("rank", den, A, m, J // scale, len(str(scale)) - 1)


def overlap():
    # Compare the direct integer consequences over both rich-site regimes.
    cases = 0
    for D in range(1, 10):
        for j in range(2, 9):
            for d in range(2, j + 1):
                r = j - d
                for M in range(j + r, 5 * j + 1):
                    for q in range(5):
                        length = q * j + (D + q) * r
                        if M * q > length:
                            continue
                        for s in range(D + 2 * q + 1):
                            loss = max(0, M * q + s * r - length)
                            assert (M - j) * s - loss <= D * (M - d)
                            if s <= D + q:
                                assert (M - j) * s - loss <= D * (M - j)
                            cases += 1
    print("simultaneous charges", cases)


def extremal(d, q):
    """Equality in the lifted bound, by sparse numerator and denominator division."""
    M = d * q + 1
    j = d + 1
    D = (M - d - 2) * q
    n = M * (q - 1)
    A = D + q
    assert n - D == 2 * q - 1 and A == n - q + 1 and M > 2 * j - d
    assert (M * (A - D) - j * (n - D)) * (M - j + d) == D * (j - d) * (M - j)
    bound = 2 * d * (d - 1) * D
    p = (bound // (M * q) + 1) * M * q + 1
    while any(p % v == 0 for v in range(2, isqrt(p) + 1)):
        p += M * q
    w = primitive(p, M * q)
    labels = [pow(w, q * i, p) for i in range(M)]
    grid = {pow(w, i, p) for i in range(q * M) if i % q}
    assert len(grid) == n and not grid.intersection(labels)
    blocks = {pow(z, q, p): set() for z in labels}
    assert len(blocks) == M
    for x in grid:
        blocks[pow(x, q, p)].add(x)
    assert all(len(B) == q - 1 for B in blocks.values())
    # H has slope -(G-1)/X^q of degree A-1.
    assert M >= q and n - q == A - 1 > D
    for z in labels:
        t = pow(z, q, p)
        assert pow(t, d, p) * z % p == 1
        num = [0] * (D + q + 1)
        # N = -(X-Z) - t H.
        num[0], num[1] = z, -1
        for i in range(1, q):
            num[M * i - q] += t * z
            num[M * i - q + 1] -= t
        assert num[-1] % p
        for i in range(D + q, q - 1, -1):
            num[i - q] = (num[i - q] + t * num[i]) % p
        assert not any(x % p for x in num[:q])
        # On the private block evaluate the quotient by simple-root cancellation.
        for x in blocks[t]:
            derivative = numerator_derivative(x, M, q, p)
            assert derivative * (x - z) % p and q * pow(x, q - 1, p) % p
    print("lifted equality", p, d, q, M, n, D, A)


def numerator_derivative(x, M, q, p):
    return M * q * pow(x, M * q - 1, p) * pow(pow(x, M, p) - 1, -1, p) % p


if __name__ == "__main__":
    for d, q in [(2, 3), (2, 12), (3, 7), (3, 40), (4, 10), (5, 9)]:
        extremal(d, q)
    ranks()
    overlap()
    cut_checks()
    pairing()
    for m, q, p in [
        (128, 1, 12289),
        (32, 2, 12289),
        (32, 4, 12289),
        (32, 8, 12289),
        (32, 4, 2013265921),
    ]:
        family(m, q, p)
