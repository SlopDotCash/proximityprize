"""Exact checks for anchor-triples.md, including the quadratic occupation inequality."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as Q
from math import comb

p = 52435875175126190479447740508185965837690552500527637822603658699938581184513
n = 2**30
B = p >> 128


def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i + j] += u * v
    return out


def val(a, x):
    return sum(v * x**i for i, v in enumerate(a))


def positive(a):
    # all Bernstein coefficients on each closed panel
    d = len(a) - 1
    for i in range(256):
        b = [
            sum(
                c * comb(j, k) * Q(i, 256) ** (j - k) / 256**k
                for j, c in enumerate(a)
                if j >= k
            )
            for k in range(d + 1)
        ]
        for k in range(d + 1):
            assert sum(b[j] * comb(k, j) / comb(d, j) for j in range(k + 1)) >= 0


def tangent(z):
    m = 3
    h = [Q(0), Q(1), Q(141421356, 10**8), Q(173205080, 10**8)]
    assert all(0 <= r and r * r <= j for j, r in enumerate(h))
    f = [Q(0)] * (m + 1)
    for j in range(1, m + 1):
        for i in range(m - j + 1):
            f[j + i] += h[j] * comb(m, j) * comb(m - j, i) * (-1) ** i
    g = mul(f, f)
    t = min(z, Q(409, 1000))
    slope = sum(j * g[j] * t ** (j - 1) for j in range(1, len(g)))
    intercept = val(g, t) - t * slope
    g[0] -= intercept
    g[1] -= slope
    for _ in range(2):
        for i in reversed(range(len(g) - 1)):
            g[i] += t * g[i + 1]
        assert not g[0]
        g = g[1:]
    positive(g)
    return intercept + slope * z


def discrete():
    """A cubic in h for each attainable number of occupied representations."""
    a = Q(549453857, n)
    d = Q(n // 2 - 1, n)
    # Nonidentity product class cap for distinct-member pairs.
    sq = Q(1414213, 10**6)
    assert sq * sq < 2
    assert 16 * (2 * a - (2 - sq) * d) ** 2 > 2 * a + 15 * d
    lam = [
        -1540470,
        -585246,
        -184386,
        -144111,
        -96836,
        0,
        47095,
        76256,
        94746,
        110579,
        129400,
        147231,
        162679,
        163170,
        174691,
    ]
    beta = [
        0,
        1910448,
        2573566,
        1985318,
        2181249,
        2039035,
        2262311,
        2071792,
        2204759,
        2074143,
        2169005,
        2088069,
        2246994,
        2082682,
        2099557,
    ]
    scale = 10**6
    assert len(lam) == len(beta) == 15
    assert 513980 + 4076265 + 1770240 + 2505311 + 2236011 + 3737757 < 20 * scale
    for r, (c, b) in enumerate(zip(lam, beta, strict=True), 1):
        assert b >= 0
        for u in (1, 2):
            for t in range(r + 1):
                k = Q(t, r)
                x = k if u == 1 else 0
                y = k if u == 2 else 0
                g = [
                    Q(scale, r)
                    + b * (Q(u * t * (t - 1), r * r) - d * (1 - Q(1, r)))
                    - 513980
                    + 4076265 * a
                    - c * (u * k - 2 * a),
                    Q(-4076265),
                    Q(0),
                    Q(0),
                ]
                for row in (
                    mul([1770240, 2505311], [x, -2, 2]),
                    mul([2236011, 3737757], [y, 0, -1]),
                ):
                    for i, v in enumerate(row):
                        g[i] -= v
                # No interior stationary minimum can be missed on any panel.
                positive(g)
    print("pair inequalities verified")


def numbers():
    for q, A, decimal, bits in (
        (2, 549453857, "0.12770", 250),
        (4, 278921215, "0.07246", 249),
        (8, 142606335, "0.03051", 248),
        (16, 71303167, "0.002486", 245),
    ):
        D = n // q - 1
        N = B + 1 - n // A
        L = n * tangent(Q(A, n))
        trace = (L - D - Q(3 * A - D, N)) / (6 * (3 * A - D))
        k = Q(14, 27)
        R = D - Q(A * A, n) + Q(A + D, N)
        charge = k * R + (1 - k) ** 2 * D / 4
        bound = (L - charge - Q(3 * A, N)) / (18 * A)
        if q == 2:
            pair = Q(513980, 2 * 10**6) - Q(20, N)
            assert pair > Q("0.25698") and pair * N > 2**124
        lower = max(trace, bound)
        print(
            q,
            L * 10**9 // n,
            trace * 10**9 // 1,
            bound * 10**9 // 1,
            (int(lower * N * N)).bit_length() - 1,
        )
        assert lower > Q(decimal) and Q(decimal) * N * N > 2**bits


# Tests for repeated contact, including a nonidentity product and the exceptional trace.
def witness():
    c = 7
    assert (
        p % 3 == 1 and pow(c, (p - 1) // 2, p) == p - 1 and pow(c, (p - 1) // 3, p) != 1
    )
    w = pow(c, (p - 1) // 3, p)
    # T=X-1, ask for zero of order exactly two in the multiplier difference.
    e = (1 - c) * pow(2, -1, p) % p
    l = -pow(2 * c, -1, p) % p
    q0 = (c + 1) // 2

    def plus(A, B):
        return [
            ((A[i] if i < len(A) else 0) + (B[i] if i < len(B) else 0)) % p
            for i in range(max(len(A), len(B)))
        ]

    def scale(A, s):
        return [x * s % p for x in A]

    def canon(A):
        T = scale(A, 1)
        while T and T[-1] == 0:
            T.pop()
        return T

    def order(A):
        return next(i for i, x in enumerate(A) if x % p)

    Q0 = [q0, 0, l]
    R = plus(mul(Q0, Q0), [-c])
    E = [e, 1, l]
    G = [e, -1, l]
    assert canon(mul(E, G)) == R
    a, b = plus(Q0, E), plus(Q0, G)
    d, f = plus(Q0, [e]), plus(Q0, scale(R, pow(e, -1, p)))
    assert len({tuple(U) for U in (a, b, d, f)}) == 4
    assert all(U[0] == 1 for U in (a, b, d, f))
    H = plus(a, b)
    J = plus(d, f)
    for U, V, h in ((a, b, H), (d, f, J)):
        assert canon(plus(mul(U, V), [c])) == canon(mul(Q0, h))
    assert order(plus(H, scale(J, -1))) == 2
    # triple Y^3-c with vanishing trace coefficient. Product is the identity.
    for u in [1, 2]:
        roots = [u * pow(w, i, p) % p for i in range(3)]
        poly = [1]
        for v in roots:
            poly = mul(poly, [-v, 1])
        assert canon(poly) == [(-(u**3)) % p, 0, 0, 1]
    assert order(plus([c, 0, 0, -1], [-c, 0, 0, 8])) == 3
    print("BLS pair and triple contact orders 2, 3")
    A = 549453857
    a = 2 * A - n
    for s, answer in ((294914, 262133328), (147457, 84), (1, 42)):
        tau = 2 * s - 1
        assert a * a > n * tau and n * (a - tau) // (a * a - n * tau) == answer
        print("radical", s, "cap", answer)
    assert a * a <= n * (2 * 294915 - 1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    numbers()
    discrete()
    witness()
