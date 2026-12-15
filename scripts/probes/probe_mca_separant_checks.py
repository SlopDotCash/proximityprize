#!/usr/bin/env python3
"""Recompute the tensor bounds by finite sums and test the local discriminant."""

import argparse
from fractions import Fraction as F
from functools import cache
from math import ceil, comb, prod

n, k, A, m = 2**30, 2**29, 731381600, 12100
D = k - 1


# Check ordinary contact by integer polynomial identities for T,u,v,w,C,E.
class P(dict):
    def __add__(x, y):
        if isinstance(y, int):
            y = P({(0,) * 6: y})
        r = P(x)
        for a, b in y.items():
            r[a] = r.get(a, 0) + b
        return P((a, b) for a, b in r.items() if b)

    __radd__ = __add__

    def __neg__(x):
        return x * (-1)

    def __sub__(x, y):
        return x + (-y)

    def __mul__(x, y):
        if isinstance(y, int):
            y = P({(0,) * 6: y})
        r = P()
        for a, b in x.items():
            for c, d in y.items():
                m = tuple(i + j for i, j in zip(a, c, strict=True))
                r[m] = r.get(m, 0) + b * d
        return P((a, b) for a, b in r.items() if b)

    __rmul__ = __mul__

    def __pow__(x, k):
        return prod([x] * k)

    def ord(x):
        return min(i[0] for i in x)


T, u, v, w, C, E = (P({tuple(int(i == j) for j in range(6)): 1}) for i in range(6))
U = T * v - T**2 * w + T**3 * C - T**4 * E


def stress(a):
    S = (a**2 - T**2) * (a**2 + T)
    B = (
        S * C
        - a * v**2
        + T * v**3
        - 2 * T * a * v * w
        + a**2 * w
        + a
        - T * v
        + T**2 * w
    )
    L = (a - 2 * T) * (1 + T * a)
    return S * L, B * L + a**5


# Generic sextic discriminant exactly via division-free subset determinant
def sylv(P0, r):
    out = {0: 1}
    for deriv, num in ((0, r - 1), (1, r)):
        for i in range(num):
            nxt = {}
            for mask, val in out.items():
                for (a, b, *_), z in P0.items():
                    if b < deriv:
                        continue
                    j = b - deriv + i
                    if (mask >> j) & 1:
                        continue
                    dest = mask | (1 << j)
                    coeff = (
                        z
                        * (b if deriv else 1)
                        * (-1) ** ((mask >> (j + 1)).bit_count())
                    )
                    nxt[dest] = nxt.get(dest, 0) + val * T**a * coeff
            out = nxt
    return out[(1 << (2 * r - 1)) - 1]


def controls():
    S, _ = stress(u)
    S0, f = stress(U)
    assert min(a + b for a, b, *_ in S) == S0.ord() == 4
    assert max(i[1] for i in S) == 6 and [i[1] for i in S if i[0] == 0] == [5]
    assert f.ord() == 5
    vertical = T**3 * C - U + T * v - T**2 * w
    assert ((1 + U) * vertical + U**4).ord() == 4
    res = sylv(S, 6)
    assert res.ord() == 14
    print(
        "order of f, S, resultant, leading term, discriminant",
        f.ord(),
        S0.ord(),
        res.ord(),
        res[(14, 0, 0, 0, 0, 0)],
        res.ord() - 1,
    )
    assert res[(14, 0, 0, 0, 0, 0)] == 144


@cache
def coeffs(N):
    # Lagrange summation of degree at most five
    return [
        sum((-1) ** (d - i) * comb(d, i) * comb(N, d + 1) for d in range(i, 6))
        for i in range(min(N, 6))
    ]


def poly(lo, hi, f, step=1):
    if lo > hi:
        return 0
    return sum(
        f(lo + i * step) * w for i, w in enumerate(coeffs(1 + (hi - lo) // step)) if w
    )


def residues(lo, hi, f, k):
    return sum(poly(lo + i, hi, f, k) for i in range(k))


def S2(b):
    return b * (b + 1) * (2 * b + 1) // 6


@cache
def moments(P, clipped=True):
    H, V, W, L, X = P
    p = 2 * W - 3 * L
    assert 0 < L < p < X < W and V - 2 * (W - X) > W

    def single(x):
        j = min(x, (3 * L - x) // 2, W - x)
        t = V - 2 * max(x - X, 0) if clipped else V
        z = (t - x + 1) * (2 * H + 2 - t - x) // 2
        u = (t - x + 1) * (t + x) * (H + 1) // 2 - S2(t) + S2(x - 1)
        return (j + 1) * (z + u * 10**40) + z * (j + 1) * (2 * x + j) // 2 * 10**80

    val = sum(
        residues(a + 1, b, single, 2)
        for a, b in zip([-1, L, p, X], [L, p, X, W], strict=True)
    )
    idx, val = divmod(val, 10**80)
    jet, N = divmod(val, 10**40)
    assert max(idx, jet, N) < 10**34
    return N, jet, idx


@cache
def rank(P, q):
    H, V, W, L, X = P
    # First ignore t+2x. The linear term qN-T is exact before truncation.
    N, T, _ = moments(P, False)
    d = W - 2 * L
    B = L - d
    Y = W - X
    Z = q + W - V
    assert 2 * W < q and 0 < max(Y, Z) < B and min(Y, Z) > 0
    assert max(Y, Z) + 2 * Y + 1 < 3 * L and 3 * L > 2 * Y + Z + 1

    def tail(c):
        return c * (c + 1) * (3 * (H + 1 - V) + c - 1) // 6

    def segment(j):
        h = L - j
        M = min(W - j, 3 * L - 2 * j)
        # u<=h, h<u<=h+2d, h+2d<u<=M-j
        y = V - q - M
        return (
            poly(0, h, lambda u: tail(y + 3 * u))
            + residues(
                h + 1, min(h + 2 * d, M - j), lambda u: tail(y + (3 * (u + h)) // 2), 2
            )
            + poly(h + 2 * d + 1, M - j, lambda u: tail(y + u + W - 2 * j))
        )

    total = q * N - T + poly(0, B, segment) + poly(B + 1, L, segment)
    # Exclude negative tail arguments on j+3u<Z
    total -= residues(
        0,
        (Z - 1) // 3,
        lambda u: poly(0, Z - 1 - 3 * u, lambda j: tail(j + 3 * u - Z)),
        1,
    )

    # Apply t+2x cap to the positive part directly.
    def psi(v):
        r = max(0, (v + 2) // 3)
        return r * v - 3 * r * (r - 1) // 2

    def prefix(v):  # sum psi(1)..psi(v)
        if v <= 0:
            return 0
        r = (v + 2) // 3
        return (
            r * v * (v + 1) - 3 * (2 * v + 1) * r * (r - 1) // 2 + 9 * S2(r - 1)
        ) // 2

    for eps in (0, 1):

        def fix(a, eps=eps):
            t = V - 2 * (Y - a) - eps
            z = q + W - t
            return (H + 1 - t) * (a * psi(z - a) - prefix(z) + prefix(z - a))

        u = min(Y, (Z + 2 * Y + eps) // 3)
        total += residues(1, u, fix, 3) + residues(u + 1, Y, fix, 3)
    return total


def layer(l, s=0, a=0):
    return (
        4 * 10**10 - 660 * l - a,
        16484 - 7 * l - s,
        5532 - 3 * l,
        2613 - 2 * l,
        4384 - 3 * l,
    )


def space(s=None, a=None):
    rows = (
        [layer(l) for l in range(19)]
        if s is None
        else [layer(l, s, a) for l in range(1, 19)]
    )
    N = T = I = 0
    for l, row in enumerate(rows):
        z, t, i = moments(row)
        N += z
        T += t + l * z
        I += i + 3 * l * z
    return rows, N, T, I


def tensor():
    P, N, T, I = space()
    print("outer", N, T, I)

    @cache
    def outer(q):
        return sum(
            rank(p, q) + rank(p, q - 4 * l) - rank(p, q - 3 * l)
            for l, p in enumerate(P)
        )

    cases = []
    for s in range(7):
        Rmaxa = space(s, 659)[1]
        theta = F(Rmaxa, N - Rmaxa)
        for a in (s, 659):
            Q, R, t, i = space(s, a)
            B = N - R
            assert 0 < theta * B <= R and B > 0

            def inner(q, Q=Q):
                return sum(rank(p, q - l) for l, p in enumerate(Q))

            trials = []
            for r in range(int(s > 0), s + 1):
                ap = 734500000 if r == 6 else A
                eta = [2000, 2000, 2000, 2000, 1800, 1700, 1350][r]
                for b in {0, s - r}:
                    q = m - theta * b
                    lo = q // 1
                    x = m - round(theta * b) - 5
                    assert lo > 10 and x >= 18
                    o = outer(lo) + (q - lo) * (outer(lo + 1) - outer(lo))
                    j = inner(x)
                    slope = inner(x + 1) - j
                    for g in [0, 10]:
                        L = o - j - (q - x - g) * slope
                        degree = D * (T - t) - 2 * (I - i - 3 * R) - R * D
                        coef = B * m
                        degree -= R * ap * (g - b - 1 + F(eta, 10000))
                        cost = n * L + degree
                        gap = coef * A - cost
                        assert coef > 0 and gap > 0
                        trials.append((gap, g, b, cost // coef + 1))
                        cases.append((gap, gap / (B * m), s, a, g, b, cost // coef + 1))
            gap, g, b, _ = min(trials)
            print(
                "s a g b, floor / normalized, minimum A:",
                s,
                a,
                g,
                b,
                gap // 1,
                gap // (B * m),
                max(t[-1] for t in trials),
            )
    print(len(cases), "tests", rank.cache_info(), moments.cache_info())
    print("least", min(t[0] for t in cases) // 1, min(t[1] for t in cases) // 1)
    assert (
        len(cases) == 148
        and min(t[0] for t in cases) // 1 == 375791838585130281607721135427
    )
    assert min(t[1] for t in cases) // 1 == 7447


def vol(y, d):
    # Normalize by dimension factorial. Evaluate ordinary P4,P5.
    a, b, c = y
    v = (2 * a - b) * b
    if d == 4:
        return 3 * c * c * (v - a * c) + F(7 * c**4, 8)
    return F(c**3 * (360 * v - 330 * a * c + 85 * c * c), 216)


def diff(f, y, u):
    # Sixth-order centered derivative at zero, exact on these degree <=5 polynomials.
    return sum(
        F(w, 60) * f(tuple(a + t * b for a, b in zip(y, u, strict=True)))
        for t, w in zip(range(-3, 4), [-1, 9, -45, 0, 45, -9, 1], strict=True)
    )


def budget():
    t = F(k * n, A)
    b1 = 2 * t + 1
    b2 = b1 + 3 * t * t
    C = 4 * k**3 + 2 * b2
    assert b1 >= 2 * k + 2 and b2 >= 3 * k * k + 4 * k + 4

    def bill(body, u):
        a, b, c = body
        assert a > b > c + 2 >= 3 and 7 * a < k and a * k >= n - A + 1
        L = a, b, c + 2

        def sec(y):
            return diff(lambda x: vol(x, 5), y, u)

        assert all(diff(sec, L, e) > 0 for e in [(1, 0, 0), (0, 1, 0), (0, 0, 1)])
        return ceil(C * diff(sec, L, body) / 20)

    def signed(b, c, H, V, W, l):
        u = H + 659 * l, V + b * l, W + (c - 1) * l
        print("direction", u)
        return ceil((k + 4) ** 3 * diff(lambda y: vol(y, 4), (659, b, c), u) / 4)

    a, b, c = 2100, 92, 40
    v = b * (2 * a - b)
    lower = ceil(
        24 * a + v * b1 + (3 * c * (v - a * c) + c**3) * b2 + vol((a, b, c), 4) * C
    )
    G = 1400, 59, 16
    early = [
        lower,
        bill((2100, 92, 38), (2250, 114, 46)),
        bill(G, G),
        bill(G, (5100, 231, 94)),
        bill((660, 25, 8), (400000, 1907, 784)),
    ]
    last = [
        bill((660, 13, 4), (30000000, 8174, 3360)),
        signed(6, 2, 10**9, 27250, 9700, 2100),
        signed(10, 1, 10**9, 27250, 12000, 2300),
        signed(6, 1, 4 * 10**10, 16484, 5532, 18),
    ]
    prime = int("73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001", 16)
    limit = prime // 2**128
    total = sum(early) + max(last)
    print("prefix", early, sum(early))
    print("final", last, "sum", total, "budget", limit, "slack", limit - total)
    print("safe", n - A, "first failure >=", n - A + 1)
    assert total == 83057031736001424893144711981805375927 < limit


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions to check these certificates")
    controls()
    budget()
    tensor()


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    main()
