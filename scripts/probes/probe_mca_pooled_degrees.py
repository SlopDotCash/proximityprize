#!/usr/bin/env python3
"""Verify the BLS half-rate interpolation and caps in mca-pooled-degrees.md."""

import argparse
from fractions import Fraction as Q
from functools import cache
from math import ceil, comb

from probe_mca_capped_rank import brion
from probe_mca_mixed_orders import B, D, k, n, profile

A = 731465959
ORDER_TWO = (1186000, 542203, 256140, 134954000000)
theta = Q(k * n, A)
b1 = 2 * theta + 1
b2 = 3 * theta**2 + b1
factor = 4 * k**3 + 2 * b2


def count(bounds, rows, subtract=()):
    return brion(bounds, rows, list(subtract))


# Affine forms in i,j,ell,s,c,r
class Form(tuple):
    def __add__(a, b):
        if isinstance(b, int):
            b = (0,) * 6 + (b,)
        return Form(map(int.__add__, a, b))

    __radd__ = __add__

    def __mul__(a, x):
        return Form(y * x for y in a)

    __rmul__ = __mul__

    def __neg__(a):
        return -1 * a

    def __sub__(a, b):
        return a + (-b)

    def __rsub__(a, b):
        return -a + b

    def b(a):
        return (tuple(a[:6]), -a[6])


i, j, ell, s, c, r = [Form(int(m == n) for m in range(7)) for n in range(6)]
x = i + j + ell
t = x + s
index = x + j + 2 * ell


def space(H, V, W, L, U=None, F=None):
    rows = [index - W, t - V, t + c - H]
    if U is not None:
        rows.append(j + 2 * ell - U)
    if F is not None:
        rows.append(t + x - F)
    return [(0, W), (0, W // 2), (0, L), (0, V), (0, H)], [z.b() for z in rows]


@cache
def moments(*caps):
    box, rows = space(*caps)
    V = caps[1]
    return count(box + [(0, 0)], rows), count(box + [(1, V)], rows + [(r - t).b()])


@cache
def rank(m, H, V, W, L, U=None, F=None):
    if m <= 0:
        return 0
    box, rows = space(H, V, W, L, U, F)
    box.append((1, m))
    rows.append((s + r - m).b())
    e = W - index
    f = L - ell
    small = [
        4 * r - 6 * e - 3 * i,
        3 * r - 4 * e - 2 * i - f,
        r - e - i - f,
        r - e - i - j,
    ]
    p = [s, e]
    if F is not None:
        p.append(F - t - x)
    for z in p:
        small.extend([r - 3 * z, r - 2 * z - f])
    if U is not None:
        a = U - j - 2 * ell
        for ceiling in [2 * a, a + f, j + a]:
            small.append(2 * r - 2 * e - i - ceiling)
            small.extend(r - z - ceiling for z in p)
    return count(box, rows, [z.b() for z in small])


def signed(minimum=29662):
    for d, b, slope in [
        (2, 3, 778),
        (3, 3, 758),
        (4, 3, 737),
        (5, 4, 715),
        (6, 5, 695),
        (9, 7, 765),
        (10, 8, 740),
        (11, 8, 715),
    ] + [(8, 6, a) for a in [749, 748, 746, 742]]:
        if d < 7:
            w = 4
            big = (10**9, 27250, 9700, 2100)
        elif d == 8:
            w = 3
            L = [749, 748, 746, 742].index(slope)
            big = (10**9, 27111, 11709, 1840, 4929, [35200, 35000, 34250, 33600][L])
        else:
            w = 3
            big = (10**9, 27250, 12000, 2300, 4800)
        N, J = moments(*big)
        m = 20000
        vals = []
        for h in [d, 631]:
            small = tuple(
                u - v for u, v in zip(big, [h, d, w, 1, 2, 8 + (L if d == 8 else 0)])
            )
            N0, J0 = moments(*small)
            R = N - N0
            assert R > 0 and N0 >= slope * R
            for g in range(b + (m + slope - 1) // slope + 1):
                q = max(0, m + slope * (b - g))
                gap = rank(q, *big) - rank(q - g, *small)
                assert gap >= 0
                val = (
                    R * ((m + b * slope) * A - slope * (A - D))
                    + (N0 - slope * R) * D * max(d, 4)
                    - D * (J - J0)
                    - n * gap
                )
                assert val > 0
                vals.append((val // (m * R), h, g))
        print("signed", w, d, slope, min(vals), flush=True)
        assert min(vals)[0] >= minimum


# Mixed, exact gains in terms of feasible splits v + y, rather than eliminated inequalities.
@cache
def small(m, H, V, W, L, U, K, M, F):
    N = J = R = 0
    for j in range(K + 1):
        for ell in range(L + 1):
            a = U - j - 2 * ell
            b = K - ell - j
            c = M - 2 * j - 3 * ell
            f = L - ell
            if min(a, b, c) < 0:
                continue
            for i in range(W - 2 * j - 3 * ell + 1):
                e = W - i - 2 * j - 3 * ell
                x = i + j + ell
                # At split v+y, require 2v+y<=2e+i, y<=2v, y<=v+f, plus upper bounds.
                ymax = min(
                    2 * a,
                    a + f,
                    j + a,
                    2 * b,
                    b + f,
                    2 * (c // 2),
                    c // 2 + f,
                    2 * (c + j) // 3,
                    (c + j + f) // 2,
                )
                gains = [0]
                for v in range(1, e + 1):
                    y = min(
                        ymax, 2 * v, v + f, 2 * e + i - 2 * v, e + i + min(j, f) - v
                    )
                    gains.append(max(gains[-1], v + y))
                for t in range(x, min(V, H, F - x) + 1):
                    N += H + 1 - t
                    J += t * (H + 1 - t)
                    R += (H + 1 - t) * max(
                        0, m - t + x - gains[min(e, t - x, F - t - x)]
                    )
    return N, J, R


@cache
def ordinary(m, H, V, W, L):
    N, J = moments(H, V, W, L)
    return N, J, rank(m, H, V, W, L)


@cache
def pop(H, V, W, L, *rest):
    if min(H, V, W, L, *rest) < 0:
        return 0
    if not rest:
        if V >= W and H >= V:
            # if H large use closed homogeneous sums via stars and bars:
            # i+2j+3l<=W. For fixed x=i+j and ell, 0<=j<=min(x,W-3l-x).
            # integrate t from x+ell to V and then x by cubic differences.
            def total(a, b, sign, off):
                if a > b:
                    return 0

                def term(x):
                    return (
                        (sign * x + off)
                        * (V - x - ell + 1)
                        * (2 * H + 2 - V - x - ell)
                        // 2
                    )

                y = [term(a + p) for p in range(4)]
                return sum(
                    comb(b - a + 1, r + 1)
                    * sum((-1) ** (r - u) * comb(r, u) * y[u] for u in range(r + 1))
                    for r in range(4)
                )

            z = 0
            for ell in range(min(L, W // 3) + 1):
                u = W - 3 * ell
                z += total(0, u // 2, 1, 1) + total(u // 2 + 1, u, -1, u + 1)
            return z
        return moments(H, V, W, L)[0]
    U, K, M, F = rest
    return sum(
        (H + 1 - t) * (min(t, F - t, W - y - z) - y + 1)
        for y in range(K + 1)
        for z in range(min(y, L, U - y, M - 2 * y) + 1)
        for t in range(y, min(H, V, F - y) + 1)
        if W >= 2 * y + z
    )


def check(a):
    for tag, m, H, W, L, tail, corners in [
        ("Primary", 68, 1826, 38, 10, (21, 18, 35, 116), []),
        ("Replacement", 68, 1950, 38, 10, (21, 18, 35, 116), [(10, 10, 30)]),
        (
            "Bridge",
            84,
            2250,
            46,
            12,
            (26, 22, 43, 143),
            [(1155, 1, 3), (52, 52, 3), (6, 6, 16)],
        ),
        ("Early", 170, 5000, 94, 23, (), [(632, 1, 3), (26, 26, 3), (3, 3, 9)]),
        ("Middle", 1400, 154000, 784, 196, (), [(2, 2, 5), (14, 14, 3)]),
        ("Last", 6000, 12000000, 3360, 840, (), [(7, 7, 4), (12, 12, 3)]),
    ]:
        V = (m * a - 1) // D
        N, J, R = (small if tail else ordinary)(m, H, V, W, L, *tail)
        assert N == pop(H, V, W, L, *tail)
        net = m * a * N - D * J - n * R
        losses = [0]
        for h, d, w in corners:
            loss = 0
            for r in range(1, min(L, W // w, H // h) + 1):
                v = (
                    m * a
                    - 1
                    - D * r * (max(d, 4) if tag == "Bridge" else d)
                    - (r - 1) * (a - D)
                ) // D
                more = tuple(z - r * y for z, y in zip(tail, [2, 1, 3, d]))
                loss += (a - D) * pop(H - r * h, v, W - r * w, L - r, *more)
            losses.append(loss)
        print(
            a,
            tag,
            V,
            "rank",
            R,
            "surplus",
            net,
            "maxloss",
            max(losses),
            "minnet",
            net - max(losses),
        )
        assert net > max(losses)


def second(a, m, W, L, H, *, correction=0):
    x, j, t, c, r, q = [Form(int(d == u) for d in range(7)) for u in range(6)]
    V = (m * a - 1) // D
    # x,j,t,c,r,q. q=0 for source. r marks t for J.
    box = [(0, W), (0, L), (0, V), (0, H)]
    caps = [t + c - H, j - x]
    limits = [
        x + q - t,
        t + 2 * (x + q) - 3 * V + 2 * m,
        x + q + j - W,
        x + q + 2 * j - 3 * L,
    ]

    def size(bounds, ineq):
        return count(box + bounds, [v.b() for v in ineq])

    N = size([(0, 0), (0, 0)], caps + limits)
    J = size([(1, V), (0, 0)], caps + limits + [r - t])
    # Rank sum of positive part of m-t+x-q-d. For r between 1 and m-t+x-q, exclude r<=d.
    d = [r - q, r + j - L, r + q + 2 * j - W, 2 * r + q + 3 * j - 3 * L]

    def rows(tighten):
        base = (
            caps
            + [z + u * tighten for z, u in zip(limits, (1, 2, 1, 1))]
            + [r - m + t - x + q]
        )
        return count(box + [(1, m), (0, W)], [z.b() for z in base], [z.b() for z in d])

    R = rows(0) - rows(1)
    surplus = m * a * N - D * J - n * R
    print("A,order2,m,W,L,H,V,N,J,R,surplus", a, m, W, L, H, V, N, J, R, surplus)
    assert surplus + correction > 0
    return surplus


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def gradient(y):
    h, d, w = y
    return (
        3 * w * w * (2 * d - w),
        6 * w * w * (h - d),
        6 * w * d * (2 * h - d) - 9 * h * w * w + Q(7 * w**3, 2),
    )


def vector(body, section):
    """The Hessian of the normalized five-volume times the section triple."""
    h, d, w = body
    a, b, c = section
    r = w + 2
    assert h > d > r >= 3 and 7 * h < k and h * k >= n - A + 1
    p = 720 * r**3
    q = 2160 * d * r**2 - 1320 * r**3
    s = 2160 * (h - d) * r**2
    t = 2160 * (2 * h * d - d * d) * r - 3960 * h * r * r + 1700 * r**3
    v = (p * b + q * c, p * (a - b) + s * c, q * a + s * b + t * c)
    assert min(v) > 0
    return tuple(factor * x / (216 * 20) for x in v)


def charge(body, section):
    return ceil(dot(body, vector(body, section)))


def plain(y, section):
    return ceil((k + 4) ** 3 * dot(gradient(y), section) / 4)


def rescaled(a, b):
    m, W, L, H = ORDER_TWO
    V = (m * A - 1) // D
    assert a > b >= 2
    grad = (5 * b - 3, 5 * (a - b), Q(7 * (b - 1) * (2 * a - b - 1), 2))
    return ceil((k + 4) ** 3 * dot(grad, (H + a * L, V + b * L, W)) / 4)


def prices():
    assert 2**30 - A + 1 == 342275866
    assert B == 154095187621958656428822154526901524485
    u = (1826, 92, 38)
    g = (1154, 51, 15)
    v = (631, 25, 8)
    y = (631, 13, 4)
    bridge = (2250, 114, 46)
    early = (5000, 231, 94)
    middle = (154000, 1907, 784)
    a, b, c = (1826, 92, 40)
    units = 10**30
    area = b * (2 * a - b)
    reserve = 24 * a + area * b1 + (3 * c * (area - a * c) + c**3) * b2
    assert reserve < units
    volume = 3 * c * c * (area - a * c) + Q(7 * c**4, 8)
    prefix = (
        ceil(reserve + volume * factor)
        + charge(u, bridge)
        + charge(g, g)
        + charge(g, early)
        + charge(v, middle)
    )
    ordinary = [
        charge(y, (12000000, 8174, 3360)),
        plain((630, 5, 2), (1001323000, 37750, 11800)),
        plain((630, 10, 1), (1001449000, 50250, 12000)),
        rescaled(630, 5),
    ]
    print("prefix", prefix, "totals", [prefix + x for x in ordinary])
    assert prefix + max(ordinary) == 141696525775949400492571887192126348377 < B

    def rounded(body, section):
        return tuple(ceil(x / units) for x in vector(body, section))

    def add(x, y):
        return tuple(a + b for a, b in zip(x, y, strict=True))

    pool = rounded((1819, 85, 35), (1950, 92, 38))
    exit_cost = rounded(g, g)
    assert pool == (1486, 37627, 197326) and exit_cost == (81, 2039, 15487)
    second_order = tuple(ceil(factor * x / (4 * units)) for x in gradient((a, b, c)))
    for price in [
        rounded((1819, 85, 29), bridge),
        exit_cost,
        add(rounded((1147, 44, 12), early), exit_cost),
        add(rounded((624, 18, 5), middle), exit_cost),
        second_order,
    ]:
        print("other vector", price)
        assert all(0 < x <= y for x, y in zip(price, pool, strict=True))
    for h in [7, 631]:
        common = 1 + dot(pool, (a - h, 85, 35)) + dot(exit_cost, (h, 7, 3))
        total = units * common + rescaled(h, 6)
        print("pooled", h, total, B - total)
        assert total <= 153964016710573627835468636394355630120 < B


def main():
    if not __debug__:
        raise RuntimeError("This verifier requires Python assertions")
    check(A)
    dims, surplus = profile(A, ORDER_TWO)
    assert dims == (134954000000, 1615879, 542203, 256140)
    assert second(A, *ORDER_TWO) == surplus == 27859117948862222682885856409760
    signed()
    prices()


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    main()
