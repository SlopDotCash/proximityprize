#!/usr/bin/env python3
"""Half-rate MCA proof arithmetic in mca-mixed-orders.md. Standard library only."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import ceil, comb

if not __debug__:
    raise RuntimeError("This certificate requires assertions.")

n = 2**30
k = n // 2
D = k - 1
A = 731700000
gamma = A - D
B = 52435875175126190479447740508185965837690552500527637822603658699938581184513 // 2**128
T = (1600, 730, 347, 860000)
aux = (140000, 63903, 30352, 43400000)


@cache
def weights(count):
    return [
        sum((-1) ** (j - i) * comb(j, i) * comb(count, j + 1) for j in range(i, 5))
        for i in range(min(count, 5))
    ]


def sum4(lo, hi, f, step=1):
    return sum(w * f(lo + i * step) for i, w in enumerate(weights((hi - lo) // step + 1)) if w)


def profile(A, T):
    """Second-order surplus by the three finite sums of section 2."""
    m, W, L, H = T
    V = (m * A - 1) // D
    Y = m + W - V
    r = W - 2 * L
    B = L - r
    assert 0 < 2 * Y <= L and 0 < r < L and 3 * B >= 5 * Y and 2 * W < m and V - 2 * Y > W and H > V

    def signed(t):
        return (H + 1 - t) * (m * A - D * t - n * (m - t))

    def row(j):
        y = L - j
        M = min(W - j, 3 * L - 2 * j)
        U = M - j

        # signed source less rank + subtract overhang where truncation binds
        def tail(q, d):
            z = V - m - M + 2 * q + d
            return (H + 1 - V) * z * (z + 1) // 2 + z * (z - 1) * (z + 1) // 6

        z = y + 2 * min(r, y)
        exc = sum4(0, y, lambda q: tail(q, q)) + sum4(z + 1, U, lambda q: tail(q, U - q))
        exc += sum(sum4(y + h, z, lambda q: tail(q, (3 * y - q) // 2), 2) for h in (1, 2))
        return sum4(j, M, lambda x: sum4(x, V, signed)) - n * exc

    out = sum4(0, B, row) + sum4(B + 1, L, row)

    # subtract fictitious extension to z<0; group by j+3q
    def neg(z):
        return (z // 3 + 1) * (
            (H + 1 - V) * (z - Y) * (z - Y + 1) // 2 + (z - Y) * ((z - Y) ** 2 - 1) // 6
        )

    out += n * sum(sum4(h, Y - 1, neg, 3) for h in range(3))

    # correction for reducing the row maximum from W-j to W-a
    def strip(a, eps):
        t = V - 2 * (Y - a) - eps
        z = m + W - t

        def psi(u):
            return sum4(0, u // 3, lambda q: u - 3 * q)

        rank = sum(sum4(i, a - 1, lambda j: psi(z - j), 3) for i in range(3)) - a * psi(z - a)
        return (H + 1 - t) * (n * rank - a * (a + 1) // 2 * (m * A - D * t))

    out += sum(sum4(i, Y, lambda a: strip(a, 0) + strip(a, 1), 3) for i in (1, 2, 3))
    return (H, V, W, L), out


# Normalized five-volume times 216, then polarization in six variables.
def p5(h, v, w):
    return 360 * (2 * h * v - v * v) * w**3 - 330 * h * w**4 + 85 * w**5


def pol2(f, g):
    h, v, w, a = f
    X, Y, Z, B = g
    acc = 0
    for i in range(4):
        for j in range(2):
            for k in range(2):
                for add_g in range(2):
                    u = i + j + k
                    b = i + j
                    H = u * h - i + add_g * X
                    V = u * v - i + add_g * Y
                    W = u * w - 2 * i + j + add_g * Z
                    L = u * a + j + add_g * B

                    def val(r, H=H, V=V, W=W, L=L):
                        x = L - 2 * r
                        return p5(H - r, V - r, W - 4 * r) - p5(
                            H - r - x, V - r - x, W - 4 * r - 3 * x
                        )

                    acc += (
                        (-1) ** (u + add_g)
                        * comb(3, i)
                        * b
                        * sum(c * val(Q(b * r, 5)) for r, c in enumerate([19, 75, 50, 50, 75, 19]))
                    )
    return acc / (120 * 216 * 288)


def caprow(f):
    return [pol2(f, g) for g in [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0)]]


# Third-order rank and independent computation by compressing bands.
@cache
def table(W, L):
    return [
        (i, j, ell, i + j + ell, W - i - 2 * j - 3 * ell)
        for ell in range(L + 1)
        for j in range((W - 3 * ell) // 2 + 1)
        for i in range(W - 2 * j - 3 * ell + 1)
    ]


@cache
def at(m, W, L, t, X):
    R = N = 0
    for i, j, ell, x, e in table(W, L):
        if x > X:
            continue
        u = X - x
        f = L - ell
        g = min(
            3 * u,
            2 * u + f,
            3 * e,
            2 * e + f,
            e + i + j,
            e + i + f,
            (6 * e + 3 * i) // 4,
            (4 * e + 2 * i + f) // 3,
        )
        R += max(0, m - t + x - g)
        N += 1
    return N, R


@cache
def band(x):
    pts = [
        (a, b, ell)
        for a in range(x + 1)
        for b in range(a + 1)
        for ell in range(min(b, 8) + 1)
        if a + b + ell <= 31
    ]

    def compress(points, axis):
        counts = Counter(p[:axis] + p[axis + 1 :] for p in points)
        return [p[:axis] + (i,) + p[axis:] for p, n in counts.items() for i in range(n)]

    def pref(wts):
        counts = Counter(wts)
        ans = [0]
        for d in range(32):
            ans.append(ans[-1] + counts[d])
        return ans

    idx = pref(map(sum, pts))
    assert idx[-1] == len(pts)
    out = []
    for m in range(1, 32):
        terms = [p for p in pts if sum(p) >= m]
        for r in (2, 1, 0):
            terms = compress(terms, r)
        out.append(pref(i + 2 * j + 3 * ell for i, j, ell in terms))
    return idx, out


def check_bands():
    s = r = 0
    for t in range(81):
        x = min(t, 31 if t < 69 else 30 - 2 * ((t - 69) // 2))
        idx, comp = band(x)
        size = idx[-1]
        rt = 0
        for y in range(t - 58, 32):
            m = 59 + y - t
            rt += idx[min(m, 32)] - idx[max(0, y)]
            if m < 32:
                rt += comp[m - 1][max(0, y)]
        assert (size, rt) == at(59, 31, 8, t, x)
        s += size * (7101 - t) * (59 * A - D * t)
        r += rt * (7101 - t)
    assert (s, r, s - r * n) == third()
    print("third-order full shift check", s, r, s - r * n, "distinct bands", band.cache_info())


h0, v0, w0, a0 = C0 = profile(A, T)[0]
C, S = profile(A, aux)
U = tuple(x + y for x, y in zip(C, (4, 5, 3, 1)))
price = (4050000, 431200000, 2684200000)
limit = 985000000000
F = (7100, 80, 31, 8)


def maxx(t):
    return min(t, 31, 20 + 2 * ((80 - t) // 2))


def third():
    source = rank = 0
    assert (59 * A - 1) // D == 80
    assert all(maxx(i + 1) <= maxx(i) or maxx(i) == i for i in range(80))
    for t in range(81):
        N, R = at(59, 31, 8, t, maxx(t))
        source += N * (7101 - t) * (59 * A - D * t)
        rank += R * (7101 - t)
    assert source > n * rank
    return source, rank, source - n * rank


def vol(H, V, W, L):
    assert H >= V >= W >= 2 * L > 0
    return 12 * L * (W - L) * (H * (2 * V - W) - V**2) + W**4 - (W - L) ** 4 - L**4


def charge():
    h, v, w, a = h0, v0, w0 + 1, a0 + 1
    u = Q(2 * k * n, A)
    d2 = vol(h, v, w, a)
    d1 = 3 * w * (h * (2 * v - w) - v * v) + w**3
    d0 = 2 * h * v - v * v
    lam = max(ceil(Q(y, x)) for x, y in zip((h, v, w, a), C))
    assert v > w > 2 * a and h > v and 7100 <= h and 80 <= v and 31 <= w and 15 <= a
    assert lam >= 9 and k >= n - A + 1
    e = 4 * h + ((lam + 1) * d2 + d1) * (u * u + u + 1) + d0 * (u + 1)
    assert e + limit * k**3 <= B
    print("charge d2,d1,d0,lambda", d2, d1, d0, lam)
    print(
        "budget,ceil reserve,terminal,spare", B, ceil(e), limit * k**3, B - ceil(e) - limit * k**3
    )
    return ceil(e)


def plane(p, q):
    H, V, W, L = U
    H *= p
    V *= q
    W *= 10
    L *= 10
    P = vol(H, V, W, L)
    x = 12 * L * (W - L) * (2 * V - W)
    y = 24 * L * (W - L) * (H - V)
    z = 12 * L * (H * (2 * V - 2 * W + L) - V * V) + 4 * (W**3 - (W - L) ** 3)
    r = 12 * (W - 2 * L) * (H * (2 * V - W) - V**2) + 4 * ((W - L) ** 3 - L**3)
    assert x * H + y * V + z * W + r * L == 4 * P and min(x, y, z, r) > 0
    X, Y, Z = price
    head = Q(x, X)
    rest = min(Q(x + y, X + Y), Q(x + y + z, X + Y + Z), Q(x + y + 2 * z + r, 2 * (X + Y + Z)))
    c = sum(a * b for a, b in zip((x, y, z, r), U))
    return (c, head, rest, 24 * 256 * P**3)


def sweep():
    ps = [plane(p, q) for p in range(2, 15, 2) for q in (10, 12, 14, 18)]
    costs = []
    for i in range(20):
        lines = []
        for c, h, t, den in ps:
            a = i + int(h < t)
            slope = limit * (a * h + (20 - a) * t) // 20
            lines.append((c, slope, den))
        debit = 0
        for j in range(1, 5000):
            value = min((max(0, c - j * slope) ** 4 + den - 1) // den for c, slope, den in lines)
            if not value:
                break
            debit += value * gamma
        assert value == 0 and debit < S
        costs.append((debit, i, j))
    print("20 boxes; max first zero", max(r[2] for r in costs))
    print("max debit,box,first zero", max(costs), "slack", S - max(costs)[0])
    return costs


def check_second():
    """Compare the Newton sums to the uncompressed sum at smaller parameters."""
    checked = 0
    for m in range(38, 97, 5):
        W = m * 456 // 1000
        H = 5 * m + 3
        V = (m * A - 1) // D
        clip = 3 * V - 2 * m
        for L in range((W - 1) // 2 - 2, (W - 1) // 2 + 1):
            Y, r = m + W - V, W - 2 * L
            if not (0 < 2 * Y <= L and 0 < r < L and 3 * (L - r) >= 5 * Y):
                continue
            raw = 0
            for t in range(V + 1):
                limits = [min(t, (clip - t) // 2, W - j, 3 * L - 2 * j) for j in range(L + 1)]
                for j, M in enumerate(limits):
                    for x in range(j, M + 1):
                        q = M - x
                        d = 0
                        while d < min(q, L - j) and q <= limits[j + d + 1] - j:
                            d += 1
                        raw += (H + 1 - t) * (m * A - D * t - n * max(0, m - t + x - q - d))
            assert raw == profile(A, (m, W, L, H))[1]
            checked += 1
    assert checked
    print("small direct comparisons", checked)


def main():
    check_second()
    for t in T, aux:
        c, s = profile(A, t)
        assert s > 0
        print("order two", t, c, s)
    print("order three", F, third())
    check_bands()
    coefs = caprow(F)
    assert all(0 < x <= y for x, y in zip(coefs, price))
    assert 24 * 80 * 33**2 < price[0]
    print("mixed XYZ", *(str(c) for c in coefs), "upper", price)
    charge()
    sweep()
    print("PASS", A, n - A, n - A + 1)


if __name__ == "__main__":
    main()
