#!/usr/bin/env python3
"""Two local descriptions of a third-order equation in half-rate Grand MCA."""

import argparse
from fractions import Fraction as F
from functools import cache
from math import ceil
from unittest.mock import patch

import probe_mca_pooled_degrees as base
import probe_mca_separant_checks as fast
import probe_mca_separant_discriminant as sep
from probe_mca_pooled_degrees import B, D, k, n

A = 731270000
height = 750
top = 13
layers = 24
m = 4000
H = 30_000_000_000
V, W, J, X = 5448, 1829, 864, 1448


def compare(lattice=False):
    """Use the same evaluation matrix at all sites. Vary only its chart."""

    # At each site use one of the two upper bounds on the loss from the
    # same determinant. The slope is chosen separately for each integer b.
    def extend(p):
        return (*p, p[3])

    def moments(p):
        t = fast.moments(p)
        if lattice:
            assert sep.low(extend(p)) == t
        return t

    @cache
    def rank(p, q):
        val = fast.rank(p, q)
        if lattice:
            assert sep.low(extend(p), q) == val
        return val

    def data(rows):
        terms = []
        for i, p in enumerate(rows):
            assert p[0] >= p[1]
            z, j, _ = moments(p)
            terms.append((z, j + i * z))
        return tuple(map(sum, zip(*terms, strict=True)))

    def spaces(s, a):
        big = [
            (H - height * i, V - (top - s) * i, W - 3 * i, J - 2 * i, X - 3 * i)
            for i in range(layers + 1)
        ]
        small = [(h - a, v - s, w, j, x) for h, v, w, j, x in big[1:]]
        N, T = data(big)
        R, U = data(small)
        return N - R, R, D * (T - U), big, small

    @cache
    def line(s, a, b, o, free):
        dim, R, cost, big, small = spaces(s, a)
        dim0, R0, *_ = spaces(s, height - 1)
        theta = F(R0, dim0)
        assert dim > 0 and 0 < theta * dim <= R

        def outer(q):
            v = sum(rank(p, q) for p in big)
            if not free:
                v -= sum(
                    rank(p, q - 3 * i) - rank(p, q - 4 * i) for i, p in enumerate(big)
                )
            return v

        def inner(q):
            return sum(rank(p, q if free else q - i) for i, p in enumerate(small))

        q = m + theta * (o - b)
        lo, f = divmod(q, 1)
        v = round(q - F(7 * s, 10) - F(b, 2) - int(not free))
        O = (1 - f) * outer(lo) + f * outer(lo + 1)
        y = inner(v)
        slope = inner(v + 1) - y
        assert 0 < slope <= R
        loss = O - y - (q - v) * slope
        base0 = dim * A * (m + theta * o) - cost - n * loss + R * D
        return dim, R, base0, slope

    minima = [[], []]
    checks = 0
    for s in range(top):
        for r in range(int(s > 0), s + 1):
            # No positive-degree factors. The content pays at most delta-D.
            if not r:
                for a in (0, height - 1):
                    dim, R, val, t = line(0, a, 0, 0, True)
                    gap = val + 3 * D * (R - t)
                    assert gap > 0
                    checks += 1
                    minima[1].append((gap / (m * dim), 0, 0, a, 0, 0, 0))
                continue
            j = (0, 1, 1, 2, 2, 3, 4, 5, 5, 6, 7, 7, 8)[r]
            C = min(F(A, 2 * j), F(n, 2 * max(1, r - 1)))
            assert 0 < C and C * 2 * (r - 1) <= n
            o = (s - 1) // 2 if r <= 4 else 1
            for a in (s, height - 1):
                for b in range(s - r + 1):
                    for free in (False, True):
                        dim, R, val, t = line(s, a, b, o, free)
                        # For c >= 1 the gap increases with c by n*(R-t).
                        for c in (0, 1):
                            for e in range(r + 1):
                                if free and not c and e in (0, r):
                                    continue
                                discr = e * (e - 1) + int(free and not c)
                                credit = (
                                    D * r + n * c + C * (discr - F(D * r * (r - 1), n))
                                )
                                gap = val + R * credit - n * t * (e + b + c)
                                assert gap > 0, (s, r, a, b, c, e, free, gap)
                                checks += 1
                                minima[free].append((gap / (m * dim), s, r, a, b, c, e))
        print(
            "degree",
            s,
            "cumulative tests",
            checks,
            "ranks",
            rank.cache_info().currsize,
            flush=True,
        )
    assert checks == 12378 and rank.cache_info().currsize == 29243
    assert [min(row)[0] // 1 for row in minima] == [1737809, 54065]
    for vals in minima:
        v, *args = min(vals)
        print("floor and attaining parameters", v // 1, args)


def stages():
    specs = [
        ("Primary", 68, 2600, 38, 10, (21, 18, 35, 116), []),
        (
            "Bridge",
            84,
            3100,
            46,
            12,
            (26, 22, 43, 143),
            [(1651, 1, 3), (70, 70, 3), (7, 7, 19)],
        ),
        ("Early", 170, 5000, 94, 23, (), [(751, 1, 3), (29, 29, 3), (4, 4, 10)]),
        ("Middle", 1400, 600000, 784, 196, (), [(2, 2, 5), (14, 14, 3)]),
        ("Last", 6000, 40000000, 3360, 840, (), [(8, 8, 4)]),
    ]
    for (name, q, h, w, l, extra, corners), v_cap in zip(
        specs, (92, 114, 231, 1906, 8172), strict=True
    ):
        v = (q * A - 1) // D
        assert v == v_cap
        N, T, R = (base.small if extra else base.ordinary)(q, h, v, w, l, *extra)
        assert N == base.pop(h, v, w, l, *extra)
        gain = q * A * N - D * T - n * R
        losses = [0]
        for h0, d0, w0 in corners:
            debit = 0
            for i in range(1, min(l, w // w0, h // h0) + 1):
                d = max(4, d0) if name == "Bridge" else d0
                newv = (q * A - 1 - i * D * d - (i - 1) * (A - D)) // D
                tail = tuple(
                    a - i * b
                    for a, b in zip(extra, (2, 1, 3, d0)[: len(extra)], strict=True)
                )
                debit += (A - D) * base.pop(h - i * h0, newv, w - i * w0, l - i, *tail)
            losses.append(debit)
        print(name, v, gain - max(losses), (gain - max(losses)) // (q * N), flush=True)
        assert gain > max(losses)


def index_four():
    cap = (10**9, 27250, 9700, 2100)

    def data(p):
        box, rows = base.space(*p)
        I = base.count(box + [(1, p[2])], rows + [(base.r - base.index).b()])
        return (*base.moments(*p), I)

    N, J0, I = data(cap)
    for d, b, slope in zip(
        range(2, 8), (3, 3, 3, 4, 5, 5), (778, 758, 737, 715, 695, 670), strict=True
    ):
        vals = []
        for h in (d, height):
            small = tuple(x - y for x, y in zip(cap, (h, d, 4, 1), strict=True))
            R, T, i = data(small)
            dim = N - R
            assert dim > 0 and R >= slope * dim
            q = 19900 if d == 6 else 20000
            for g in range(d + 5):
                z = q + slope * (b - g)
                loss = base.rank(z, *cap) - base.rank(z - g, *small)
                val = (
                    dim * ((q + slope * b) * A - slope * (A - D))
                    + (R - slope * dim) * max(d, 4) * D
                    - D * (J0 - T)
                    + 2 * (I - i - 4 * R)
                    - n * loss
                )
                assert val > 0 and z > 0 and loss >= 0
                vals.append((val // (q * dim), h, g))
        print("index four", d, min(vals), flush=True)


def prices():
    tau = F(k * n, A)
    b1 = 2 * tau + 1
    b2 = 3 * tau**2 + b1
    factor = 4 * k**3 + 2 * b2
    a, b, c = 2600, 92, 40
    v = b * (2 * a - b)
    lower = ceil(
        24 * a
        + v * b1
        + (3 * c * (v - a * c) + c**3) * b2
        + factor * fast.vol((a, b, c), 4)
    )
    G = (1650, 69, 18)

    def charge(l, u):
        l0 = (l[0], l[1], l[2] + 2)
        assert l[0] > l[1] > l[2] + 2 and 7 * l[0] < k and k * l[0] >= n - A + 1
        val = ceil(
            factor
            * fast.diff(lambda y: fast.diff(lambda t: fast.vol(t, 5), y, u), l0, l)
            / 20
        )
        assert val == base.charge(l, u)
        return val

    def section(y, u):
        val = ceil((k + 4) ** 3 * fast.diff(lambda t: fast.vol(t, 4), y, u) / 4)
        assert val == base.plain(y, u)
        return val

    with patch.multiple(base, A=A, factor=factor):
        prefix = [
            lower,
            charge((2600, 92, 38), (3100, 114, 46)),
            charge(G, G),
            charge(G, (5000, 231, 94)),
            charge((height, 28, 9), (600000, 1907, 784)),
        ]
        last = [
            charge((height, 13, 4), (40000000, 8172, 3360)),
            section((height - 1, 6, 2), (10**9 + (height - 1) * 2100, 39850, 11800)),
            section(
                (height - 1, top - 1, 1),
                (H + (height - 1) * layers, V + (top - 1) * layers, W),
            ),
        ]
    tot = sum(prefix) + max(last)
    print(
        "prefix", prefix, sum(prefix), "final", last, "maximum", tot, "slack", B - tot
    )
    assert tot == 126058538842190072057320741063812900405 < B
    print("safe", n - A, "first failure at least", n + 1 - A)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--lattice",
        action="store_true",
        help="Recount every low-jet rank by lattice enumeration",
    )
    args = parser.parse_args()
    prices()
    stages()
    index_four()
    compare(args.lattice)


if __name__ == "__main__":
    main()
