#!/usr/bin/env python3
"""Verify the half-rate BLS discriminant and signed third-jet comparisons."""

import argparse
from fractions import Fraction as F
from functools import cache
from math import ceil
from unittest.mock import patch

import probe_mca_pooled_degrees as base
from probe_mca_pooled_degrees import B, D, k, n

A = 731381600


def scale(r):
    # The discriminant weights all sites. Its comparison coefficient
    # can differ from the number of marks on a witness.
    return 734500000 if r == 6 else A


ETA = [F(".20")] * 4 + [F(".18"), F(".17"), F(".135"), F(".13")]


def minimum(r, e, extra):
    # Bitmask assignment of columns to the derivative and ordinary rows.
    rows = [(i, 0) for i in range(r - 1)] + [(i, 1) for i in range(r)]

    @cache
    def best(mask):
        if not mask:
            return 0
        shift, der = rows[mask.bit_count() - 1]
        candidates = [999]
        for col in range(2 * r - 1):
            a = col - shift + der
            if mask & (1 << col) and der <= a <= r:
                candidates.append(
                    best(mask ^ (1 << col)) + max(0, e - a, int(extra and a == e))
                )
        return min(candidates)

    return best((1 << (2 * r - 1)) - 1)


def discriminant():
    tests = 0
    for r in range(1, 8):
        for e in range(r + 1):
            for extra in range(1 + int(0 < e < r)):
                assert minimum(r, e, extra) >= e * (e - 1) + extra
                tests += 1
    assert minimum(6, 4, 1) == 13

    def gap(r, j, x):
        rho = F(D, scale(r))
        return (
            rho * (r + x)
            - F((r - 1) * (r + 2 * x) + 2 * j * (j + 1) - 2, 4 * j)
            - max(0, 1 + F(1, 2 * j) - 2 * rho)
        )

    assert 3 * (F(D, A) - F(1, 2)) > ETA[0]
    # The signed d=8 branch uses A at every r. For r=6, check
    # the same j=4 chord with A in place of the tensor coefficient.
    assert 6 * F(D, A) - F(17, 4) > F(".13")
    assert 2 * F(D, A) >= F(9, 8) and F(D, A) >= F(5, 8)
    for r, j in enumerate([1, 1, 2, 3, 3, 4, 5], 1):
        eta = ETA[r]
        assert F(D, scale(r)) >= F(r - 1, 2 * j)
        values = [gap(r, j, F(1, 3) if r == 4 else 0)]
        if r == 4:
            values.extend(gap(4, 2, x) for x in (0, F(1, 3)))
        assert min(values) > eta
        print("discriminant", r, min(values), eta)
    print("Sylvester minima", tests)


@cache
def low(P, cut=None):
    # The fifth coordinate is a positive layer or moment index.
    # The sixth measures the first order gain.
    x, j, t, z, r, u = base.i, base.j, base.ell, base.s, base.c, base.r
    H, V, W, J, X, L = P
    box = [(0, W), (0, J), (0, V), (0, H)]
    caps = [t + z - H, j - x]
    limits = [
        x + u - t,
        t + 2 * (x + u) - V - 2 * X,
        x + u + j - W,
        x + u + 2 * j - 3 * L,
    ]
    if cut is None:

        def size(bound, extra):
            return base.count(
                box + [bound, (0, 0)], [v.b() for v in caps + limits + extra]
            )

        return size((0, 0), []), size((1, V), [r - t]), size((1, W), [r - x - j])
    # Count all feasible gains u, less those with u+1 still feasible.
    # The rank condition in both terms is tested at u.
    discard = [r - u, r + j - J, r + u + 2 * j - W, 2 * r + u + 3 * j - 3 * L]

    def truncation(b):
        rows = (
            caps
            + [v + y * b for v, y in zip(limits, (1, 2, 1, 1), strict=True)]
            + [r - cut + t - x + u]
        )
        return base.count(
            box + [(1, cut), (0, W)], [v.b() for v in rows], [v.b() for v in discard]
        )

    return truncation(0) - truncation(1)


def sums(rows):
    vals = [(a, b + l * a, c + 3 * l * a) for l, (a, b, c) in enumerate(map(low, rows))]
    return tuple(map(sum, zip(*vals, strict=True)))


def tensor():
    m, H, V, W, J, X = 12100, 4 * 10**10, 16484, 5532, 2613, 4384
    big = [
        (H - 660 * l, V - 7 * l, W - 3 * l, J - 2 * l, X - 3 * l, J - 2 * l)
        for l in range(19)
    ]

    def small(s, a):
        return [(h - a, v - s, *rest) for h, v, *rest in big[1:]]

    N, T, I = sums(big)

    @cache
    def outer(q):
        return sum(
            low(v, q) - low(v, q - 3 * l) + low(v, q - 4 * l) for l, v in enumerate(big)
        )

    def inner(rows, q):
        return sum(low(v, q - l) for l, v in enumerate(rows))

    gaps = []
    for s in range(7):
        frozen = sums(small(s, 659))[0]
        theta = F(frozen, N - frozen)
        for a in (s, 659):
            rows = small(s, a)
            R, t, i = sums(rows)
            bdim = N - R
            assert bdim > 0 and 0 < theta * bdim <= R
            # Interpolate the entire local inequality between b=0 and the
            # largest possible b for this squarefree degree.
            for r in range(int(s > 0), s + 1):
                eta = ETA[r]
                for b in sorted({0, s - r}):
                    q = m - theta * b
                    lo, part = divmod(q, 1)
                    assert lo >= 10
                    value = (1 - part) * outer(lo) + part * outer(lo + 1)
                    x = m - round(theta * b) - 5
                    baseline = inner(rows, x)
                    slope = inner(rows, x + 1) - baseline
                    for g in (0, 10):
                        loss = value - baseline - slope * (q - g - x)
                        margin = (
                            m * A * bdim
                            - D * (T - t)
                            + 2 * (I - i - 3 * R)
                            + R * D
                            + R * scale(r) * (g - b - 1 + eta)
                            - n * loss
                        )
                        assert margin > 0, (s, a, g, b, margin)
                        gaps.append((margin, margin / (m * bdim)))
    print(
        "tensor",
        low.cache_info().currsize,
        len(gaps),
        min(x // 1 for x, y in gaps),
        min(y // 1 for x, y in gaps),
        flush=True,
    )


def signed():
    def index(*caps):
        box, rows = base.space(*caps)
        return base.count(box + [(1, caps[2])], rows + [(base.r - base.index).b()])

    profiles = [
        (2, 3, 778),
        (3, 3, 758),
        (4, 3, 737),
        (5, 4, 715),
        (6, 5, 695),
        (7, 5, 670),
        (9, 7, 765),
        (10, 8, 740),
        (11, 8, 715),
    ] + [(8, 6, a) for a in [749, 748, 746, 742]]
    m = 20000
    for d, b, slope in profiles:
        folded = 0
        if d < 8:
            w = 4
            big = (10**9, 27250, 9700, 2100)
        elif d == 8:
            w = 3
            folded = [749, 748, 746, 742].index(slope)
            big = (
                10**9,
                27111,
                11709,
                1840,
                4929,
                [35200, 35000, 34250, 33600][folded],
            )
        else:
            w = 3
            big = (10**9, 27250, 12000, 2300, 4800)
        N, J = base.moments(*big)
        I = index(*big)
        margins = []
        for h in (d, 660):
            small = tuple(
                u - v
                for u, v in zip(
                    big, [h, d, w, 1, 2, 8 + folded][: len(big)], strict=True
                )
            )
            N0, J0 = base.moments(*small)
            gain = 2 * (I - index(*small) - w * N0)
            dim = N - N0
            assert dim > 0 and gain > 0 and N0 >= slope * dim
            extra = 24 if d == 8 and folded in (1, 2) else 0
            contact = slope - extra
            for g in range(d + w + 1):
                for rep in (0, 6) if extra else (0,):
                    q = m + contact * (b - g) + extra * (3 - rep)
                    gap = base.rank(q, *big) - base.rank(q - g, *small)
                    assert q > 0 and gap >= 0
                    val = (
                        gain
                        + dim * ((m + b * contact + 3 * extra) * A - contact * (A - D))
                        + (N0 - slope * dim) * D * max(d, 4)
                        - D * (J - J0)
                        - n * gap
                        + dim * extra * (D + A * (g - rep - 1 + F(".13")))
                    )
                    margins.append((val // (m * dim), g, h, rep))
                    assert val > 0, (w, d, slope, h, g, rep, val)
        print("signed", w, d, slope, min(margins), flush=True)


def stages():
    for name, m, H, W, L, tail, corners in [
        ("Primary", 68, 2100, 38, 10, (21, 18, 35, 116), []),
        (
            "Bridge",
            84,
            2250,
            46,
            12,
            (26, 22, 43, 143),
            [(1401, 1, 3), (60, 60, 3), (6, 6, 17)],
        ),
        ("Early", 170, 5100, 94, 23, (), [(661, 1, 3), (26, 26, 3), (3, 3, 9)]),
        ("Middle", 1400, 400000, 784, 196, (), [(2, 2, 5), (14, 14, 3)]),
        ("Last", 6000, 30000000, 3360, 840, (), [(8, 8, 4), (12, 12, 3)]),
    ]:
        V = (m * A - 1) // D
        N, J, R = (base.small if tail else base.ordinary)(m, H, V, W, L, *tail)
        assert N == base.pop(H, V, W, L, *tail)
        net = m * A * N - D * J - n * R
        losses = [0]
        for h, d, w in corners:
            loss = 0
            for r in range(1, min(L, W // w, H // h) + 1):
                v = (
                    m * A
                    - 1
                    - D * r * (max(d, 4) if name == "Bridge" else d)
                    - (r - 1) * (A - D)
                ) // D
                shift = tuple(
                    z - r * y
                    for z, y in zip(tail, (2, 1, 3, d)[: len(tail)], strict=True)
                )
                loss += (A - D) * base.pop(H - r * h, v, W - r * w, L - r, *shift)
            losses.append(loss)
        print(name, V, net - max(losses), flush=True)
        assert net > max(losses)


def prices():
    theta = F(k * n, A)
    b1 = 2 * theta + 1
    b2 = 3 * theta**2 + b1
    factor = 4 * k**3 + 2 * b2
    a, b, c = 2100, 92, 40
    v = b * (2 * a - b)
    lower = ceil(
        24 * a
        + v * b1
        + (3 * c * (v - a * c) + c**3) * b2
        + factor * (3 * c * c * (v - a * c) + F(7 * c**4, 8))
    )
    z = (1400, 59, 16)
    with patch.multiple(base, A=A, factor=factor):
        prefix = lower + sum(
            base.charge(y, u)
            for y, u in [
                ((2100, 92, 38), (2250, 114, 46)),
                (z, z),
                (z, (5100, 231, 94)),
                ((660, 25, 8), (400000, 1907, 784)),
            ]
        )
        amounts = [
            base.charge((660, 13, 4), (30000000, 8174, 3360)),
            base.plain((659, 6, 2), (10**9 + 659 * 2100, 39850, 11800)),
            base.plain((659, 10, 1), (10**9 + 659 * 2300, 50250, 12000)),
            base.plain((659, 6, 1), (4 * 10**10 + 659 * 18, 16484 + 6 * 18, 5532)),
        ]
    print(
        "prices",
        prefix,
        amounts,
        prefix + max(amounts),
        "first failure at least",
        n + 1 - A,
    )
    assert prefix + max(amounts) < B


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions to check these certificates")
    discriminant()
    prices()
    stages()
    signed()
    tensor()


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    main()
