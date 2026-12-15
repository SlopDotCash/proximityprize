"""Reuse the same clipping degree for graph and division. See mca-shared-clip.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import pairwise, product
from math import comb

import probe_mca_clipped_volume as c

A = 731805350
early = (8500, 3878, 1848, 3442500)
entry = (78000, 245, 79, 39)


def loss(q):
    """Mixed degree removed, expressed as alpha * (h - v) + beta, with q = 2d."""
    assert q >= 4
    return Q(8 * q**3 - 45 * q**2 + 76 * q - 32, 2), Q(2 * q**4 - 15 * q**3 + 38 * q**2 - 32 * q, 2)


@cache
def mixed(erased):
    return c.mixed(erased)


def line(v, w, a):
    out = [0, 0]
    for (i, j, s, r), z in mixed(w == 2 * a).items():
        out[i] += Q(z * v**j * w**s * a**r, 32)
    return out


def diagonal(h, v, w, a, q, i, j, m):
    """Independent integration for i copies of G, j of DG, m of the terminal body."""
    u = i + j + m
    if j + m == 0:
        return 0

    def layer(r):
        H, V, W = h * u - m - r, v * u - m - r, w * u + j - m - 3 * r
        L = W / 2 if w == 2 * a else a * u + j - 2 * r
        F = (v + 2 * w - q) * u + 2 * j - m - 5 * r
        end = min(V, W, F / 3)
        knots = sorted({0, end} | {x for x in (W / 2, L, W - L, (F - V) / 2) if 0 < x < end})

        def value(x):
            top = min(V, F - 2 * x)
            return 12 * min(x, W - x, L) * ((H - x) ** 2 - (H - top) ** 2)

        return sum(
            (y - x) * (value(x) + 4 * value((x + y) / 2) + value(y)) / 6 for x, y in pairwise(knots)
        )

    return (
        5
        * (j + m)
        * sum(wt * layer(Q(t * (j + m), 4)) for t, wt in enumerate((7, 32, 12, 32, 7)))
        / 90
    )


def controls():
    c.controls()
    tests = 0
    for v, w, a in [(19, 8, 4), (19, 9, 4), (22, 10, 5), (25, 11, 5), (197, 67, 32), (196, 68, 34)]:
        for h in (v, 59646):
            for q in sorted({4, 5, a, 2 * a - 1, 2 * a, min(28, 2 * a)}):
                degree = (
                    sum(
                        (-1) ** (5 - i - j - m) * comb(3, m) * diagonal(h, v, w, a, q, i, j, m)
                        for i, j, m in product(range(2), range(2), range(4))
                    )
                    / 120
                )
                b, slope = line(v, w, a)
                alpha, beta = loss(q)
                assert b + slope * h - alpha * (h - v) - beta == degree
                tests += 1
    print("polarizations", tests)
    assert loss(30) == (88874, 624120)


def setup():
    profiles = [c.uniform(t, A=A) for t in (c.base, early, c.middle, c.late)]
    print("profiles", profiles)
    assert profiles[0][0] == (550000, 1499, 498, 238)
    c.corners(*profiles[1], g=A - c.D)
    cap = c.charges(profiles, [c.P0, c.P1, entry], A=A)
    mid, tail = c.scan(cap, [c.supporting_plane(*row, g=A - c.D) for row in profiles[2:]])
    assert all(
        H <= entry[0] and v <= entry[1] and w < entry[2] and a < entry[3]
        for _, H, v, w, a, _ in mid
    )
    return cap, tail, *profiles[-1]


def cover(cap, tail, C, S):
    counts = Counter()
    worst = (0,)

    def test(h, hi, v, w, a, b, slope, first, last):
        nonlocal worst
        assert 0 <= first <= 2 * a and first <= last <= 2 * w
        alpha, beta = loss(first) if first >= 4 else (0, 0)
        assert slope > alpha
        lo = max(h, 1 + (4 * cap - b - alpha * v + beta) // (slope - alpha))
        if lo > hi:
            counts["direct"] += 1
            return
        mu = v + 2 * w - last
        val = c.volsum(C, lo, v, w, a, mu=mu, A=A)
        if val < S:
            counts["division"] += 1
            worst = max(worst, (val, lo, v, w, a, mu, first, last))
            return
        mid = min((first + last) // 2, 2 * a - 1)
        assert first <= mid < last, (val, S, lo, v, w, a, mu, first, last)
        counts["split"] += 1
        test(h, hi, v, w, a, b, slope, first, mid)
        test(h, hi, v, w, a, b, slope, mid + 1, last)

    for h, hi, v, w, a, _ in tail:
        assert 2 * a <= w and v >= w + 2 * a + 2 and a >= 4
        b, slope = line(v, w, a)
        assert h == max(v, 1 + (4 * cap - b) // slope)
        test(h, hi, v, w, a, b, slope, 0, 2 * w)
    assert counts["division"] + counts["direct"] == len(tail) + counts["split"]
    print(counts)
    print("worst", worst, "slack", S - worst[0])
    assert worst[0] == c.volsum(C, *worst[1:5], mu=worst[5], A=A, replay=True)


if __name__ == "__main__":
    controls()
    cover(*setup())
    print("PASS", c.n - A + 1)
