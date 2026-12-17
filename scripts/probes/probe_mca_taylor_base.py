#!/usr/bin/env python3
"""Reprice regular MCA terminal comparisons using the written Taylor base proof."""

import argparse
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import ceil

import probe_pp26_eighth as e
import probe_sixteenth_scaled_windows as windows


def volume(h, d, w, last=None):
    """216 times normalized volume."""
    assert h >= d >= w >= 0
    p = 360 * (2 * h * d - d * d) * w**3 - 330 * h * w**4 + 85 * w**5
    if last is None:
        return p
    assert w >= 3 * last >= 0
    return p - volume(h - last, d - last, w - 3 * last)


def phi(*vectors):
    assert len(vectors) == 5
    val = 0
    for i in range(1, 6):
        for terms in combinations(vectors, i):
            val += (-1) ** (5 - i) * volume(*map(sum, zip(*terms, strict=True)))
    return Fraction(val, 216 * 120)


def formula(h, d, w, a):
    assert h > d >= w + 2 and 6 <= w <= 8 and a in (1, 2)
    g, s, r, u = (h, d, w), (h - 1, d - 1, w - 3), (h, d, w + 1), (h - 1, d - 1, w - 2)
    if a == 1:
        g, s, r, u = (*g, 1), (*s, 0), (*r, 2), (*u, 1)
        return phi(g, u, u, u, u), phi(g, s, r, u, u)
    return phi(g, u, u, u, u) + phi(g, s, u, u, u), phi(
        g, s, r, u, tuple(2 * x for x in u)
    )


@cache
def affine(k, d, w, a):
    # P5 is affine in H, so both polarizations are affine in height.
    def raw(h):
        t, j = formula(h, d, w, a)
        return (k + 2) ** 4 * t - (k - a - 1) ** 4 * j / 6

    start = raw(d + 1)
    step = raw(d + 2) - start
    assert start > 0 and step > 0 and raw(1350) == start + (1349 - d) * step
    return start, step


def reprice(k, agreement, h, d, w, a, old):
    if not (h > d >= w + 2 and 6 <= w <= 8 and a in (1, 2)):
        return old
    q = (k - 3 + 2) // 3
    if (k + 2 - q) * (h - 1) < e.n - agreement + 1:
        return old
    assert 3 * q >= k - a - 1 and q < k and 7 * h < k
    start, step = affine(k, d, w, a)
    return min(old, ceil(start + (h - d - 1) * step))


def population(h, d, w, last=None):
    """Count actual lattice points, summing the three inner slots in closed form."""
    assert h >= d >= w >= 0
    r = 0
    for ell in range(1 + (w // 3 if last is None else last)):
        for j in range(1 + (w - 3 * ell) // 2):
            # i ranges from 0 to m-1. Jet degree after choosing i,j,ell
            # leaves d-i-j-ell+1 choices of U0, and Z fills the remaining height.
            m = w - 3 * ell - 2 * j + 1
            x, y = d - j - ell + 1, 2 * h - d - j - ell + 2
            r += (
                m * x * y
                - (x + y) * (m * (m - 1) // 2)
                + m * (m - 1) * (2 * m - 1) // 6
            )
    assert r % 2 == 0
    return r // 2


def difference(scale, body, *directions):
    # Exact backward differences on a common translate in the chamber.
    value = 0
    for i in range(6):
        for subset in combinations(directions, i):
            point = tuple(
                scale * (16 * x - sum(v[j] for v in subset)) for j, x in enumerate(body)
            )
            value += (-1) ** i * population(*point)
    assert value == scale**5 * phi(*directions)
    return value


def check_covers():
    for w in range(6, 9):
        h, d = w + 4, w + 2
        g, s, r, u = (
            (h, d, w),
            (h - 1, d - 1, w - 3),
            (h, d, w + 1),
            (h - 1, d - 1, w - 2),
        )
        two = tuple(2 * x for x in u)
        difference(6, u, g, s, r, u, two)
        difference(6, u, g, u, u, u, u)
        difference(6, u, g, s, u, u, u)
        g, s, r, u = (*g, 1), (*s, 0), (*r, 2), (*u, 1)
        difference(2, u, g, s, r, u, u)
        difference(2, u, g, u, u, u, u)
    print("15 independent fifth differences on scales 2 and 6")


def controls():
    check_covers()
    for k, agreement, h, d, w, a, t, j, price in [
        (
            2**27,
            e.A,
            274,
            9,
            6,
            1,
            Fraction(3573025, 8),
            Fraction(4386521, 8),
            115282718335872448338277821101482534223,
        ),
        (
            2**26,
            213630000,
            458,
            20,
            7,
            2,
            Fraction(524715875, 72),
            Fraction(250680410, 27),
            116427353016181800195975831607471290029,
        ),
        (
            2**26,
            213600000,
            456,
            20,
            7,
            2,
            Fraction(522365035, 72),
            Fraction(249557324, 27),
            115905731404308491931513742811125910829,
        ),
    ]:
        assert formula(h, d, w, a) == (t, j)
        assert reprice(k, agreement, h, d, w, a, 10**50) == price
        print("T,J,fee", h, d, w, a, t, j, price, flush=True)


def eighth():
    e.controls()
    tests, caps = e.uniform()
    rows = e.profiles()

    @cache
    def cost(h, d, w, a):
        raw = e.c.single(e.k, e.A, h, d, w, a)
        return e.prefix((h, d, w)) + reprice(e.k, e.A, h, d, w, a, raw)

    @cache
    def limit(d, w, a):
        good = [h for h in range(d, 561) if cost(h, d, w, a) <= e.B]
        top = max(good, default=d - 1)
        assert good == list(range(d, top + 1))
        return top

    assert limit(9, 6, 1) == 342
    assert cost(342, 9, 6, 1) <= e.B < cost(343, 9, 6, 1)
    print("first excluded height", 343, cost(343, 9, 6, 1))
    fees = []
    comparisons = 0
    for name, row in rows.items():
        for z in (2, 3) if row[:2] == (6, 1) else (None,):
            count, boundary, fee = e.signed(name, row, z, limit=limit)
            if (name, z) == ("E1", 2):
                val, denominator, fewer = boundary
                assert val // denominator == 193 and fewer > 0
                print("limiting numerator/denominator/one fewer mark", boundary)
            comparisons += count
            fees.append(fee)
    print("signed comparisons", comparisons)
    assert comparisons == 12384
    counts, peak = e.coverage(rows, tests, caps, fees, cost=cost, limit=limit)
    assert counts == [58239, 59251, 0]
    assert peak == (154078578464249894239121823796190074505, "direct 539 9 5 1")


def sixteenth(scaled):
    c = windows.c
    if scaled:
        windows.configure(213600000)
    else:
        c.A = 213630000
        c.configure_graded()
    c.controls()
    c.signed_intervals()
    caps = c.check_uniform()
    if scaled:
        assert all(
            x >= y for x, y in zip(caps["early"], caps["early_height"], strict=True)
        )
        rows = {r[0]: r[-1] for r in c.UNIFORM}
        assert rows["early_height"] + rows["early"] == c.trans(2200, 85, 24)
        assert rows["early_height"][0][0] > c.g2[0]
    print("old peak direct", c.interval_graph(c.LOW_START - 1, 20))
    c.finish(caps, direct_bound=reprice)
    for args in c.COUNT_CASES:
        assert c.count(*args) == c.alternative_population(*args)
    print("independent checks", len(c.POPULATION_CASES), len(c.COUNT_CASES))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("profile", choices=["controls", "eighth", "graded", "scaled"])
    profile = parser.parse_args().profile
    controls()
    if profile == "eighth":
        eighth()
    if profile in ("graded", "scaled"):
        sixteenth(profile == "scaled")
