#!/usr/bin/env python3
"""Exact integer and rational comparisons for mca-residual-quotient.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import permutations
from math import ceil, comb

assert __debug__
s = F(14049, 20000)
R = F(1, 2)
H = 300_000_000
J = 200
VARS = [
    (2, 2, 3, 250, 115),
    (2, 3, 4, 250, 110),
    (2, 4, 5, 250, 105),
    (2, 5, 6, 250, 100),
    (2, 6, 8, 250, 90),
    (2, 8, 10, 350, 100),
    (2, 10, 14, 500, 90),
    (2, 14, 19, 500, 70),
    (2, 19, 23, 500, 60),
    (3, 3, 10, 250, 70),
    (3, 10, 17, 250, 55),
    (3, 17, 23, 500, 55),
]
DISC = (0, 0, 1, 3, 7, 12, 18)


def cone(w):
    u = max(0, ceil(2 * w))
    return comb(u + 1, 2) * w - comb(u + 1, 3), (2 * w - 1) * comb(u + 1, 3) - 3 * comb(
        u + 1, 4
    )


@cache
def source(w, h, B):
    a, b = cone(w)
    c, d = cone(w - R * (h + 1))
    assert 2 * w <= B
    return (B + 1) * (a - c) - b + d + (h + 1) * c


@cache
def rank(q, h, B):
    if q <= 0:
        return 0
    assert q + h <= B
    length = 1 + min(h, (q - 1) // 2)

    # Newton summation of the first moment in total jet degree.
    def term(i):
        k = q - 2 * i
        return 3 * k * (h - i + 1) * (h + i) + 3 * h * k * (k - 1) + k * (k * k - 1)

    a, b, c, d = map(term, range(4))
    t = (
        a * length
        + (b - a) * comb(length, 2)
        + (c - 2 * b + a) * comb(length, 3)
        + (d - 3 * c + 3 * b - a) * comb(length, 4)
    )
    n = (
        length * q * (2 * h + q + 1)
        - (6 * q + 4 * h + 2) * comb(length, 2)
        + 8 * (2 * comb(length, 3) + comb(length, 2))
    ) // 2
    assert t % 6 == 0
    return n * (B + 1) - t // 6


def count(w, h, B):
    b = ceil(2 * w)
    assert h < b <= B
    return (
        (h + 1) * (b * (B + 1) - b * (b - 1) // 2)
        - (B + 1) * h * (h + 1) // 2
        + h * (h + 1) * (h - 1) // 6
    )


def phi(o, j):
    return max(o - 1 - j, int(o > j))


def discriminant():
    terms = Counter()
    for perm in permutations(range(7)):
        ix = [j - i for i, j in enumerate(perm[:3])] + [
            j - i + 1 for i, j in enumerate(perm[3:])
        ]
        if min(ix[:3]) < 0 or min(ix[3:]) < 1 or max(ix) > 4:
            continue
        c = (-1) ** sum(x > y for i, x in enumerate(perm) for y in perm[i + 1 :])
        for j in ix[3:]:
            c *= j
        terms[tuple(sorted(ix))] += c
    mon = [t[:-1] for t, c in terms.items() if c and t[-1] == 4]
    assert len(mon) == sum(bool(c) for c in terms.values()) == 16
    assert all(len(t) == 6 and sum(t) == 12 for t in mon)
    for o, d in enumerate(DISC):
        assert min(sum(phi(o, j) for j in t) for t in mon) >= d


def residual(b, w):
    return (2 * b - 2) * w - (b * b - 1) * R


def uniform(h, lo, hi, mean):
    # Average order bounded by an affine function of weight on [lo,hi].
    r = 2000
    values = []
    for j in [0, J]:
        base = rank(r, h, H) - rank(r, h - 1, H - j)
        inc = rank(r, h - 1, H - j) - rank(r - 1, h - 1, H - j)
        assert inc > 0
        for o in range(24):
            assert rank(r, h, H) - rank(r - o, h - 1, H - j) <= base + o * inc
        for w in (lo, hi):
            val = (
                source(r * s, h, H)
                - source(r * s - w, h - 1, H - j)
                - base
                - inc * mean(w)
            )
            assert val > 0, (lo, hi, h, w, j, val)
            values.append(val / inc)
    return min(values)


def small_value_degree():
    # D = twice last charge, E = misses plus last two charges,
    # F = a times misses plus zeroth charge, G uses the residual.
    cases = []
    for b in range(1, 6):
        for a in range(min(4, b)):
            if b <= 2 and a == 0:
                runs = [("D", 100 * b + 100)]
            elif b <= 3 and a >= 1:
                runs = [("E", 300)]
            elif (b, a) == (4, 2):
                runs = [("E", 400), ("F", 400)]
            elif (b, a) == (4, 3):
                runs = [("E", 400)] * 3 + [("G", 400)]
            elif (b, a) == (5, 3):
                runs = [("G", 500)]
            else:
                runs = [("F", 300 if b < 5 else 500)]
            for idx, (mode, h) in enumerate(runs):
                lo = b * R + idx * R / len(runs)
                hi = lo + R / len(runs)
                vals = []
                for o in range(b + 2):
                    for e in range(1 + int(o >= 2)):
                        for x in (0, 1):
                            I = o * o - e * (o + 1)
                            v = [max(phi(o, a), x * phi(o, k)) for k in range(a + 1)]
                            miss = 1 - x
                            expr = {
                                "D": 2 * v[-1],
                                "E": miss + sum(v[-2:]),
                                "F": a * miss + v[0],
                                "G": F(
                                    2 * miss + I - (o - e) * x + 2 * (v[0] + v[-1]), 9
                                ),
                            }
                            vals.append(o - expr[mode])
                bias = max(vals)

                def mean(w, mode=mode, a=a, b=b, bias=bias):
                    z = [w - (k + 1) * R for k in range(a + 1)]
                    return (
                        bias
                        + {
                            "D": 2 * z[-1],
                            "E": 1 - s + sum(z[-2:]),
                            "F": a * (1 - s) + z[0],
                            "G": (2 * (1 - s) + residual(b, w) + 2 * (z[0] + z[-1]))
                            / 9,
                        }[mode]
                    )

                cases.append(uniform(h, lo, hi, mean))
    print("small linear cases", len(cases), min(cases))


def quartic():
    for o in range(7):
        for c in range(phi(o, 4), max(o, 1) + 1):
            flag = int((not c and o >= 3) or o >= c + 4)
            for e in range(1 + int(o >= 2)):
                if c == 0 and e and o != 3:
                    continue
                assert 11 * o <= 28 + 9 * c + o * o - e * (o + 1)
            assert o <= F(8, 3) + R * c + (F(5, 2) * c + o * flag) / 3
    print(
        "repeated quartics",
        uniform(
            1000, F(5, 2), 3, lambda w: (28 + 9 * (w - 5 * R) + 9 * w - 25 * R) / 11
        ),
        uniform(
            1000,
            F(5, 2),
            3,
            lambda w: F(8, 3) + R * (w - 5 * R) + (w + F(5, 2) * (w - 5 * R)) / 3,
        ),
    )
    assert all(5 * (o - 4) <= v - 7 for o, v in enumerate(DISC))
    print(
        "large squarefree", uniform(600, F(27, 10), 3, lambda w: 4 + F(6 * w - 16, 5))
    )
    r, h, t = 20000, 5800, 600
    gaps = []
    for j in (0, J):
        costs = []
        for o in range(7):
            q = r - t * phi(o, 3)
            costs.append(rank(q, h, H) - rank(q - o, h - 1, H - j))
        slope = F(costs[4] - costs[3], 4)
        assert slope > 0
        bias = max(c - slope * d for c, d in zip(costs, DISC))
        for k in range(2500, 2700):
            w, u = F(k, 1000), F(k + 1, 1000)
            W = r * s - t * (u - 2)
            gap = (
                source(W, h, H)
                - source(W - w, h - 1, H - j)
                - bias
                - slope * (6 * u - 9)
            )
            gaps.append(gap)
    assert min(gaps) > 0
    print("tilted squarefree", min(gaps))


def degree_six():
    r, t, h = 19078, 262, 10120
    W0 = r * s + F(5 * t, 2)
    for j in (0, J):

        def cost(o, e, j=j):
            q = r + t * (o - e)
            return rank(q, h, H) - rank(q - o, h - 1, H - j)

        base = cost(4, 1)
        slope = F(cost(5, 1) - base, 8)
        for o in range(8):
            for e in range(1 + int(o >= 2)):
                assert cost(o, e) <= base + slope * (o * o - e * (o + 1) - 11)
        K = count(W0, h, H) - count(W0 - 3, h - 1, H - j)
        N = count(r * s - F(7, 2), h - 1, H - j)
        assert slope > K * t > 0 and N > 11 * slope - K * t
        # At most 6h lost per half-step in the slope of the source difference.
        loss = 6 * h * (6 * t + 2) * 3 * t
        gap = source(W0, h, H) - source(W0 - 3, h - 1, H - j) - base - 4 * slope - loss
        assert gap > 0
        print("degree six", j, gap, slope - t * K, N - 11 * slope + K * t)


def large_linear():
    margins = []
    for b in range(7, 23):
        m = (68 * b + 50) // 100
        assert all(
            2 * m * o <= max(0, o * o - o - 1) + 1 + m * (m + 1) for o in range(b + 2)
        )
        margins.append(
            uniform(
                1100,
                b * R,
                (b + 1) * R,
                lambda w, m=m, b=b: (
                    ((2 * b - 1) * w - b * b * R + 1 + m * (m + 1)) / (2 * m)
                ),
            )
        )
    print("large linear", min(margins))


def higher():
    lower = {2: 2, 3: 3}
    for v, lo, hi, h, t in VARS:
        assert lower[v] == lo and hi > lo
        lower[v] = hi
        worst = []
        for j in (0, J):
            top = 0
            for o in range(26):
                q = max(0, 2000 - t * max(o - 1, 0))
                top = max(top, rank(q, h, H) - rank(q - o, h - v, H - j))
            for k in range(512 * lo, 512 * hi):
                w = F(k, 1024)
                W = 2000 * s - t * (w + F(1, 1024) - R)
                gap = source(W, h, H) - source(W - w, h - v, H - j) - top
                worst.append(gap)
        assert min(worst) > 0
        print("higher", v, lo, hi, h, t, min(worst))
    assert lower == {2: 23, 3: 23}


def prices():
    assert 2 * 80000 * 79999 < 2**34 and s - R > F(1, 5)
    assert (16 * s * 2).__floor__() == 22 and (22 * s * 2).__floor__() == 30
    assert 7 * 22 + 3 * 30 <= 250 and 7 * 2200 + 3 * J <= 16000
    for v, b, h, W in [
        (1, 22, 1100, 2000 * s),
        (1, 5, 5800, 20000 * s),
        (1, 6, 10120, 19078 * s + 3 * 262),
        (2, 22, 500, 2000 * s),
        (3, 22, 500, 2000 * s),
    ]:
        d, j = (80000, 303000000) if v == 1 else (20000, 901000000)
        assert v * int(2 * W) + (b - v) * h <= d and v * H + (J - v) * h <= j

    def bound(price, extra):
        return (
            30 * price(250, 16000)
            + 3 * max(price(80000, 303000000), price(20000, 901000000))
            + extra
        )

    a = bound(lambda d, j: 10 * (d - 1) * j, 27600)
    b = bound(lambda d, j: d, 13802)
    elementary = bound(lambda d, j: (6 * d + 1) * j, 41402)
    assert (a, b) == (727192105227600, 261302)
    assert elementary == 436321629521402 < 2**49
    degree = 3 * 200 * 8 * (60 - 8)
    assert 9 * degree // 4 == 561600 and 92 * degree + 600 < 25000000
    assert 561600 * 40000 + 25000000 < 2**35 and a < (2**35 - b) * 40000
    n = 2**30
    assert a + b * n == 1007762991322448 < 2**50
    assert n - ceil(n * s) == 319491879
    print(
        "affine",
        a,
        b,
        "elementary",
        elementary,
        "benchmark",
        a + b * n,
        n - ceil(n * s) + 1,
    )


def main():
    for r, h, j in [(16, 3, 2200), (22, 7, 200)]:
        gain = source(r * s, h, j) - rank(r, h, j)
        assert gain > 0
        print("primary", r, h, j, gain)
    discriminant()
    small_value_degree()
    quartic()
    degree_six()
    large_linear()
    higher()
    prices()


if __name__ == "__main__":
    main()
