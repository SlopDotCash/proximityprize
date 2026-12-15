#!/usr/bin/env python3
"""Exact comparisons for the separant argument at BLS half rate."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import ceil
from unittest.mock import patch

import probe_mca_infinity_determinant as infinity
import probe_mca_pooled_degrees as base
from probe_mca_infinity_determinant import B, D, UNITS, add, dot, graph_vector, k, n

A = 731465906
SECOND = (1335000, 610321, 288319, 169203000000)
V = 1818886

# A digit e stands for one unit of Y-degree of the factor of multiplicity e.
# In increasing order of e, list its diagonal then its pairs with previous digits
# (increasing distinct values). All entries have denominator 1000.
PRICES = {
    "": (),
    "1": (1000,),
    "2": (2000,),
    "11": (500,),
    "3": (2982,),
    "12": (0, 1000, 982),
    "111": (245,),
    "4": (3557,),
    "13": (0, 1982, 575),
    "22": (778,),
    "112": (17, 478, 539),
    "1111": (95,),
    "5": (3701,),
    "14": (0, 2557, 143),
    "23": (0, 982, 719),
    "113": (424, 2407, 0),
    "122": (0, 323, 71),
    "1112": (90, 0, 636),
    "11111": (125,),
    "6": (3377,),
    "15": (0, 2701, 0),
    "24": (0, 1557, 0),
    "114": (500, 3057, 0),
    "33": (197,),
    "123": (0, 0, 0, 575, 0, 143),
    "1113": (212, 1911, 150),
    "222": (0,),
    "1122": (287, 643, 0),
    "11112": (95, 904, 191),
    "111111": (71,),
}


def partitions(left=6, start=1):
    yield ""
    for e in range(start, left + 1):
        for suffix in partitions(left - e, e):
            yield str(e) + suffix


def prices_by_order(key):
    digits = list(map(int, key))
    total = sum(digits)
    factors = sorted(Counter(digits).items())
    diag, pairs = {}, {}
    weights = iter(PRICES[key])
    assert all(v >= 0 for v in PRICES[key])
    for e, a in factors:
        diag[e] = Q(next(weights), 1000)
        for f, _ in factors:
            if f < e:
                pairs[e, f] = pairs[f, e] = Q(next(weights), 1000)
    assert next(weights, None) is None
    for e, a in factors:
        used = max(1, 2 * a - 2) * diag[e]
        used += sum(b * pairs[e, f] for f, b in factors if f != e)
        assert used <= e
    assert Q(3, 2) - Q(A, n) < Q(819, 1000)
    for marks in product(*(range(a + 1) for _, a in factors)):
        m = dict(zip((e for e, _ in factors), marks, strict=True))
        sigma = sum(e * m[e] for e, _ in factors)
        cost = Q(total - 6, 2)
        for e, a in factors:
            cost += diag[e] * (
                m[e] - Q(819, 1000) if a == 1 else m[e] * (m[e] - 1) - Q(a * (a - 1), 2)
            )
            for f, b in factors:
                if f < e:
                    cost += pairs[e, f] * (m[e] * m[f] - Q(a * b, 2))
        assert cost >= -6
        # At an exceptional site T divides the initial form of the separant.
        for v in range(10 - sigma):
            if v:
                yield sigma + v + 1, cost + v
            else:
                for e, a in factors:
                    if 0 < m[e] < a:
                        yield sigma + 1, cost + diag[e]


def signed_seven():
    assert set(partitions()) == set(PRICES)
    cases = [(key, list(prices_by_order(key))) for key in PRICES]
    m, slope = 20400, 730
    for r, cap in enumerate([35200, 35000, 34250, 33600]):
        big = (10**9, 27111, 11709, 1840, 4929, cap)
        N, J = base.moments(*big)
        for h in [7, 631]:
            small = tuple(u - v for u, v in zip(big, (h, 7, 3, 1, 2, 7 + r), strict=True))
            N0, J0 = base.moments(*small)
            R = N - N0
            price = 3300000 if r == 3 else 4000000
            assert R > 0 and n * (N0 - slope * R) >= price * m * R

            def margin(g, extra):
                q = m + slope * (5 - g - extra)
                gap = base.rank(q, *big) - base.rank(q - g, *small)
                assert gap >= 0
                value = (
                    R * ((m + 5 * slope) * A - slope * (A - D))
                    + (N0 - slope * R) * 7 * D - D * (J - J0) - n * gap
                )
                return Q(value, m * R)

            ordinary = min(margin(g, 1) for g in range(11))
            assert ordinary > 6 * price
            exceptional = {g: margin(g, 0) for g in range(2, 11)}
            best = min(
                (exceptional[g] + (3000000 if key == "1112" else price) * cost, key, g)
                for key, orders in cases for g, cost in orders
            )
            print("separant", r, h, int(ordinary), int(best[0]), best[1:], flush=True)
            assert best[0] > 0


def second_order():
    m, W, L, H = SECOND
    assert (m * A - 1) // D == V
    x, j, t, c, r = base.i, base.j, base.ell, base.s, base.c
    rows = [
        c + t - H, j - x, x - t, t + 2 * x - 3 * V + 2 * m,
        x + j - W, x + 2 * j - 3 * L, r - x - j,
    ]
    bill = base.count(
        [(0, W), (0, L), (0, V), (0, H), (1, W), (0, 0)], [f.b() for f in rows]
    )
    direct = 0
    for a in range(W + 1):
        top = min(a, L, W - a, (3 * L - a) // 2)
        end = min(V, 3 * V - 2 * m - 2 * a)
        assert top >= 0 and end >= a
        direct += ((top + 1) * a + top * (top + 1) // 2) * (
            (end - a + 1) * (2 * H + 2 - a - end) // 2
        )
    assert bill == direct
    dims, raw = base.profile(A, SECOND)
    assert dims == (H, V, W, L)
    assert base.second(A, *SECOND, correction=2 * bill) == raw
    assert raw + 2 * bill > 0
    print("index", bill, "corrected surplus", raw + 2 * bill)


def prices():
    original = (1826, 92, 38)
    exit_body = (1154, 51, 15)
    early = (5000, 231, 94)
    middle = (154000, 1907, 784)
    bridge = (2250, 114, 46)
    a, b, c = (1826, 92, 40)
    area = b * (2 * a - b)
    reserve = 24 * a + area * base.b1 + (3 * c * (area - a * c) + c**3) * base.b2
    assert reserve < UNITS
    volume = 3 * c * c * (area - a * c) + Q(7 * c**4, 8)

    def cost(l, u):
        return dot(l, base.vector(l, u))

    prefix = (
        reserve + volume * base.factor + cost(original, bridge)
        + cost(exit_body, exit_body) + cost(exit_body, early)
        + cost((631, 25, 8), middle)
    )
    ordinary = [
        ceil(prefix + fee) for fee in [
            cost((631, 13, 4), (12000000, 8174, 3360)),
            base.plain((630, 5, 2), (1001323000, 37750, 11800)),
            base.plain((630, 10, 1), (1001449000, 50250, 12000)),
            base.rescaled(630, 4),
        ]
    ]
    print("ordinary ceilings", ordinary, flush=True)
    assert max(ordinary) < B

    def up(v):
        return tuple(ceil(z / UNITS) for z in v)

    exit_fee = base.vector(exit_body, exit_body)
    fixed = [
        exit_fee,
        add(exit_fee, base.vector((1148, 45, 12), early)),
        add(exit_fee, base.vector((625, 19, 5), middle)),
        tuple(base.factor * z / 4 for z in base.gradient((a, b, c))),
    ]
    print("fixed", list(map(up, fixed)), flush=True)
    first = []
    for h in (6, 631):
        residual = (1826 - h, 86, 35)
        high = graph_vector(residual, (1950, 92, 38))
        low = graph_vector((1826 - h, 86, 29), bridge)
        assert all(
            0 < y < x for row in [low, *fixed] for x, y in zip(high, row, strict=True)
        )
        first.append((high[0], low[0]))
        bound = UNITS * (1 + dot(up(high), residual) + dot(up(exit_fee), (h, 6, 3)))
        bound += base.rescaled(h, 5)
        print("degree six", h, up(high), up(low), bound, "slack", B - bound, flush=True)
        assert bound < B == 154095187621958656428822154526901524485
    assert first[0] == first[1]


def main():
    from argparse import ArgumentParser
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("This certificate requires assertions")
    theta = Q(k * n, A)
    b1 = 2 * theta + 1
    b2 = 3 * theta**2 + b1
    with patch.multiple(
        base, A=A, ORDER_TWO=SECOND, theta=theta, b1=b1, b2=b2, factor=4*k**3 + 2*b2
    ):
        second_order()
        with patch.object(infinity, "A", A):
            prices()
        base.check(A)
        signed_seven()
        base.signed(minimum=29500)
    print("first failure at least", n - A + 1)


if __name__ == "__main__":
    main()
