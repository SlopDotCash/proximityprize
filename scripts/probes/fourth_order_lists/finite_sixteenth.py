"""Sixteenth-rate list bound using a finite Taylor graph.

Run with assertions enabled. See docs/research/proximity-gap/finite-sixteenth.md.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: finite_sixteenth.py")


import json
from fractions import Fraction
from functools import cache
from math import ceil

if __package__:
    from . import clipped_rank as cr
    from . import separant_ladder as ladder
    from .finite_taylor_graph import base
    from .triangular_profiles import clipped
else:
    import clipped_rank as cr
    import separant_ladder as ladder
    from finite_taylor_graph import base
    from triangular_profiles import clipped

pc = ladder.pc
N = pc.N
K = N // 16
D = K - 1
A = 204311002
L3, L4 = K + 80, K + 260
ELL = 15
PRIMARY = (1962, 2813, 5943, 414)
EARLY = (1100, 1590, 3355, 235)
MIDDLE = (10805, 15441, 33166, 2135)
LATE = (240000, 351120, 730658, 51480)
CLIP = 300960
EARLY_CAPS = (168, 43)
# Middle total-degree caps by last degree q, beginning at weight 4q.
CAPS = [
    [
        139,
        137,
        135,
        133,
        131,
        129,
        127,
        125,
        122,
        120,
        118,
        115,
        113,
        110,
        107,
        104,
        101,
        98,
        95,
        91,
        88,
        84,
        79,
        75,
        70,
        64,
        58,
        51,
        43,
        35,
        27,
        18,
    ],
    [
        130,
        128,
        126,
        123,
        121,
        119,
        116,
        114,
        111,
        109,
        106,
        103,
        100,
        97,
        94,
        90,
        87,
        83,
        79,
        74,
        69,
        63,
        57,
        50,
        42,
        34,
        26,
        17,
    ],
    [
        120,
        117,
        115,
        113,
        110,
        107,
        105,
        102,
        99,
        96,
        93,
        89,
        85,
        81,
        77,
        72,
        67,
        62,
        55,
        48,
        41,
        33,
        24,
        15,
    ],
    [
        108,
        106,
        103,
        100,
        97,
        94,
        91,
        87,
        84,
        80,
        75,
        70,
        65,
        59,
        53,
        46,
        39,
        31,
        22,
        13,
    ],
    [95, 91, 88, 85, 81, 77, 72, 67, 62, 56, 50, 43, 35, 27, 19, 10],
    [76, 72, 67, 62, 56, 50, 43, 37, 29, 21, 13],
    [47, 41, 34, 27, 19, 11],
]
# Exclude every triple coordinatewise above a listed late test.
CUTS = [
    (73, 27, 2),
    (64, 28, 2),
    (57, 29, 2),
    (51, 30, 2),
    (47, 31, 2),
    (80, 25, 3),
    (69, 26, 3),
    (61, 27, 3),
    (54, 28, 3),
    (48, 29, 3),
    (43, 30, 3),
    (40, 31, 3),
    (37, 32, 3),
    (77, 25, 4),
    (67, 26, 4),
    (58, 27, 4),
    (52, 28, 4),
    (46, 29, 4),
    (42, 30, 4),
    (38, 31, 4),
    (35, 32, 4),
    (66, 26, 5),
    (51, 28, 5),
    (18, 34, 3),
    (18, 33, 4),
]


class PositiveCap(cr.Capped):
    """Only the partition prefix tables enter the positive-order cut."""

    def __init__(self):
        self.m, self.W, self.v, self.c = LATE
        self.tilt = (0, 1, CLIP)
        self.Q = cr.tq.table(self.W + 2, range(1, 5), range(1, 5))
        self.F = self.Q[0]


def early_phase():
    board, data = pc.low.auxiliary(EARLY, A, D)
    m, W, v, c = EARLY
    start = (m * A + W) // D + 1
    assert W < start <= v
    layer = board.count(v, W, c) - board.count(v - 1, W, c)
    refund = layer * (v - start + 1) * (D * (v + start) - 2 * (m * A + W)) // 2
    assert refund > 0
    free = data["surplus"] + refund
    d, w = EARLY_CAPS
    tests = [
        pc.low.tangent.test(board, A, D, free, cut, "ordinary", A - D + 4)
        for cut in ((d + 1, 4, 1), ((w + 4) // 4, w + 1, 1))
    ]
    assert all(row["margin"] > 0 for row in tests)
    data.update(start=start, refund=refund, refunded=free, tests=tests)
    return data


def late_phase(cells):
    board = PositiveCap()
    m, W, v, c = LATE
    assert 0 < c <= W // 4 and 0 < CLIP < W and D * v <= m * (A - 1)
    z, p, u, r = clipped(board, (board.tilt,))
    assert z == board.clipped_count(v, W, c, 0) and 0 <= r <= m * z

    def margin(a, cut):
        surplus = m * a * z - D * p + u - N * r
        return pc.low.tangent.test(board, a, D, surplus, cut, "ordinary", a - D + 4)[
            "margin"
        ]

    tests = []
    for d, w, q in CUTS:
        assert (d, w, q) in cells
        tests.append((margin(A, (d, w, q)), d, w, q))
        cells = [(i, j, h) for i, j, h in cells if j < w or h < q or i < d]
    gap, *cut = min(tests)
    previous = margin(A - 1, cut)
    assert previous <= 0 < gap
    return cells, {
        "support": LATE,
        "clip": CLIP,
        "jets": z,
        "moment": p,
        "weight_moment": u,
        "rank": r,
        "surplus": m * A * z - D * p + u - N * r,
        "tests": len(tests),
        "weakest": min(tests),
        "previous": previous,
    }


@cache
def graph(d, w, q):
    assert 1 <= q and 4 * q <= w <= 4 * d
    if q == 1:
        return pc.ci.fi.volume(4, d, w) * L4**4
    e = max(d, w)
    T = ladder.ladder(e, w, q)
    assert q <= 7 and 4096 <= (1300 - 600) * (e - 1)
    corrected = T * (K + 1300) ** 4 - base(e, w) * (K + 600) ** 4 / 6
    assert 0 < corrected < 10**44
    return min(min(5 * d**5, T) * L4**4, corrected)


# Scale every partition summand to an integer, checking exact divisibility.
SCALE = 20736


@cache
def scaled(d, w, q):
    value = graph(d, w, q) * SCALE
    assert value.denominator == 1
    return int(value)


@cache
def partitions(d, w, q):
    """Maximize over the full set of admissible factor partitions."""
    value = scaled(d, w, q)
    for j in range(1, q // 2 + 1):
        for u in range(4 * j, w - 4 * (q - j) + 1):
            for i in range((u + 3) // 4, d - (w - u + 3) // 4 + 1):
                value = max(value, scaled(i, u, j) + partitions(d - i, w - u, q - j))
    return value


def verify():
    _, W, v, c = PRIMARY
    d0, w0, q0 = v // ELL, W // ELL, c // ELL
    assert K > 10**4 and K < A < N and 6 * A >= N and 10 * (A - K) >= N
    assert 8 * (A - K) >= N and 8**3 + 8**2 + 8 - 3 <= 600 and 4096 * 10**44 < 2**250
    assert ELL**3 <= 54 * (ELL - 3) ** 2
    assert K + 1300 < pc.tc.BUDGET
    max_level = max(2 * v, 2 * W, *(max(s[1:3]) for s in (EARLY, MIDDLE, LATE)))
    assert max_level <= K - 2600
    minimum, first = pc.primary(PRIMARY, ELL, D)
    assert minimum <= A
    first.update(
        minimum=minimum,
        actual_margin=PRIMARY[0] * A - first["cutoff"] - (ELL - 1) * (A - D + 4),
    )
    assert first["actual_margin"] >= 0
    early = early_phase()
    cells, middle = pc.auxiliary(MIDDLE, A, D, CAPS)
    dmax, wmax, qmax = map(max, zip(*cells, strict=True))
    assert dmax <= EARLY_CAPS[0] <= d0 and wmax <= EARLY_CAPS[1] <= w0 and qmax <= q0
    cells, late = late_phase(cells)
    checks = pc.guards(v, W, ELL, dmax, range(wmax + 1))
    B = Fraction(K * N, A)
    K2 = 4 * B**2 + 2 * B + 1
    factor = 4 * L3**3 + K2
    small = pc.vol(4, v, W) * K2

    def leading(V, T):
        return pc.vol(3, V, T + 1) * factor + pc.vol(2, V, T + 1) * K2

    def proper(V, T):
        assert 24 * V >= 25 * (T + 1)
        return Fraction(pc.phi288(V, T + 1, V, T, V, T), 288) * factor

    singular = leading(d0, w0) + proper(d0, w0)

    @cache
    def outside(d, w):
        V, T = 2 * v // ELL - 2 * d, 2 * W // ELL - 2 * w
        return leading(V, T), proper(V, T)

    @cache
    def deletion(s, t, support):
        assert s >= 0 and t >= 0
        if t < 4:
            return 0
        s = max(s, t + 1)
        return 4 * L3**3 * pc.ci.second(4, s, t + 1, s, t, support[2], support[1])

    def price(d, w, q):
        term = Fraction(partitions(d, w, q), SCALE) if q else 0
        parts = (
            small,
            *outside(d, w),
            singular,
            deletion(d0 - d, w0 - w, EARLY),
            deletion(EARLY_CAPS[0] - d, EARLY_CAPS[1] - w, MIDDLE),
            deletion(dmax - d, wmax - w, LATE),
            term,
        )
        assert min(parts) >= 0 and max(parts) < pc.tc.BUDGET
        return sum(parts), (d, w, q), parts

    cases = [price(*cell) for cell in cells]
    worst, where, parts = max(cases)
    ceiling = ceil(worst)
    assert ceiling <= pc.tc.BUDGET
    return {
        "primary": first,
        "early": early,
        "middle": middle,
        "late": late,
        "gain": 204347883 - A,
        "max_level": max_level,
        "checks": checks,
        "cells": len(cells),
        "agreements": A,
        "first_failure_floor": N - A + 1,
        "maximizer": where,
        "parts": list(map(ceil, parts)),
        "ceiling": ceiling,
        "slack": pc.tc.BUDGET - ceiling,
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(verify(), sort_keys=True))
