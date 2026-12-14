"""Isolated Taylor solutions at the two lowest sponsor rates.

All five rank tables are regenerated. Run with assertions enabled.
See docs/research/proximity-gap/isolated-low.md for the geometric inputs.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: isolated_low.py")


import json
from fractions import Fraction
from functools import cache
from math import ceil

if __package__:
    from . import separant_caps as sc
else:
    import separant_caps as sc

ci, tc, tangent, N = sc.ci, sc.tc, sc.tangent, sc.N
# Denominator, target agreements, primary, transition weight, small auxiliary,
# surviving degree caps in weights starting at 4q. At eighth rate the small
# auxiliary stops one degree earlier than the final table at (q,w)=(3,16).
PROFILES = (
    (
        8,
        311056383,
        (2352, 2799, 5399, 442, 30, 51),
        38,
        (11035, 13030, 25681, 1827),
        (
            (63, 61, 59, 57, 55, 53, 50, 47, 45, 41, 37, 33, 28, 21, 14, 6),
            (54, 51, 49, 46, 43, 40, 36, 32, 26, 20, 13),
            (41, 37, 33, 28, 23, 17, 9),
            (15, 8),
        ),
    ),
    (
        16,
        204768720,
        (1962, 2813, 5921, 414, 22, 58),
        41,
        (10805, 15441, 33166, 2135),
        (
            (
                96,
                94,
                92,
                90,
                88,
                85,
                83,
                80,
                78,
                75,
                72,
                69,
                66,
                62,
                58,
                54,
                48,
                43,
                36,
                28,
                20,
                11,
            ),
            (86, 84, 82, 79, 77, 74, 71, 68, 64, 61, 57, 52, 47, 41, 35, 27, 19, 10),
            (75, 72, 69, 66, 63, 59, 55, 50, 45, 39, 32, 25, 17, 8),
            (59, 55, 51, 46, 41, 35, 28, 20, 12),
            (32, 26, 19, 11),
        ),
    ),
)


@cache
def graph(d, w, q):
    assert 1 <= q and 4 * q <= w <= 4 * d
    if q == 1:
        return ci.fi.volume(4, d, w)
    extended = ci.quadratic(d, w)
    if q == 2:
        return min(sc.separant(d, w), extended)
    return extended


@cache
def partitions(d, w, q):
    """Sum over constituents and maximize over all degree partitions."""
    value = graph(d, w, q)
    for j in range(1, q // 2 + 1):
        for u in range(4 * j, w - 4 * (q - j) + 1):
            for i in range((u + 3) // 4, d - (w - u + 3) // 4 + 1):
                value = max(value, graph(i, u, j) + partitions(d - i, w - u, q - j))
    assert value >= 0
    return value


def auxiliary(support, A, D):
    m, W, v, c = support
    assert 0 < c <= W // 4 and max(m, 2 * W + v + 1) < tc.BUDGET
    # The signed initial width undercounts some empty columns.
    assert m * A < D * v
    board = tc.cc.board(m, W, v, c)
    z, p, u = tc.moments(board)
    assert z == board.count(v, W, c)
    surplus = m * A * z - D * p + u - N * board.r
    return board, {
        "support": support,
        "jets": z,
        "moment": p,
        "weight_moment": u,
        "rank": board.r,
        "surplus": surplus,
    }


def verify(den, A, primary, t, small, caps):
    k = N // den
    D = k - 1
    B = Fraction(k * N, A)
    assert 6 <= k < A < N and 0 < A - D < N // 4
    m, W, v, _, ell, b = primary
    first = tangent.primary_source(primary, A, D)
    d0, w0, q0 = first["degree_caps"]
    M = first["delta_cap"]
    assert max(M + 4, k + 3) < tc.BUDGET
    assert 0 <= first["contact"] < m - ell + 1
    board, data = auxiliary(small, A, D)
    gamma = A - D + 4
    theta = 2 * gamma - 1
    h = 3
    cap = (board.m * A - h * (M + theta) - M) // D
    assert min(cap, board.v - h * d0, board.W - h * w0, board.c - h * q0) > 0
    recovery = [
        board.count(min(board.v - j * d0, cap), board.W - j * w0, board.c - j * q0)
        for j in range(1, h + 1)
    ]
    z = data["jets"]
    assert all(0 < x <= z for x in recovery)
    penalty = h * theta * z + M * sum(z - x for x in recovery)

    def margin(cut, gap=gamma, cost=0):
        return tangent.test(board, A, D, data["surplus"] - cost, cut, "check", gap)[
            "margin"
        ]

    early = margin(((t + 4) // 4, t + 1, 1), cost=penalty)
    low = margin((1, 4, 1), gap=4)
    assert min(early, low) > 0
    tests = []
    for q, row in enumerate((*caps, ()), 1):
        for w, top in enumerate((*row, 0), 4 * q):
            cut = (max(top + 1, (w + 3) // 4), w, q)
            tests.append((margin(cut), cut))
    assert min(tests)[0] > 0 and len(tests) == {8: 41, 16: 73}[den]
    extra = 0
    special = None
    if den == 8:
        large, info = auxiliary((66000, 78200, 153599, 10700), A, D)
        cut = (23, 16, 3)
        control = margin(cut)
        improved = tangent.test(large, A, D, info["surplus"], cut, "isolated", gamma)
        assert caps[2][4] == 23 and control < 0 < improved["margin"]
        extra = sc.deletion(23, 16, large.v, large.W) * B**3
        special = dict(info, small_margin=control, test=improved, cost=ceil(extra))
    cells = [(0, 0, 0)]
    for q, row in enumerate(caps, 1):
        for w, top in enumerate(row, 4 * q):
            if den == 8 and (w, q) == (16, 3):
                top = 22
            assert (w + 3) // 4 <= top <= d0 and w <= t <= w0 and q <= q0
            cells.extend((d, w, q) for d in range((w + 3) // 4, top + 1))
    assert len(cells) == {8: 1197, 16: 3330}[den]

    # Divide by all common factors. Charge their singular locus separately
    # using the unchanged global caps from conditional-eighth.md.
    E, F = d0 - 1, w0 - 4
    assert 1 <= F <= E and 36 * E >= 25 * F
    singular = ci.second(4, E, F, d0, w0, E, F) * sum((2 * B) ** i for i in range(4))

    @cache
    def outside(d, w):
        vr, wr = v - ell * d, W - ell * w
        assert vr >= ell and wr >= 4 * ell
        return tc.cross_order.fourth.cost(den, A, wr, vr, ell, b, pinned=True)[0]

    def price(d, w, q, early_used):
        if early_used:
            off = outside((t + 4) // 4, t + 1)
            discount = sc.deletion(d0 - d, w0 - w, board.v, board.W) * B**3 / 4
        else:
            off = outside(d, w) if q else outside(1, 4)
            discount = 0
        ordinary = sc.deletion(d0 - d, t - w, board.v, board.W) * B**3
        small_cost = sc.deletion(d, w, board.v, board.W) * B**3
        isolated = partitions(d, w, q) * (k + 4) ** 4 if q else 0
        parts = (off, singular, discount, ordinary, small_cost, isolated, extra)
        return sum(parts), (d, w, q), parts

    empty = outside(0, 0)
    cases = []
    for flag in (False, True):
        cost, cell, parts = max(price(*cell, flag) for cell in cells)
        cases.append(
            {
                "early": flag,
                "cell": cell,
                "ceiling": ceil(cost),
                "parts": list(map(ceil, parts)),
            }
        )
    bound = max(ceil(empty), *(row["ceiling"] for row in cases))
    assert bound < tc.BUDGET
    return {
        "den": den,
        "agreements": A,
        "first_failure_floor": N - A + 1,
        "primary": first,
        "small": data,
        "special": special,
        "recovery": recovery,
        "penalty": penalty,
        "early": early,
        "low": low,
        "tests": len(tests),
        "weakest": min(tests),
        "cells": len(cells),
        "empty": ceil(empty),
        "cases": cases,
        "ceiling": bound,
        "slack": tc.BUDGET - bound,
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for profile in PROFILES:
        print(json.dumps(verify(*profile), sort_keys=True), flush=True)
