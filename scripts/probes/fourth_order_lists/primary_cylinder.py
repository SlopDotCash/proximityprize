"""Primary cylinders and three Taylor cuts at sixteenth rate.

Regenerate both interpolation supports and all component costs.
See docs/research/proximity-gap/primary-cylinder.md.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: primary_cylinder.py")


import json
from fractions import Fraction
from functools import cache
from math import ceil

if __package__:
    from . import isolated_low as low
    from .graded_primary import vol
else:
    import isolated_low as low
    from graded_primary import vol

ci, tc, sc, N = low.ci, low.tc, low.sc, low.N
CAPS = (
    (
        106,
        104,
        102,
        100,
        98,
        95,
        93,
        91,
        88,
        86,
        83,
        80,
        77,
        74,
        70,
        67,
        62,
        58,
        53,
        47,
        40,
        33,
        24,
        16,
    ),
    (96, 94, 92, 90, 87, 84, 82, 79, 76, 73, 69, 65, 61, 57, 51, 45, 39, 31, 23, 14),
    (85, 83, 80, 77, 74, 71, 68, 64, 60, 55, 50, 44, 37, 29, 21, 12),
    (72, 68, 65, 61, 56, 52, 46, 40, 33, 26, 18, 9),
    (50, 45, 39, 33, 26, 19, 11),
    (15, 7),
)


def phi288(E, G, d, w, a, b):
    return G * G * (12 * G * (d * b + a * w) + (36 * E - 25 * G) * w * b)


def guards(v, W, ell, dmax, weights):
    """Check both ends of the factor degree interval and residual cap interval."""
    checked = 0
    for d in (0, dmax):
        x = v - ell * d
        V = 2 * x // ell
        assert V == 2 * v // ell - 2 * d
        for w in weights:
            y = W - ell * w
            T = 2 * y // ell
            assert 4 * ell <= y <= x and 24 * V >= 25 * (T + 1)
            rhs = phi288(V, T + 1, V, T, V, T)
            for r in range((ell + 1) // 2, ell):
                h = max(2, ell - r)
                for j in range(4, y // r + 1):
                    G = j + 1
                    b = h * (j - 4) + 2 * (y - r * j)
                    for ri in (0, x):
                        a = h * (ri - r) + 2 * r * (x - ri)
                        E = max(ri, r * G)
                        lhs = (
                            G
                            * G
                            * (
                                12 * G * (ri * b + a * j)
                                + (36 * E - 25 * G * r) * j * b
                            )
                        )
                        assert lhs * T <= rhs * j * h * r, (d, w, r, j, ri)
                        checked += 1
    return checked


def primary(support, ell, D):
    m, W, v, c = support
    board = tc.cc.board(*support)
    z, p, u = tc.moments(board)
    assert z == board.count(v, W, c) and c <= W // 4
    target = D * p + N * board.r - u
    L = target // (z - 1) + 1
    A = ceil(Fraction(L - (ell - 1) * (D - 4), m - ell + 1))
    assert 4 <= ell < m and 6 < D < A < N
    assert max(ell * v, 2 * W + v + 1, m, L, N) < tc.BUDGET
    assert D * v < L and L * (z - 1) > target
    margin = m * A - L - (ell - 1) * (A - D + 4)
    regular = m * A - L - (ell - 2) * (A - D + 4) - 4 * v
    assert 0 <= margin < m - ell + 1 and regular >= 0
    return A, {
        "support": support,
        "ell": ell,
        "jets": z,
        "moment": p,
        "weight_moment": u,
        "rank": board.r,
        "cutoff": L,
        "margin": margin,
        "previous": margin - m + ell - 1,
        "regular": regular,
    }


def auxiliary(support, A, D, caps):
    board, data = low.auxiliary(support, A, D)
    m, W, v, _ = support
    u = (m * A + W) // D + 1
    assert W < u <= v
    count = board.count(v, W, board.c) - board.count(v - 1, W, board.c)
    refund = count * (v - u + 1) * (D * (u + v) - 2 * (m * A + W)) // 2
    assert refund > 0
    surplus = data["surplus"] + refund
    tests = []
    cells = [(0, 0, 0)]
    for q, row in enumerate((*caps, ()), 1):
        for w, top in enumerate((*row, 0), 4 * q):
            d = max((w + 3) // 4, top + 1)
            check = low.tangent.test(
                board, A, D, surplus, (d, w, q), "ordinary", A - D + 4
            )
            tests.append((check["margin"], d, w, q))
            if top:
                assert top >= (w + 3) // 4
                cells.extend((j, w, q) for j in range((w + 3) // 4, d))
    assert min(tests)[0] > 0
    data.update(
        start=u, refund=refund, refunded=surplus, tests=len(tests), weakest=min(tests)
    )
    return cells, data


def charge(ell, caps, partition_bound, *, multiplicity=None):
    k = N // 16
    D = k - 1
    v, W, c = 5943, 2813, 414
    d0, w0, q0 = v // ell, W // ell, c // ell
    A, first = primary((1962, W, v, c), ell, D)
    B = Fraction(k * N, A)
    aux = (10805, 15441, 33166, 2135)
    cells, second = auxiliary(aux, A, D, caps)
    dmax, wmax, qmax = map(max, zip(*cells, strict=True))
    if multiplicity is None:
        split, guard, ratio = 45, guards, None
    else:
        split, guard, ratio = multiplicity
    assert qmax <= q0 and wmax <= split < w0 and dmax <= d0
    weights = (*range(wmax + 1), split + 1)
    checks = guard(v, W, ell, dmax, weights)
    K2 = 4 * B**2 + 2 * B + 1
    K3 = 8 * B**3 + K2
    proper = 4 * B**3 + K2 if ratio is None else ratio * (Fraction(8, 3) * B**3 + K2)

    @cache
    def outside(d, w):
        x, y = v - ell * d, W - ell * w
        V, T = 2 * x // ell, 2 * y // ell
        assert 24 * V >= 25 * (T + 1) and x >= y
        phi = Fraction(phi288(V, T + 1, V, T, V, T), 288)
        assert phi == ci.second(4, V, T + 1, V, T, V, T)
        return vol(4, x, y) * K2, vol(3, V, T) * K3, phi * proper

    def singular(w):
        E, G = d0 - 1, w - 4
        assert E >= G >= 1 and 36 * E >= 25 * G
        return ci.second(4, E, G, d0, w, E, G) * K3

    discounted = sc.deletion(d0, w0, v, W) * B**3 / (ell - 1)

    @cache
    def high(d, w, heavy):
        limit = w0 if heavy or ratio is None else split
        return sc.deletion(d0 - d, limit - w, aux[2], aux[1]) * (k + 4) ** 3

    cases = []
    for heavy in (False, True):
        bound = singular(w0 if heavy else split)

        def price(d, w, q, bound=bound, heavy=heavy):
            off = outside(d, split + 1 if heavy else w)
            term = partition_bound(d, w, q) * (k + 4) ** 4 if q else 0
            parts = (*off, bound, discounted, high(d, w, heavy), term)
            return sum(parts), (d, w, q), parts

        worst, where, parts = max(price(*cell) for cell in cells)
        cases.append(
            {
                "heavy": heavy,
                "maximizer": where,
                "parts": list(map(ceil, parts)),
                "ceiling": ceil(worst),
            }
        )
    ceiling = max(row["ceiling"] for row in cases)
    assert ceiling <= tc.BUDGET
    return {
        "primary": first,
        "auxiliary": second,
        "checks": checks,
        "cells": len(cells),
        "agreements": A,
        "first_failure_floor": N - A + 1,
        "cases": cases,
        "ceiling": ceiling,
        "slack": tc.BUDGET - ceiling,
    }


def verify():
    return charge(20, CAPS, low.partitions)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(verify(), sort_keys=True))
