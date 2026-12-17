"""Exact refined occupied-order curvature and Newton schedules.

Generalizes the eight-interval calculation in nine_ranges to a supplied
support, number of intervals, and displacement scale. No numerical optimizer
or floating arithmetic is trusted by these checks.
"""

from fractions import Fraction as F
from functools import cache
from types import SimpleNamespace
from . import combined_722349 as base

N, D = 2**30, 2**29 - 1
ep = base.ep
require = base.require


@cache
def mass(sp, d, w, q, grade):
    m, W, v, c, C = sp
    y, i, j, a, r, shift_variable = (ep.hl.LinearForm(e + (0,)) for e in ep.hl.I)
    x = i + j + a + r
    t = y + x
    box = [
        (0, v),
        (0, W),
        (0, W),
        (0, W),
        (0, c),
        (1, min(v // d, W // w, c // q, C // grade)),
    ]
    cuts = [
        t + d * shift_variable - v,
        i + 2 * j + 3 * a + 4 * r + w * shift_variable - W,
        r + q * shift_variable - c,
        3 * t + 2 * x + grade * shift_variable - C,
    ]
    result = ep.hl.count(box, cuts, 100003)
    require(result == ep.hl.count(box, cuts, 101) > 0, "mass specializations")
    return result


@cache
def source(sp, hits, steps=64, ell=None):
    m, W, v, c, C = sp
    require(0 < 4 * c <= W <= v < D + 1 - 2600 and C >= 3 * v, "support bounds")
    require(m * N + 5 < base.le.pr.B, "cofactor witness budget")
    Z, T, U = ep.hl.dimensions(SimpleNamespace(W=W, v=v, c=c), ((3, 2, C),))
    R = ep.hl.rank(m, W, v, c, ((3, 2, C),), k=100003)[2]
    require(R == ep.hl.rank(m, W, v, c, ((3, 2, C),), k=101)[2], "rank specializations")
    S = m * hits * Z - D * T + U - N * R
    y, i, j, a, r, _ = (ep.hl.LinearForm(e + (0,)) for e in ep.hl.I)
    x = i + j + a + r
    weight = i + 2 * j + 3 * a + 4 * r
    box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
    P = ep.hl.count(box, [weight - W])
    H = (C - 3 * v) // 2
    ell = 9 * m // 10 if ell is None else ell
    require(0 < ell <= m and 1 <= steps <= 1024, "scale and subdivision")
    require(
        max(m + ell, v + 2 * W + 1, C, v * D, m * hits + W + hits - D + 4 + 160000 * N)
        < base.le.pr.B,
        "source height and characteristic budget",
    )
    X = [
        min(H, (v + 3 * H - m - ell * ii * (N - hits) // (N * steps) - 1) // 4)
        for ii in range(1, steps + 1)
    ]
    require(
        all(
            v + 3 * H - 4 * xx > m + F(ell * ii * (N - hits), N * steps)
            for ii, xx in enumerate(X, 1)
        ),
        "occupied-order thresholds",
    )
    counts = [ep.hl.count(box, [weight - W, x - xx]) for xx in X]
    require(
        P == ep.hl.count(box, [weight - W], 101)
        and all(
            cc == ep.hl.count(box, [weight - W, x - xx], 101)
            for cc, xx in zip(counts, X)
        ),
        "occupied-order count specializations",
    )
    require(
        all(0 <= c <= P for c in counts)
        and all(a >= b for a, b in zip(counts, counts[1:])),
        "nested occupied-order counts",
    )
    J = F(9 * P, 7) - F(2, 7) * sum(
        F((2 * steps - 2 * ii + 1) * cc, steps**2) for ii, cc in enumerate(counts, 1)
    )
    K = 3 * P - 2 * counts[-1]
    require(J >= P and K >= P and ell * Z - J * ell**2 / 2 > 0, "curvature gain")
    return Z, S, J, K, ell


def schedule(src, curves, L, hits, m, safety=10000, limit=200):
    """curves are exact (deficit intercept, normalized variance price)."""
    Z, S, J, K, ell = src
    G = hits - D + 4
    bound = max(0, G - S // L + safety)
    require(bound < G and all(q > 0 for b, q in curves), "initial range")
    rows = [(0, bound, None, (S - (G - bound) * L) // (m * Z))]
    while bound and len(rows) < limit:
        price = min(
            60000, min((b - bound - safety) * 10**7 // (N * q) for b, q in curves)
        )
        if price <= 0:
            return []
        V = F(price, 10**7)
        require(0 < V <= F(1, 144), "variance range")
        T = (
            S
            + (int(N * ell * V) - hits) * Z
            - N * (J * ell**2 * V / 2 + F(K * ell, 12))
        )
        nextbound = max(0, G - T // L + safety)
        if nextbound >= bound:
            return []
        gap = min(b - N * q * V - bound for b, q in curves)
        require(gap > 0 and T > (G - nextbound) * L, "range overlap and interpolation")
        rows.append(
            (int(price), int(nextbound), int(gap), (T - (G - nextbound) * L) // (m * Z))
        )
        bound = nextbound
    require(all(row[3] > 0 for row in rows), "strict normalized source margins")
    return rows if bound == 0 else []
