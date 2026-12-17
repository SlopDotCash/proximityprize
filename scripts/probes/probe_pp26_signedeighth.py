"""Eighth-rate one-step signed comparison. See pp26-signedeighth.md.

The full run checks both new supports, every inherited interpolation test
and the resulting population. All ranks and inequalities use exact arithmetic.
"""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from math import ceil
from types import SimpleNamespace
from unittest.mock import patch

import probe_pp26_terminal as terminal
import separant_ladder as ladder

base = terminal.prior
N, K, D = base.N, base.K, base.D
PRIMARY, ELL, EARLY, MIDDLE = base.PRIMARY, base.ELL, base.EARLY, base.MIDDLE
st, dc, pc, graph = base.st, base.dc, base.pc, base.graph
PROFILES = base.PROFILES
A = 310672119
G = A - D + 4
SPECIAL = (34, 17, 3)
# Positive degree, order at contact 15, weight, last and positive caps, price.
ROWS = (
    (14, 288880632, 355099258, 53204810, 303961480, 3985669),
    (15, 898739744, 1104710902, 165550404, 930386480, 12395567),
)


def signed(row):
    mu, m, W, c, x, b = row
    d, w, q = SPECIAL
    C = m + 15 * b
    delta = d * D - w
    L = C * A - b * (delta + G)
    v = L // D
    assert D * v <= L and D * (v - d) <= L - delta
    assert C > (b + 1) * (d + w) > 0
    assert max(C * A + W, 10 * K * v, ELL * (10 * v + 51 * W)) < terminal.BUDGET

    def caps(j):
        return W - w * j, v - d * j, c - q * j, x - mu * j

    def moments(j):
        wt, deg, last, pos = caps(j)
        assert 0 < 4 * last <= wt < deg and pos < wt <= 2 * pos
        return st.dimensions(SimpleNamespace(W=wt, v=deg, c=last), ((0, 1, pos),))

    def rank(g, j):
        wt, deg, last, pos = caps(j)
        order = C - (b + j) * g
        assert 0 < order <= deg - pos
        value = st.rank(order, wt, deg, last, pos)
        if g in (0, 15, 16, 51):
            # Triangular cone counts at a second specialization.
            assert value == st.tc.rank(order, wt, deg, last, ((0, 1, pos),), k=100003)[2]
        return value

    z, p, u = moments(0)
    y, l, t = moments(1)
    gap = z - y
    slope = y - b * gap
    assert slope > 0 and 0 < gap < terminal.BUDGET
    pairs = [(rank(g, 0) - rank(g, 1), g) for g in range(d + w + 1)]
    cost, worst = max(pairs)
    assert worst == 15 and min(pairs)[0] >= 0
    net = L * gap - D * (p - l) + u - t + delta * y - N * cost
    assert net > 0
    margin = F(net, (C - b) * gap)
    print("signed", mu, "cap", v, "worst", worst, "margin", margin, "slope", slope, flush=True)
    print("moments and largest rank difference", z, p, u, y, l, t, cost)
    if mu == 15:
        assert net == 192536197804151793046192333353142263731752200
        assert slope == 97349772347223441725480009719912290568487
        assert 0 < margin < 1
        # Lowering A with fixed physical supports reduces this margin by one.
        assert net - (C - b) * gap < 0
    level = max(ceil(F(v, d - 1)), ceil(F(W, w - 3)))
    assert 1 < level < K - 2600
    assert ladder.ladder(d, w, q) == F(27941557, 48)
    charge = level * ladder.ladder(d, w, q) * (K + 80) ** 3
    print("level, cut ceiling", level, ceil(charge), flush=True)
    return charge


# The same Hermite primary, Early/Middle tests and enumeration at the new A.
def stages():
    m, W, v, c = PRIMARY
    x = 2490
    assert c < x < W <= 2 * x and m + W <= v and 4 * c <= W
    assert (v // ELL, W // ELL, c // ELL) == (178, 93, 14)
    z, p, u, rho = dc.count_clip(PRIMARY, x)
    tilt = st.tilt(W, x)
    assert (z, p, u) == st.dimensions(SimpleNamespace(v=v, W=W, c=c), tilt)
    assert rho == st.tc.rank(m, W, v, c, tilt, k=100003)[2]
    total = D * p - u + N * rho
    cutoff = total // (z - 1) + 1
    assert z > 1 and D * v < cutoff == 743062429967 < 2**50
    assert ELL**3 <= 54 * (ELL - 3) ** 2 and 5 * (ELL - 1) == 6 * 25
    limit = m * A - 25 * G
    assert limit - cutoff - 4 * v == 3306315 and limit - cutoff - 4 * v < G
    assert z - total // limit >= 2
    print("primary", z, p, u, rho, total, cutoff, flush=True)
    dc.do_tests(EARLY, [(85, 4, 1), (7, 25, 1)], A)
    tests = [(6, 22, 1), (9, 20, 5)]
    rows = (
        (16, (73, 57, 46, 38, 32, 28)),
        (15, (65, 50, 39, 32, 27, 23, 13)),
        (14, (75, 55, 42, 36, 31, 25, 21)),
        (16, (41, 33, 28, 23, 15)),
    )
    for q, (w0, row) in enumerate(rows, 1):
        tests.extend((d, w, q) for w, d in enumerate(row, w0))
    cutoff = MIDDLE[0] * A
    free = st.surplus(MIDDLE, cutoff)
    weakest = min((free - st.loss(MIDDLE, t, (t[1] + 3) // 4, cutoff, A - D + 4), t) for t in tests)
    print("middle", len(tests), weakest, flush=True)
    assert len(tests) == 27 and weakest[0] > 0

    def dominates(cell, test):
        return all(i >= b for i, b in zip(cell, test, strict=True))

    cells = [(0, 0, 0)] + [
        (d, w, q)
        for q in range(1, 7)
        for w in range(4 * q, 25)
        for d in range((w + 3) // 4, 85)
        if not any(dominates((d, w, q), test) for test in tests)
    ]
    assert {t for t in cells if any(dominates(t, p) for p in PROFILES)} == set(PROFILES)
    dm, wm, qm = map(max, zip(*cells, strict=True))
    assert len(cells) == 2573 and (dm, wm, qm) == (84, 21, 5)
    assert len(PROFILES) == 9
    assert pc.guards(v, W, ELL, dm, range(4, wm + 1)) + pc.guards(v, W, ELL, 0, [0]) // 2 == 122592
    return cells


def comparisons():
    # The two signed rows cover every excess, replacing four stopped rows.
    slopes = (
        74113,
        74111,
        74105,
        74099,
        74090,
        74080,
        74065,
        74048,
        74027,
        74004,
        73978,
        73947,
        73910,
    )
    short = {
        12: (8550000, 102466),
        13: (8500000, 102450),
        16: (8090000, 102312),
        17: (8050000, 102246),
    }
    new = {row[0] for row in ROWS}
    assert new == {14, 15}
    seen = set()
    margins = []
    base.full(SPECIAL, 251000000)
    for mu, slope in enumerate(slopes, 5):
        if mu in new:
            continue
        lo = 0
        if mu in short:
            x, b = short[mu]
            lo = 20000000
            margins.append(base.stopped(SPECIAL, mu, (9856000, 1479000, x, 14000), b, 0, lo))
        margins.append(
            base.stopped(SPECIAL, mu, (9790000, 1484000, 8330000, 66000), slope, lo, 251000000)
        )
        seen.add(mu)
    assert seen | new == set(range(5, 18)) and seen.isdisjoint(new)
    seen = {SPECIAL}
    for cell, (params, b, E) in base.ref.SPECS.items():
        end = (E + 6) * 10**6
        base.full(cell, end)
        margins.append(base.stopped(cell, 0, params, b, 0, end))
        seen.add(cell)
    cell = (28, 18, 3)
    base.full(cell, 356000000)
    offset = 13 * A - (28 * D - 18 + G)
    for lo, hi, b, extra in (
        (0, 110, 50400, offset),
        (110, 175, 49100, offset),
        (175, 356, 48945, 250000000),
    ):
        margins.append(
            base.stopped(
                cell, 0, (9520000, 1480000, None, 120000), b, lo * 10**6, hi * 10**6, extra
            )
        )
    assert seen | {cell} == PROFILES and len(margins) == 25 and min(margins) > 0


def empty_charge():
    _, W, v, _ = PRIMARY
    d0, w0 = v // ELL, W // ELL
    b = F(K * N, A)
    k2 = 1 + 2 * b + 4 * b * b
    factor = 4 * dc.L3**3

    def top(d, w):
        assert 24 * d >= 25 * (w + 1)
        phi = F(pc.phi288(d, w + 1, d, w, d, w), 288)
        return (pc.vol(3, d, w + 1) + phi) * (factor + k2) + pc.vol(2, d, w + 1) * k2

    def deletion(d, w, board):
        assert d >= w + 1
        return factor * pc.ci.second(4, d, w + 1, d, w, board[2], board[1])

    return ceil(
        pc.vol(4, v, W) * k2
        + top(d0, w0)
        + top(2 * v // ELL, 2 * W // ELL)
        + deletion(d0, w0, EARLY)
        + deletion(84, 24, MIDDLE)
    )


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert 10000 < K < A <= N <= 6 * A and 7 * (A - K) >= N and 0 < A - D < N // 4
    assert 7**3 + 7**2 + 7 - 3 <= 400 and (graph.M - graph.h) * 7 >= 7**4
    assert max(2 * PRIMARY[2], 2 * PRIMARY[1], 9900000, base.V) < K - 2600
    assert (
        max(2 * base.M * A + 9900000, 10 * K * base.V, ELL * (10 * base.V + 51 * 9900000))
        < dc.budget
    )
    assert 7**4 * 10**44 < 2**250 < terminal.BLS
    charge = max(map(signed, ROWS))
    cells = stages()
    # All former final branches retain their smaller support bounds.
    # The outside cost at the empty triple is a conservative ceiling
    # for every branch that has deleted all remaining factors.
    with patch.object(terminal, "A", A), patch.object(graph, "terminal", terminal.terminal):
        graph.partition.cache_clear()
        empty = empty_charge()
        all_old, worst = terminal.population(cells)
    total = max(all_old, ceil(empty + charge))
    print("charges", empty, ceil(empty + charge), all_old, worst, flush=True)
    assert total == 151277744018538936361238255086287667439 < terminal.BUDGET
    assert worst == (33, 17, 3)
    with patch.multiple(base, A=A, G=G):
        comparisons()
    print("agreement, safe, floor, cap", A, N - A, N - A + 1, total)


if __name__ == "__main__":
    main()
