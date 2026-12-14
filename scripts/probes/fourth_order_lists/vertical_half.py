"""Exact certificate for vertical-half.md, including the adjacent Linear test."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: vertical_half.py")


from copy import copy
from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil

if __package__:
    from . import mixed_half as mh
else:
    import mixed_half as mh

h, gb, tc, pc = mh.h, mh.gb, mh.tc, mh.pc
n, k, D, L3 = mh.n, mh.k, mh.D, mh.L3
A = 723269892
gamma = A - D + 4
eta = gb.ci.fi.gamma(A, D) + 8
primary = ((2340, 1721, 3116, 430), (3, 2, 11032))
specs = {key: mh.specs[key] for key in ("light", "middle", "adaptive")}
specs["linear"] = ((480000, 348576, 647040, 65088), (3, 2, 2266512))
END = 1500000000
LINEAR = 600000000
SPLIT = 300000000


def pop():
    m, W, v, _ = primary[0]
    z, p, u, r = gb.clipped(gb.Board(*primary), (primary[1],))
    L = m * A - 32 * (A - D)
    margin = L * (z - 1) - D * p - n * r
    assert L > D * v and 0 < margin
    print("Primary at A-1", margin - (m - 32) * (z - 1))
    independent = gb.recount(gb.Board(*primary))
    assert tuple(
        independent[x] for x in ("jets", "moment", "weight_moment", "rank")
    ) == (z, p, u, r)
    print("primary", z, p, u, r, L, L * (z - 1) - D * p - n * r)
    assert (
        (n, k, D) == (2**30, 2**29, 2**29 - 1)
        and 6 <= k < A < n
        and 0 < A - D < n // 4
        and 6 * A >= n
        and 10 * (A - k) >= n
    )
    assert n**2 - 12 >= n * (A - D) and 150 * A + 300 * k * n < n**2 * A
    assert 33 <= m and 33**3 <= 54 * 30**2 and 2 * v // 33 >= 2 and v // 33 <= 150
    assert all(
        0 < 4 * spec[0][3] <= spec[0][1] and spec[1][2] >= 3 * spec[0][2]
        for spec in [primary, *specs.values()]
    )
    assert (
        max(
            33 * (10 * v + 47 * W),
            v + 2 * W + 1,
            m,
            n,
            L + 5,
            3 * (k + 1) * (v // 33 + 1),
            k + 1300,
        )
        < gb.ih.BUDGET
    )
    assert max(2 * W, 2 * v, *(max(s[0][1:3]) for s in specs.values())) <= k - 2600
    B = F(k * n, A)
    K2 = 1 + 2 * B + 4 * B**2
    M = 4 * L3**3 + K2

    def three(s, t):
        return (
            pc.vol(3, s, t + 1) + pc.ci.second(4, s, t + 1, s, t, s, t)
        ) * M + pc.vol(2, s, t) * K2

    def delete(s, t, key):
        _, w, d, _ = specs[key][0]
        return 4 * L3**3 * pc.ci.second(4, s, t + 1, s, t, d, w)

    d0, w0 = v // 33, W // 33
    checks = pc.guards(v, W, 33, 0, (0,))
    assert (d0, w0, 2 * v // 33, 2 * W // 33, checks) == (94, 52, 188, 104, 4440)
    print("initial", d0, w0, 2 * v // 33, 2 * W // 33, checks)
    iso = mh.rh.isolated()
    values = h.isolated_charges(iso)
    base = three(d0, w0) + (1 + w0) * n**2
    common = (
        base
        + pc.vol(4, v, W) * K2
        + three(2 * v // 33, 2 * W // 33)
        + delete(d0, w0, "light")
    )
    high = common + max(cost for cost, d, w in values if w >= 8 and (d, w) != (16, 8))
    low = common + delete(d0, 11, "middle") + delete(39, 11, "linear")
    small = (
        low + delete(d0, 8, "adaptive") + max(cost for cost, d, w in values if w <= 4)
    )
    medium = low + max(cost for cost, d, w in values if w <= 7)
    coupled = []
    checks = 0
    x = v - 33 * 16
    for weight in range(8, w0 + 1):
        y = max(132, W - 33 * weight)
        checks += pc.guards(x, y, 33, 0, (0,))
        outside = pc.vol(4, x, y) * K2 + three(2 * x // 33, 2 * y // 33)
        light = delete(16, 8, "light")
        if weight > 8:
            light += delete(d0 - 16, weight - 8, "light")
        coupled.append((base + iso + outside + light, weight))
    special, where = max(coupled)
    totals = list(map(ceil, (small, medium, high, special)))
    print(
        "population",
        totals,
        "checks",
        checks,
        where,
        "slack",
        gb.ih.BUDGET - max(totals),
    )
    assert checks == 79964 and where == 8 and max(totals) <= gb.ih.BUDGET


@cache
def source(key):
    return h.source(specs[key], A)


def ordinary():
    h.lemma(A)
    assert 0 < 2 * (3 * A - 4 * D + 8) <= eta < gamma < D
    basic = {key: rows for key, _, rows in gb.tests(A)}
    assert (2, 8, 2, eta, 0, 6) in basic["middle"]
    assert (3, 10, 2, gamma, 0, 9) in basic["middle"]
    basic["middle"] = [
        (*row[:5], 15) if row[:2] == (3, 10) else row for row in basic["middle"]
    ]
    assert h.caps == (28, 26, 23, 20, 16, 10, 3)
    basic["linear"] = [
        (d + 1, w, 1, gamma, 0, 3 * (d + 1)) for w, d in enumerate(h.caps, 4)
    ]
    basic["linear"].append((10, 9, 1, gamma, LINEAR, 30))
    basic["adaptive"] = [(12, 8, 2, gamma, END, 40)]
    for key in specs:
        b, S, (z, p, u, r) = source(key)
        worst = min((S - b.graded_loss(A, D, *row), row) for row in basic[key])
        print(key, worst)
        assert worst[0] > 0
        if key == "linear":
            a = A - 1
            previous = (
                b.m * a * z
                - D * p
                + u
                - n * r
                + gb.tb.correction(b, a)
                - b.graded_loss(a, D, 11, 9, 1, a - D + 4, 0, 33)
            )
            print("Linear at A-1", previous)
            assert previous <= 0 and worst[1][:3] == (11, 9, 1)


@cache
def rank_change(key, extra):
    b, _, (z, _, _, r) = source(key)
    assert 0 < extra and b.m + extra < gb.ih.BUDGET
    raised = tc.rank(b.m + extra, b.W, b.v, b.c, (b.tilt,))[2]
    assert 0 < raised - r <= extra * z
    return raised - r


def width_sum(key, l, d, w, q, mu, delta, save=None):
    """Count guaranteed early jets or upper-bound the full positive tail."""
    board, _, _ = source(key)
    b = copy(board)
    b.degree, b.mu = d, mu
    assert 0 < 4 * q <= w <= 4 * d and mu >= 3 * d and delta >= d * D - w
    stop = min(b.v // d, b.W // w, b.c // q, b.tilt[2] // mu)
    assert 0 < l < stop
    if save is None:
        steps = range(1, l + 1)
        start = b.m * A
        slope = delta
        factor = 1
    else:
        steps = range(l + 1, stop + 1)
        start = b.m * A + l * save + b.W + gamma - 1
        slope = delta + w + gamma
        factor = gamma
    assert 0 < start < gb.ih.BUDGET
    return factor * sum(
        b.clipped_count(
            min(b.v - i * d, (start - i * slope) // D), b.W - i * w, b.c - i * q, i * d
        )
        for i in steps
    )


def linear_marks():
    key = "linear"
    _, S, (z, _, _, _) = source(key)
    l = 96
    rho = F(rank_change(key, 12 * l), 12 * l)
    save = 10 * D - 9 + gamma - 7 * A + LINEAR
    gain = width_sum(key, l, 10, 9, 1, 48, 10 * D - 9 + LINEAR)
    tail = width_sum(key, l, 10, 9, 1, 30, 10 * D - 9, save)
    assert save - LINEAR >= gamma and 0 < gain <= min(l * z, 2 * l * rho)
    margin = S - tail + (save - gamma) * gain - 2 * l * rho * LINEAR
    print("linear marks", margin)
    assert margin > 0


def fixed_sets():
    key = "adaptive"
    _, S, (z, _, _, _) = source(key)
    assert 2 * D < END < 3 * D
    bounds = (
        0,
        710000000,
        760000000,
        790000000,
        798000000,
        803000000,
        808000000,
        820000000,
        n,
    )
    cases = [
        (3 if x < 803000000 else 2, x, y, 160 if x == 0 else 100)
        for x, y in pairwise(bounds)
    ]
    cases.append((4, 3 * A - 4 * D + 8, SPLIT, 160))
    for J, lo, hi, l in cases:
        const = (J - 1) * A - J * D + 8
        assert const <= lo < hi <= n
        gain = width_sum(key, l, 13, 8, 2, 55, 12 * D + END - 8)
        assert 0 < gain <= l * z
        lower = lo + (D if J == 4 else 0)
        tail = width_sum(key, l, 12, 8, 2, 40, 12 * D + lower - 8, gamma - const + hi)
        r1 = rank_change(key, l) if J == 2 else 0
        r2 = rank_change(key, 2 * l)
        margin = min(
            S - tail + (x - const) * gain - x * r2 - (n - x) * r1 for x in (lo, hi)
        )
        print("fixed", J, lo, hi, l, margin)
        assert margin > 0


def mixed():
    mh.shifts()
    key = "adaptive"
    _, S, (z, _, _, _) = source(key)
    l = 32
    rho = F(rank_change(key, 21 * l), 21 * l)
    c = ceil(F(3 * A, 8))
    base = 2 * D - 8 + gamma - ceil(F(3 * A, 2))
    assert 0 < base < gamma and c < D and l % 8 == 0
    assert (
        (D - c) * z <= rho * 3 * n / 8
        and z <= 3 * rho / 2
        and 3 * (n - 4) * rho >= 8 * c * z
    )
    gain = width_sum(key, l, 14, 8, 2, 58, 12 * D + END - 8)
    print("mixed gain, Z, secant", gain, z, rho)
    assert 0 < gain <= l * z and D + SPLIT < 2 * D < 1170000000 < END
    for lo, hi, vertical, d, mu in [
        (D + SPLIT, 2 * D, SPLIT, 13, 43),
        (2 * D, 1170000000, 0, 13, 42),
        (1170000000, END, 0, 13, 42),
    ]:
        save = base + 10 * (D - c) + hi
        assert save > gamma
        debit = F(30 * n, 8) + F(3 * hi, 2) - F(vertical, 4)
        tail = width_sum(key, l, d, 8, 2, mu, 12 * D + lo - 8, save)
        margin = S - tail + (save - gamma) * gain - l * rho * debit
        print("mixed", lo, hi, vertical, margin)
        assert margin > 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("A, gamma, eta", A, gamma, eta)
    pop()
    fixed_sets()
    mixed()
    linear_marks()
    ordinary()
    print("A, safe, first failure lower bound, gain", A, n - A, n - A + 1, mh.A - A)
