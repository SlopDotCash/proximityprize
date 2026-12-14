"""Replay the Hermite primary and half-rate comparisons at 723170000 hits."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: hermite_half.py")


from fractions import Fraction as Q
from math import ceil
from types import SimpleNamespace
from unittest.mock import patch

if __package__:
    from . import degree_prices_half as prices
    from . import hermite_trajectory_rank as hermite
    from . import isolated_low
else:
    import degree_prices_half as prices
    import hermite_trajectory_rank as hermite
    import isolated_low

A, ELL = 723170000, 40
D, N, h, p, s = prices.D, prices.N, prices.h, prices.p, prices.s
MILL = 10**6
LIGHT = tuple(2 * x for x in s.b.LIGHT)
MIDDLE = tuple(4 * x for x in h.specs["middle"])


def steps(w, d, lo, grade):
    if (w, d) == (8, 17):
        if lo == 0 and grade <= 59:
            return 125500
        if lo == 200 and grade >= 65:
            return 124500
    return 125000


def linear():
    L = prices.L
    for cell in ((24, 7, 1, 72), (7, 10, 1, 21), (6, 11, 1, 18), (19, 8, 1, 57)):
        h.compare(L, cell)
    h.compare(prices.T, (14, 9, 1, 42))
    prices.priced(steps=steps)


def middle():
    gap = 20 * MILL
    extra = D - 4 + 4 * (A - gap) - 3 * D
    assert 0 < gap < h.gamma and 0 < 2 * (3 * A - 4 * D + 8) <= h.eta < h.gamma < D
    h.compare(MIDDLE, (2, 8, 2, 6), allowance=h.eta)
    h.compare(MIDDLE, (40, 4, 1, 120))
    h.compare(MIDDLE, (3, 10, 2, 15), allowance=h.gamma - gap)
    h.compare(MIDDLE, (3, 10, 2, 15), extra + 10)
    cell = (3, 9, 2, 15)
    h.compare(MIDDLE, cell, allowance=h.gamma - gap)
    assert 85 * MILL < D and 4300 * MILL <= extra + 5 * (D - 4 - gap) + 9
    h.compare(MIDDLE, (12, 9, 2, 36), 85 * MILL)
    s.joint(MIDDLE, (12, 9, 2, 36), 12, 54, 5800, 1580, 240, 9, 0, 85 * MILL, Q(1, 3))
    h.compare(MIDDLE, cell, 5050 * MILL, Q(39, 4))
    for lo, hi, price, bonus, slope in (
        (4300, 4800, 1668, 480, Q(25, 3)),
        (4800, 5050, 1520, 80, Q(37, 4)),
    ):
        s.joint(
            MIDDLE, cell, 11, 51, 5800, price, bonus, 9, lo * MILL, hi * MILL, slope
        )


def primary():
    m, W, v, c, C = p.specs["primary"]
    tilt = ((3, 2, C),)
    z, total, weight = hermite.dimensions(SimpleNamespace(W=W, v=v, c=c), tilt)
    rank = hermite.rank(m, W, v, c, tilt)[2]
    cost = D * total - weight + N * rank
    L = m * A - hermite.FACTOR * (ELL - 1) * h.gamma
    cutoff = cost // (z - 1) + 1
    assert D * v < cutoff <= L and cutoff == 1787284083594
    assert L * (z - 1) - cost == 6240778046916101803959
    assert z - cost // L == 3491526256
    assert 1 + (m * A - cutoff - 4 * v) // h.gamma == 34
    assert 4 <= ELL <= m and ELL**3 <= 54 * (ELL - 3) ** 2
    assert 10 * (v // ELL) + 47 * (W // ELL) >= 10 + 4 * 47
    assert (cutoff - 1) // ELL + 4 < p.P
    assert max(ELL * (10 * v + 47 * W), cutoff + 5, 3 * (D + 2) * 83) < h.B
    print("primary", L, cutoff, L * (z - 1) - cost, z - cost // L)


def population(high):
    k, pc = p.k, p.pc
    assert (k, N, D, p.L3) == (2**29, 2**30, k - 1, k + 80)
    assert 10**4 < k < A < N and 0 < A - D < N // 4
    assert 6 * A >= N and 10 * (A - k) >= N
    assert N**2 - 14 >= N * (A - D) and 150 * A + 300 * k * N < N**2 * A
    _, W, v, _, _ = p.specs["primary"]
    d0, w0 = v // ELL, W // ELL
    x, y = 2 * v // ELL, 2 * W // ELL
    assert (d0, w0, x, y) == (82, 46, 165, 92)
    assert pc.guards(v, W, ELL, 0, (0,)) == 4920
    assert max(2 * v, 2 * W) < k - 2600
    assert max(k + 1300, 36**5 * 3315, N) < h.B == p.gb.ih.BUDGET < p.P
    for m, weight, degree, c, C in (*p.specs.values(), LIGHT, MIDDLE):
        assert 0 < 4 * c <= weight and 3 * degree <= C
        assert max(weight, degree) < k - 2600
        assert (
            max(
                m + 50000,
                degree + 2 * weight + 1,
                C,
                degree * D,
                m * A + weight + h.gamma + 8000 * 20 * N,
            )
            < h.B
        )

    B = Q(k * N, A)
    K = 1 + 2 * B + 4 * B**2
    R = 4 * p.L3**3

    def phi(i, j, a, b):
        assert i >= j + 1
        return pc.ci.second(4, i, j + 1, i, j, a, b)

    def three(i, j):
        return (pc.vol(3, i, j + 1) + phi(i, j, i, j)) * (R + K) + pc.vol(2, i, j) * K

    def pay(i, j, support):
        return R * phi(i, j, support[2], support[1])

    common = (
        three(d0, w0)
        + (w0 + 1) * N**2
        + pay(d0, w0, LIGHT)
        + pc.vol(4, v, W) * K
        + three(x, y)
        + pay(d0, 11, MIDDLE)
    )
    assert h.specs["light"][1] <= LIGHT[1] and h.specs["light"][2] <= LIGHT[2]
    assert h.specs["linear"] == prices.L and p.specs["adaptive"] == h.specs["adaptive"]
    isolated = [
        (cost, d, w)
        for cost, d, w in p.h.isolated_charges(high)
        if w in (8, 9) and (d, w) != (10, 9)
    ]
    assert {(d, w) for _, d, w in isolated} == {
        (d, w) for w, cap in ((8, 16), (9, 9)) for d in range((w + 3) // 4, cap + 1)
    }
    for w, cap in ((4, 39), (5, 39), (6, 39), (7, 23), (10, 6), (11, 5)):
        for d in range((w + 3) // 4, cap + 1):
            isolated.append((isolated_low.graph(d, w, 1) * (k + 4) ** 4, d, w))
    largest, degree, weight = max(isolated)
    assert (degree, weight) == (15, 8)
    # The split allowance is checked in split_covariance_half.split().
    single = max(cost for cost, d, w in isolated if w == 4)
    assert single >= 1563458322886841763096239186646726240
    other = 2 * pay(d0, 8, h.specs["adaptive"]) + max(pay(39, 11, prices.L), single)
    totals = ceil(common + largest), ceil(common + other)
    assert totals == (
        151517329014183891142308547911860014902,
        32233720834439352535367628156062481755,
    )
    assert max(totals) < h.B
    print("isolated and deletion ceilings", totals, flush=True)
    return max(totals)


def replay():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    g = A - D + 4
    eta = p.gb.ci.fi.gamma(A, D) + 8
    with (
        patch.multiple(h, A=A, gamma=g, eta=eta, alpha=Q(A, N)),
        patch.multiple(p, A=A, gamma=g, delta=A - D, eta=eta),
    ):
        primary()
        ceiling = population(prices.retained(gap=10 * MILL))
        s.cov.adaptive()
        h.compare(LIGHT, (3, 12, 2, 15))
        h.compare(LIGHT, (4, 12, 1, 12))
        h.compare(h.specs["light"], (1, 4, 1, 3), allowance=4)
        with patch.object(h.tc, "count", prices.cached_counter()):
            middle()
            linear()
    print("safe errors, first failure floor, reserve", N - A, N - A + 1, h.B - ceiling)


if __name__ == "__main__":
    replay()
