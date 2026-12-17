"""Combined half-rate calculation for paired-prices-half.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: paired_prices_half.py")


from fractions import Fraction as Q
from math import ceil, comb
from unittest.mock import patch

if __package__:
    from . import clipped_rank, nine_moment_half, seventeen_linear
    from . import signed_half as sh
else:
    import clipped_rank
    import nine_moment_half
    import seventeen_linear
    import signed_half as sh

s, p, h, prices, hh, wc = sh.s, sh.p, sh.h, sh.prices, sh.hh, sh.weighted_curvature
D, N = sh.D, sh.N
A, REFERENCE = 723075000, 723120000
G = A - D + 4
PRIMARY = (2539, 1879, 3399, 342, 11958)
ELL = 40
TOTAL, WEIGHT = 80, 43


def primary():
    """Exclude common products using the full Hermite rank at the integer cutoff."""
    m, W, v, c, C = PRIMARY
    z, P, U = s.dimensions(W, v, c, C)
    rank = s.rank(*PRIMARY)
    assert (z, P, U, rank) == clipped_rank.counts(
        clipped_rank.tq.Board(m, W, v, c), ((3, 2, C),)
    )
    cost = D * P - U + N * rank
    reduction = hh.hermite.FACTOR * (ELL - 1)
    L = m * A - ceil(reduction * G)
    cutoff = cost // (z - 1) + 1
    assert reduction == Q(65, 2)
    assert D * v < cutoff <= L and cost < (z - 1) * L
    dimension = z - cost // L
    assert dimension == 2029466635
    # Jet degree alone excludes TOTAL+1. For weight use the four
    # positive-slot partitions with a separate bound on the ordinate.
    total_bound = comb(v - ELL * (TOTAL + 1) + 5, 5)
    W1 = W - ELL * (WEIGHT + 1)
    v1 = v - ELL * ((WEIGHT + 4) // 4)
    counts = [1] * (W1 + 1)
    for i in range(1, 5):
        for j in range(i, W1 + 1):
            counts[j] += counts[j - i]
    weight_bound = (v1 + 1) * counts[W1]
    assert max(total_bound, weight_bound) < dimension
    assert 4 <= ELL <= m and ELL**3 <= 54 * (ELL - 3) ** 2
    assert 10 * TOTAL + 47 * WEIGHT >= 10 + 4 * 47
    assert (
        max(ELL * (10 * v + 47 * W), L + W + 5, 3 * (D + 2) * (v // ELL + 1))
        < h.B
        < p.P
    )
    print("primary", z, P, U, rank, cost, L, cutoff, L * (z - 1) - cost, dimension)
    print("common degree and weight exclusion dimensions", total_bound, weight_bound)


def profile(d, w, mu):
    """Physical support and centre for the 218 original quadratic grades."""
    if w == 8:
        assert d == 17
        return (360714, 269285, 485714, 29142, 1714285), 13
    if w == 9 and d >= 10:
        a, j = {10: (250400, 8), 11: (253200, 8), 12: (251900, 9)}[d]
        t = mu - 3 * d
        return (a + 100 * t, 171000, 340000, 22000, 1200000 - 2000 * t), j
    return (250400, 168550, 340000, 20250, 1198750), (
        3,
        4,
        5 if w == 9 else 4,
        5,
        6,
        7,
        8,
    )[d - 3]


def quadratic():
    counter = prices.cached_counter()
    results = []
    contacts = 0
    with (
        patch.multiple(sh, A=REFERENCE, G=REFERENCE - D + 4),
        patch.object(h.tc, "count", counter),
        patch.object(sh.triangular_profiles, "count", counter),
        wc.parameters(A),
    ):
        for w, lo, hi in ((9, 3, 12), (10, 3, 6), (11, 3, 6), (8, 17, 17)):
            for d in range(lo, hi + 1):
                floors = []
                for mu in range(max(3 * d, 15), min(5 * d, 3 * d + 2 * w) + 1):
                    (m, W, v, c, C), j = profile(d, w, mu)
                    scale = 14 if w == 8 else 20
                    assert v == 6800000 // scale
                    spec = tuple(scale * x for x in (m, W, c, C)), j, scale
                    with patch.object(sh, "profile", return_value=spec):
                        floor, grade, g, alpha, b = sh.compare(d, w, 2, mu)
                    assert grade == mu and b == m + j * alpha
                    wc.support((b, W, v, c, C))
                    floors.append((floor + A - REFERENCE, d, w, mu, g, alpha, b))
                    contacts += d + w + 1
                results.extend(floors)
                print("quadratic", min(floors), flush=True)
    assert len(results) == 218 and contacts == 4064
    assert min(results) == (27801, 12, 9, 41, 9, 3973, 288157)


def population(high, degree17):
    k, pc = p.k, p.pc
    assert (k, N, D, p.L3) == (2**29, 2**30, k - 1, k + 80)
    assert 10**4 < k < A < N and 0 < A - D < N // 4
    assert 6 * A >= N and 10 * (A - k) >= N
    assert N**2 - 14 >= N * (A - D) and 150 * A + 300 * k * N < N**2 * A
    _, W, v, _, _ = PRIMARY
    d0, w0 = TOTAL, WEIGHT
    x, y = 2 * v // ELL, 2 * W // ELL
    assert (d0, w0, x, y) == (80, 43, 169, 93)
    assert pc.guards(v, W, ELL, 0, (0,)) == 5024
    assert max(2 * v, 2 * W) < k - 2600
    assert max(k + 1300, 36**5 * v, N) < h.B == p.gb.ih.BUDGET < p.P
    for m, weight, degree, c, C in (*p.specs.values(), PRIMARY, hh.LIGHT, hh.MIDDLE):
        assert 0 < 4 * c <= weight and 3 * degree <= C
        assert max(weight, degree) < k - 2600
        assert (
            max(
                m + 50000,
                degree + 2 * weight + 1,
                C,
                degree * D,
                m * A + weight + G + 8000 * 20 * N,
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
        + pay(d0, w0, hh.LIGHT)
        + pc.vol(4, v, W) * K
        + three(x, y)
        + pay(d0, 11, hh.MIDDLE)
    )
    assert h.specs["light"][1] <= hh.LIGHT[1] and h.specs["light"][2] <= hh.LIGHT[2]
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
            isolated.append((hh.isolated_low.graph(d, w, 1) * (k + 4) ** 4, d, w))
    largest, degree, weight = max(isolated)
    assert (degree, weight) == (15, 8)
    # The split allowance is checked in split_covariance_half.split().
    single = max(cost for cost, d, w in isolated if w == 4)
    assert single >= 1563458322886841763096239186646726240
    other = 2 * pay(d0, 8, h.specs["adaptive"]) + max(pay(39, 11, prices.L), single)
    totals = ceil(common + largest), ceil(common + other)

    assert degree17 <= pay(39, 11, prices.L)
    assert len(isolated) == 166 and max(totals) < h.B
    print("isolated, deletion, reserve", *totals, h.B - max(totals))
    return max(totals)


def replay():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert nine_moment_half.A == A
    primary()
    quadratic()
    degree17 = seventeen_linear.verify(A)
    high = nine_moment_half.verify()
    assert high == 601901635468271523908032247173255026
    population(high, degree17)
    print("agreements, safe errors, first failure floor", A, N - A, N - A + 1)


if __name__ == "__main__":
    replay()
