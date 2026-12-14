"""Complete half-rate replay at 723108067 agreements. See repriced-half.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: repriced_half.py")


from fractions import Fraction as Q
from math import ceil
from unittest.mock import patch

if __package__:
    from . import seventeen_linear
    from . import signed_half as sh
else:
    import seventeen_linear
    import signed_half as sh

s, p, h, prices, hh, wc = sh.s, sh.p, sh.h, sh.prices, sh.hh, sh.weighted_curvature
D, N = sh.D, sh.N
A, REFERENCE = 723108067, 723120000
G = A - D + 4
PRIMARY = (2480, 1853, 3317, 337, 11681)
MIDDLE_ALT = (256000, 184320, 345088, 27904, 1208320)
ELL = 40


def profile(d, w, q, mu):
    # Format as in signed_half.profile. Divide m,W,6800000,c,C by scale.
    if q == 1:
        assert d != 17 or w != 8
        if w == 8:
            return (5035500, 3894300, 771300, 23820100), 13 + (d >= 18), 2
        if w == 10:
            return (5008000, 3100000, 570000, 23975000), 6, 2
        assert w == 9
        m, W, c, C, j = {
            10: (2504, 1685, 319, 11900, 8),
            11: (2504, 1700, 319, 11900, 9),
            12: (2504, 1730, 319, 12000 if mu < 45 else 11900, 10),
            13: (2513, 1750, 323, 11900, 10),
            14: (2504, 1775, 323, 12000, 11)
            if mu < 51
            else (2513, 1775, 323, 11875, 11),
        }[d]
        return (2000 * m, 2000 * W, 2000 * c, 2000 * C), j, 2
    if d == 13 and w == 9:
        return (5040000, 3450000, 405000, 23740000), 10, 20
    if d == 7 and w in (10, 11):
        return (5008000, 3371000, 405000, 23975000), 5, 20
    if d == 18 and w == 8:
        return (5050000, 3770000, 408000, 24000000), 14, 14
    spec, j, scale = sh.profile(d, w, q, mu)
    return spec, 8 if (d, w) == (9, 9) else j, scale


def signed():
    """Freeze all prices at REFERENCE and adjust the normalized margin exactly."""
    linear = (
        [(d, 8, 1) for d in (16, 18, 19)]
        + [(d, 9, 1) for d in range(10, 15)]
        + [(7, 10, 1), (8, 10, 1)]
    )
    moved = [(13, 9, 2), (7, 10, 2), (7, 11, 2), (18, 8, 2)]
    quad = [
        (d, w, 2) for w, hi in [(9, 12), (10, 6), (11, 6)] for d in range(3, hi + 1)
    ] + [(17, 8, 2)]
    counter = prices.cached_counter()
    with (
        patch.multiple(sh, A=REFERENCE, G=REFERENCE - D + 4),
        patch.object(h.tc, "count", counter),
        patch.object(sh.triangular_profiles, "count", counter),
        wc.parameters(A),
    ):
        for rows, total, minimum in (
            (linear, 178, 272),
            (moved, 66, 16106),
            (quad, 218, 2545),
        ):
            margins = []
            contacts = 0
            for d, w, q in rows:
                floors = []
                for mu in range(max(3 * d, 15), min(5 * d, 3 * d + 2 * w) + 1):
                    spec = profile(d, w, q, mu)
                    with patch.object(sh, "profile", return_value=spec):
                        floor, grade, g, alpha, b = sh.compare(d, w, q, mu)
                    (m, W, c, C), j, scale = spec
                    assert grade == mu and b == m // scale + j * alpha
                    wc.support(
                        (b, W // scale, 6800000 // scale, c // scale, C // scale)
                    )
                    floors.append((floor + A - REFERENCE, mu, g, alpha, b))
                    contacts += d + w + 1
                margins.extend(floors)
                print("signed", d, w, q, min(floors), flush=True)
            assert len(margins) == total and min(margins)[0] == minimum > 0
            print("grades, contacts, minimum", total, contacts, minimum)


def ordinary():
    eta = p.gb.ci.fi.gamma(A, D) + 8
    assert 0 < 2 * (3 * A - 4 * D + 8) <= eta < G < D
    with (
        patch.multiple(h, A=A, gamma=G, eta=eta, alpha=Q(A, N)),
        patch.multiple(p, A=A, gamma=G, eta=eta, delta=A - D),
    ):
        h.compare(hh.LIGHT, (3, 12, 2, 15))
        h.compare(hh.LIGHT, (4, 12, 1, 12))
        h.compare(h.specs["light"], (1, 4, 1, 3), allowance=4)
        h.compare(hh.MIDDLE, (40, 4, 1, 120))
        h.compare(hh.MIDDLE, (2, 8, 2, 6), allowance=eta)
        h.compare(hh.MIDDLE, (14, 9, 2, 42))
        wc.support(MIDDLE_ALT)
        assert MIDDLE_ALT[1:3] == hh.MIDDLE[1:3]
        h.compare(MIDDLE_ALT, (8, 10, 2, 24))
        h.compare(h.specs["adaptive"], (19, 8, 2, 57))
        for d, w in ((24, 7), (20, 8), (15, 9), (9, 10), (6, 11)):
            h.compare(prices.L, (d, w, 1, 3 * d))


def primary():
    m, W, v, c, C = PRIMARY
    z, P, U = s.dimensions(W, v, c, C)
    rank = s.rank(*PRIMARY)
    cost = D * P - U + N * rank
    reduction = hh.hermite.FACTOR * (ELL - 1)
    L = m * A - reduction * G
    cutoff = cost // (z - 1) + 1
    assert reduction == Q(65, 2)
    assert (L - m + reduction) * (z - 1) <= cost < L * (z - 1)
    assert D * v < cutoff <= L and cutoff == 1787255298201
    assert z - cost // L == 7481
    assert 4 <= ELL <= m and ELL**3 <= 54 * (ELL - 3) ** 2
    assert 10 * (v // ELL) + 47 * (W // ELL) >= 10 + 4 * 47
    assert max(ELL * (10 * v + 47 * W), cutoff + 5, 3 * (D + 2) * 83) < h.B < p.P
    print(
        "primary Z,P,U,R,cost,L,cutoff,margin,count",
        z,
        P,
        U,
        rank,
        cost,
        L,
        cutoff,
        L * (z - 1) - cost,
        z - cost // L,
    )


def population(high, degree17):
    k, pc = p.k, p.pc
    assert (k, N, D, p.L3) == (2**29, 2**30, k - 1, k + 80)
    assert 10**4 < k < A < N and 0 < A - D < N // 4
    assert 6 * A >= N and 10 * (A - k) >= N
    assert N**2 - 14 >= N * (A - D) and 150 * A + 300 * k * N < N**2 * A
    _, W, v, _, _ = PRIMARY
    d0, w0 = v // ELL, W // ELL
    x, y = 2 * v // ELL, 2 * W // ELL
    assert (d0, w0, x, y) == (82, 46, 165, 92)
    assert pc.guards(v, W, ELL, 0, (0,)) == 4952
    assert max(2 * v, 2 * W) < k - 2600
    assert max(k + 1300, 36**5 * 3317, N) < h.B == p.gb.ih.BUDGET < p.P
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
    primary()
    ordinary()
    wc.adaptive(A)
    high = wc.retained(A)
    degree17 = seventeen_linear.verify(A)
    population(high, degree17)
    signed()
    print("agreements, safe errors, first failure floor", A, N - A, N - A + 1)


if __name__ == "__main__":
    replay()
