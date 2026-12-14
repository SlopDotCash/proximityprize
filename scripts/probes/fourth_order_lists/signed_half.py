"""Signed quotient cuts and population at half rate. See signed-half.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: signed_half.py")


from fractions import Fraction as Q
from math import ceil
from unittest.mock import patch

if __package__:
    from . import hermite_half as hh
    from . import triangular_profiles, weighted_curvature
else:
    import hermite_half as hh
    import triangular_profiles
    import weighted_curvature

s, p, h, prices, D, N = hh.s, hh.p, hh.h, hh.prices, hh.D, hh.N
A = 723145000
G = A - D + 4


def profile(d, w, q, mu):
    """Unscaled (anchor, weight, fourth degree, grade), centre and divisor."""
    if q == 2:
        if w == 8:
            return (5050000, 3770000, 408000, 24000000), 13, 14
        return (
            (5008000, 3371000, 405000, 23975000),
            (3, 4, 4, 5, 6, 7, 7, 8, 9, 10)[d - 3],
            20,
        )
    if w == 8:
        if d == 17 and mu <= 59:
            return (5025455, 3901615, 773855, 23970215), 13, 2
        return (5035500, 3894300, 771300, 23820100), 13 + (d == 18), 2
    if w == 10:
        return (5008000, 3100000, 570000, 23975000), 6, 2
    if d == 14 and mu <= 45:
        return (5015995, 3396701, 641770, 23874250), 11, 2
    if d >= 13:
        return (5025835, 3428333, 646410, 23750250), d - 3, 2
    return (5008000, 3371000, 638000, 23975000), d - 2, 2


def compare(d, w, q, mu):
    ex = 10**9 if (d, w, q) == (16, 8, 1) else 0
    (m, W, c, C), center, scale = profile(d, w, q, mu)
    m, W, v, c, C = (i // scale for i in (m, W, 6800000, c, C))
    cap = (h.specs["adaptive"] if w == 8 else hh.MIDDLE) if q == 2 else prices.L
    assert v <= cap[2] and W <= cap[1]
    st = W, v, c, C
    ed = W - w, v - d, c - q, C - mu
    for x, y, r, L in (st, ed):
        assert 0 < 4 * r <= x < y and 3 * y <= L
    z, P, U = s.dimensions(*st)
    y, P2, U2 = s.dimensions(*ed)
    base = d * D - w + ex + G
    seed = y // (z - y)

    def debit(alpha, g):
        order = m + alpha * (center - g)
        return N * (s.rank(order, *st) - s.rank(order - g, *ed))

    # Choose a price near the equal-cost secant, then check every contact.
    g0 = base // A
    diff = (debit(seed, g0) - debit(seed, g0 + 1)) // (A * (z - y))
    alpha = seed - max(0, diff)
    b = m + alpha * center
    den = (b - alpha) * (z - y)
    assert 0 < alpha <= seed and den > 0 and b > (alpha + 1) * (d + w)
    F = (b * A - alpha * base) * (z - y) - D * (P - P2) + U - U2 + (d * D - w + ex) * y
    cost, g = max((debit(alpha, g), g) for g in range(d + w + 1))
    assert F > cost, (d, w, q, mu, (F - cost) // den, g)
    return (F - cost) // den, mu, g, alpha, b


def terminal(linear):
    """All exact grades between the degree and weight bounds."""
    rows = (
        (
            [(d, 8, 1) for d in (16, 17, 18)]
            + [(d, 9, 1) for d in range(10, 15)]
            + [(7, 10, 1)]
        )
        if linear
        else (
            [
                (d, w, 2)
                for w, hi in [(9, 12), (10, 6), (11, 6)]
                for d in range(3, hi + 1)
            ]
            + [(17, 8, 2)]
        )
    )
    checks = 0
    for d, w, q in rows:
        gs = range(max(3 * d, 15), min(5 * d, 3 * d + 2 * w) + 1)
        print((d, w, q), min(compare(d, w, q, g) for g in gs), flush=True)
        checks += len(gs)
    print("checks", checks, flush=True)


def primary_and_population(high):
    # Preserve the old full ledger, enlarged only for the change in kn/A.
    assert 0 < A <= hh.A and 10 * (A - p.k) >= N and 6 * A >= N
    assert N * N - 14 >= N * (A - D) and 150 * A + 300 * p.k * N < N * N * A
    assert 0 < A - D < N // 4
    old = hh.population(high)
    ceiling = ceil(old * Q(hh.A, A) ** 2)
    assert ceiling < h.B
    m, W, v, c, C = p.specs["primary"]
    ell = hh.ELL
    assert (m, W, v, c, C, ell) == (2480, 1843, 3317, 401, 11681, 40)
    z, total, weight = s.dimensions(W, v, c, C)
    cost = D * total - weight + N * s.rank(m, W, v, c, C)
    L = m * A - hh.hermite.FACTOR * (ell - 1) * G
    cutoff = 1 + cost // (z - 1)
    assert D * v < cutoff <= L and cutoff == 1787284083594
    assert z - cost // L >= 2 and ell**3 <= 54 * (ell - 3) ** 2
    assert max(ell * (10 * v + 47 * W), cutoff + 5, 3 * (D + 2) * 83) < h.B < p.P
    print("primary margin and count", L * (z - 1) - cost, z - cost // L)
    print("population ceiling and reserve", ceiling, h.B - ceiling)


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
        h.compare(hh.MIDDLE, (13, 9, 2, 39))
        h.compare(hh.MIDDLE, (7, 10, 2, 21))
        h.compare(h.specs["adaptive"], (18, 8, 2, 54))
        for d, w in ((24, 7), (19, 8), (15, 9), (8, 10), (6, 11)):
            h.compare(prices.L, (d, w, 1, 3 * d))


def replay():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    weighted_curvature.adaptive(A)
    primary_and_population(weighted_curvature.retained(A))
    ordinary()
    counter = prices.cached_counter()
    with (
        patch.object(h.tc, "count", counter),
        patch.object(triangular_profiles, "count", counter),
    ):
        terminal(True)
        terminal(False)
    print("agreements, safe errors, first failure floor", A, N - A, N - A + 1)


if __name__ == "__main__":
    replay()
