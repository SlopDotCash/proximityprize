"""Combined half-rate comparisons with grade and excess intervals."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: banded_half.py")


from fractions import Fraction as Q
from math import ceil
from unittest.mock import patch

if __package__:
    from . import repeated_cubic_half as cubic
else:
    import repeated_cubic_half as cubic

h, p, D, N = cubic.h, cubic.p, cubic.D, cubic.N
A = 723225000
LIGHT = (1100, 796, 1483, 150, 5193)
ADAPTIVE = (383068, 276838, 516012, 38102, 1808343)


def alternate(sp, key):
    """Alternate support uses the same mixed-degree population bound."""
    m, W, v, c, C = sp
    assert 0 < 4 * c <= W <= h.specs[key][1] and 0 < v <= h.specs[key][2]
    assert C >= 3 * v and max(v, W) < h.k - 2600
    assert (
        max(m + 50000, v + 2 * W + 1, C, v * D, m * h.A + W + h.gamma + 8000 * 20 * N)
        < h.B
    )


def ordinary():
    t, g, eta = h.A, h.gamma, h.eta
    assert 0 < 2 * (3 * t - 4 * D + 8) <= eta < g < D and g > 18000000
    assert p.h.caps == (28, 26, 23, 20, 16, 10, 3)
    light, middle, linear = (h.specs[key] for key in ("light", "middle", "linear"))
    alternate(LIGHT, "light")
    h.compare(light, (3, 12, 2, 9))
    h.compare(LIGHT, (4, 12, 1, 12))
    h.compare(light, (1, 4, 1, 3), allowance=4)
    h.compare(middle, (2, 8, 2, 6), allowance=eta)
    gap = 18000000
    extra = D - 4 + 4 * (t - gap) - 3 * D
    for w, e in [(9, extra + 5 * (D - 4 - gap) + 9), (10, extra + 10)]:
        h.compare(middle, (3, w, 2, 15), allowance=g - gap)
        h.compare(middle, (3, w, 2, 15), e)
    h.compare(middle, (40, 4, 1, 120))
    for d, w in [(29, 4), (27, 5)]:
        h.compare(linear, (d, w, 1, 3 * d))
    # d = 4, 5 below the respective cuts have contact sum <= Delta.
    assert t <= 2 * D
    for d in (4, 5):
        cut = (6 - d) * D - 11
        assert (d - 3) * 2 * D + 2 * cut == d * D - 11 + cut
        h.compare(linear, (d, 10, 1, max(15, 3 * d)), cut)
    h.compare(linear, (6, 10, 1, 18))


def degree_ten():
    """The early coefficient saving and late height cut use the same excess."""
    sp = h.specs["linear"]
    t, g = h.A, h.gamma
    m, W, v, c, C = sp
    z, r, S = p.source(sp)
    l = 2560
    rho = Q(h.tc.rank(m + 12 * l, W, v, c, ((3, 2, C),))[2] - r, 12 * l)
    assert 0 < rho <= z and 10 * D - 9 > 7 * t
    lo = 0
    for hi, slope in ((850000000, Q(1, 3)), (1180000000, Q(19, 10))):
        assert lo < hi and slope * D <= lo + g
        early = p.tot(sp, l, 10, 9, 1, 48, ceil(Q(hi, D)), 1, m * t // D, True)
        assert 0 < early <= min(l * z, 2 * l * rho)
        save = 10 * D - 9 + g - 7 * t + hi
        a, b = slope.as_integer_ratio()
        tail = g * p.tot(
            sp, l, 10, 9, 1, 36, a, b, b * (m * t + l * save + W + g - 1) // D, False
        )
        p.check(
            ("degree ten", lo, hi),
            S - tail + (save - g) * early - 2 * l * rho * hi,
            m * z,
        )
        lo = hi
    h.compare(sp, (10, 9, 1, 36), lo, Q(5, 2))


def bands(sp, triple, highs, J, E, slope, V, K, center):
    """Use a shared large-excess, high-grade and high-variance comparison."""
    d = triple[0]
    low = 3 * d
    h.compare(sp, (*triple, low), E, slope)
    h.compare(sp, (*triple, highs[-1] + 1))
    h.compare(sp, (*triple, low), variance=V)
    for high in highs:
        h.terminal_band(sp, (*triple, low), high, J, E, V, K, center)
        low = high + 1


def stopped():
    for d, w in [(24, 6), (21, 7)]:
        h.stopped(
            "linear",
            (d, w, 1, 3 * d),
            3 * d + 10,
            153600,
            500000000,
            Q(5, 4),
            Q(1, 5000),
            126000000,
        )
    h.stopped(
        "linear", (17, 8, 1, 51), 58, 204800, 300000000, Q(5, 6), Q(1, 10000), 50000000
    )
    # Exclude d >= 12 first. The exact degree 11 comparison may use E > D.
    h.stopped(
        "linear", (12, 9, 1, 36), 44, 179200, 150000000, Q(5, 8), Q(1, 20000), 85000000
    )
    bands(
        h.specs["linear"],
        (11, 9, 1),
        (38, 42, 46),
        179200,
        675000000,
        Q(8, 5),
        Q(17, 100000),
        50000000,
        9,
    )
    alternate(ADAPTIVE, "adaptive")
    assert 317000000 < D
    bands(
        ADAPTIVE,
        (15, 8, 2),
        (52,),
        14500,
        317000000,
        Q(15, 16),
        Q(1, 12500),
        46000000,
        11,
    )


def replay(t):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    g = t - D + 4
    eta = p.gb.ci.fi.gamma(t, D) + 8
    print("agreements, gamma, eta", t, g, eta, flush=True)
    with (
        patch.multiple(h, A=t, gamma=g, eta=eta, alpha=Q(t, N)),
        patch.multiple(p, A=t, gamma=g, delta=t - D, eta=eta),
    ):
        H = cubic.retained(t)
        charge = p.population(H)
        ordinary()
        degree_ten()
        p.hh.local()
        h.quadratic()
        stopped()
    assert charge < h.B
    print(
        "safe errors, failure floor, maximum charge, reserve",
        N - t,
        N - t + 1,
        charge,
        h.B - charge,
    )


if __name__ == "__main__":
    replay(A)
