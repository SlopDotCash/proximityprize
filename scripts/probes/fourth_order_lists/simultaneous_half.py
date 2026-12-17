"""Joint site orders from two derivative inequalities at half rate."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: simultaneous_half.py")


from fractions import Fraction as Q
from functools import cache
from types import SimpleNamespace
from unittest.mock import patch

if __package__:
    from . import affine_ten_half as ten
    from . import banded_half as b
    from . import deep_cubic_half as cubic
    from . import height_bands_half as height
    from . import split_covariance_half as cov
else:
    import affine_ten_half as ten
    import banded_half as b
    import deep_cubic_half as cubic
    import height_bands_half as height
    import split_covariance_half as cov

h, p, D, N = b.h, b.p, b.D, b.N
A = 723206598


@cache
def dimensions(W, v, c, C):
    return h.dimensions(SimpleNamespace(W=W, v=v, c=c), ((3, 2, C),))


@cache
def rank(j, W, v, c, C):
    return h.tc.rank(j, W, v, c, ((3, 2, C),))[2] if j > 0 else 0


def joint(sp, cell, dmax, high, J, price, bonus, center, lo, hi, slope):
    """Check every possible contact using g <= dmax+w by primitivity."""
    m, W, v, c, C = sp
    d, w, q, mu = cell
    assert 0 <= lo < hi and d <= dmax and 3 * d <= mu <= high
    assert 0 <= bonus <= price and (bonus == 0 or (w, q) == (9, 2))
    z, P, U = dimensions(W, v, c, C)
    assert p.source(sp) == (
        z,
        rank(m, W, v, c, C),
        m * h.A * z - D * P + U - N * rank(m, W, v, c, C),
    )
    I = m + center * price
    base = d * D - w + h.gamma

    def L(e):
        return I * h.A - price * (base + e) + bonus * (D - 4)

    assert 0 < L(hi) - J * (base + hi) and max(I + bonus, L(lo) + W + h.gamma) < h.B
    cost = h.loss(sp, cell, lo, slope, cutoff=L(lo), steps=J)
    W1, v1, c1, C1 = W - w * J, v - dmax * J, c - q * J, C - high * J
    assert W1 >= 4 * c1 > 0 and v1 > 0 and C1 >= 3 * v1
    z1, t1, _ = dimensions(W1, v1, c1, C1)
    j = 5 * v1 + 1
    assert rank(j, W1, v1, c1, C1) == j * z1 - t1

    def net(e):
        cut = L(e) - J * (base + e) + W1
        count, moment, _ = dimensions(W1, min(v - J * d, cut // D), c1, C - J * mu)
        return L(e) * z - D * P + U - cost - (cut * count - D * moment)

    def local(g):
        order = I - price * g + bonus * (g >= 10)
        assert order >= 0
        return rank(order - J * g, W1, v1, c1, C1) - rank(order, W, v, c, C)

    r, g = min((local(g), g) for g in range(dmax + w + 1))
    margins = [net(e) + N * r for e in (lo, hi)]
    print(
        "simultaneous",
        cell,
        high,
        "minimizer",
        g,
        "floors",
        [x // (m * z) for x in margins],
        flush=True,
    )
    assert min(margins) > 0
    return min(margins)


def middle(*, gap=18000000, hi=4650000000, slope=Q(9)):
    sp = h.specs["middle"]
    extra = D - 4 + 4 * (h.A - gap) - 3 * D
    assert 0 < gap < h.gamma and 0 < 2 * (3 * h.A - 4 * D + 8) <= h.eta < h.gamma < D
    h.compare(sp, (2, 8, 2, 6), allowance=h.eta)
    h.compare(sp, (40, 4, 1, 120))
    h.compare(sp, (3, 10, 2, 15), allowance=h.gamma - gap)
    h.compare(sp, (3, 10, 2, 15), extra + 10)
    cell = (3, 9, 2, 15)
    h.compare(sp, cell, allowance=h.gamma - gap)
    lo = 4340000000
    assert lo <= extra + 5 * (D - 4 - gap) + 9 and hi < 9 * D
    h.compare(sp, cell, hi, slope)
    assert 3 * 11 + 2 * 9 == 51
    joint(sp, cell, 11, 51, 1450, 417, 120, 9, lo, hi, Q(42, 5))


def linear(*, upper=None, bands=None, grade_ten=None):
    sp = h.specs["linear"]
    assert p.h.caps == (28, 26, 23, 20, 16, 10, 3)
    assert h.A <= 2 * D
    if upper is None:
        upper = sp
    for d in (4, 5):
        cut = (6 - d) * D - 11
        assert (d - 3) * 2 * D + 2 * cut == d * D - 11 + cut
        h.compare(upper, (d, 10, 1, 15), cut)
    h.compare(upper, (6, 10, 1, 18))
    for d, w in [(29, 4), (27, 5)]:
        h.compare(sp, (d, w, 1, 3 * d))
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
    h.compare(sp, (18, 8, 1, 54))
    h.compare(sp, (17, 8, 1, 63))
    h.compare(sp, (17, 8, 1, 51), 600000000, Q(4, 3))
    for mu in range(51, 63):
        joint(sp, (17, 8, 1, mu), 17, mu, 128000, 28400, 0, 13, 0, 600000000, Q(1, 3))
    (bands or height.weight_nine)()
    (grade_ten or ten.degree_ten)(h.A)


def replay(t, *, middle_check=None, linear_check=None):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    g = t - D + 4
    eta = p.gb.ci.fi.gamma(t, D) + 8
    print("agreements, gamma, eta", t, g, eta, flush=True)
    with (
        patch.multiple(h, A=t, gamma=g, eta=eta, alpha=Q(t, N)),
        patch.multiple(p, A=t, gamma=g, delta=t - D, eta=eta),
    ):
        b.alternate(b.LIGHT, "light")
        h.compare(b.LIGHT, (3, 12, 2, 15))
        h.compare(b.LIGHT, (4, 12, 1, 12))
        h.compare(h.specs["light"], (1, 4, 1, 3), allowance=4)
        (middle_check or middle)()
        charge = p.population(cubic.retained(t))
        cov.adaptive()
        (linear_check or linear)()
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
