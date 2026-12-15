"""Multiplicity transfer and independent resultant prices in compressed-eliminant.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from types import SimpleNamespace

if __package__:
    from . import critical_product as cp
else:
    import critical_product as cp

M, W, V, C, GRADE = 256000, 189000, 342000, 29000, 1210000
ELL, CUT = 2436, 2037
BASE = Fraction(4, ELL)
Q0 = 5 * C // ELL


def hermite():
    """Dimension, cost and strict multiplicity comparison for the second source."""
    hl = cp.hl
    tilt = ((3, 2, GRADE),)
    z, degree, weight = hl.dimensions(SimpleNamespace(W=W, v=V, c=C), tilt)
    rank = hl.rank(M, W, V, C, tilt)[2]
    cost = cp.D * degree - weight + hl.N * rank
    margin = 6 * (M * cp.A * z - cost) - 5 * (ELL - 1) * cp.GAMMA * z
    assert z == 561350622075740677851580
    assert cost == 103544612563402033779250092875267982998
    assert 0 < margin == 419310353214509978504846235857512
    height = cost // z
    assert height == 184456217720965
    print("monomials, cost, strict margin, height", z, cost, margin, height)
    return height


def prices(e, T, t, primary):
    """Prices on last degree and the part of the grading above its minimum."""
    if e < CUT:
        mult = Fraction(4, ELL - e)
        return mult * (T - e * t), mult * (C - e)
    return Fraction(primary), Fraction(cp.C)


def row(T, t, primary, product, xprice, yprice):
    """Maxima after charging compressed factors, then sum four budgets."""
    assert T >= C * t and product >= 5 * t and primary >= cp.C * t
    assert BASE * C >= 1 and 0 < CUT <= ELL - 4 < ELL < C
    assert max(T, primary, product) * C * 2 * ELL < 2**254
    q, u = Fraction(0), Fraction(0)
    for e in range(ELL + 1):
        x, y = prices(e, T, t, primary)
        b = max(1, 5 * e // ELL)
        if e:
            q = max(q, (x - BASE * b * T) / e)
            u = max(u, (y - BASE * b * C) / e)
        assert x <= BASE * b * T + xprice * e
        assert y <= BASE * b * C + yprice * e
    # For e >= ELL, x and y are constant while both majorants increase.
    assert (max(q, t * u), u) == (xprice, yprice)
    q = xprice
    assert q >= t * u
    T0 = 5 * T // ELL
    total = BASE * (Q0 * (T - C * t) + C * T0) + q * C + u * (T - C * t)
    pairs = max(r * product - r * (r + 1) // 2 * t for r in range(5))
    assert pairs == 4 * product - 10 * t
    cap = int(total) + pairs
    print(
        "grading, compressed, prices, single, pairs, total",
        T,
        T0,
        q,
        u,
        int(total),
        pairs,
        cap,
    )
    return cap


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    assert (cp.A, cp.D, cp.GAMMA, cp.C) == (722000000, 536870911, 185129093, 401)
    assert Q0 == 59
    height = hermite()
    y = Fraction(4421, 42777)
    caps = (
        row(V, 1, cp.V, 64, Fraction(5853173, 10332700), y),
        row(W, 4, cp.W, 20, 4 * y, y),
        row(
            height,
            cp.D - 4,
            cp.L - 1,
            cp.HEIGHT,
            Fraction(37885670381190617, 123992400),
            y,
        ),
    )
    assert caps == (112726, 45073, 60842521857112)


if __name__ == "__main__":
    verify()
