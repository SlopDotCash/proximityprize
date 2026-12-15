"""Run the retained linear comparison at the priced half-rate endpoint."""

from fractions import Fraction
from math import ceil
from unittest.mock import patch

if __package__:
    from . import deep_cubic_half as old
    from . import newton_half as new
else:
    import deep_cubic_half as old
    import newton_half as new


def retained(t):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    h, p, lm = old.h, old.p, old.lm
    gamma = t - new.D + 4
    alpha = Fraction(t, new.N)
    moment = Fraction(new.Q, new.DEN)
    assert new.LO <= t <= new.HI and 4 < gamma - new.GAP < gamma < new.D
    assert (new.N, new.D, new.M) == (old.N, old.D, old.M)
    assert new.LOSS == lm.BANDS
    assert alpha**2 < moment
    light = h.specs["light"]
    small = (3200, 2343, 4310, 434, 15097)
    for m, W, v, c, C in (small, light):
        assert 0 < 4 * c <= W and C >= 3 * v and max(v, W) < h.k - 2600
        assert (
            max(m + 50000, v + 2 * W + 1, C, v * new.D, m * t + W + gamma + 8000 * 20 * new.N)
            < h.B
        )
    with (
        patch.multiple(h, A=t, gamma=gamma, alpha=alpha),
        patch.multiple(p, A=t, delta=t - new.D, gamma=gamma),
    ):
        cell = (16, 8, 1, 48)
        h.compare(small, cell, allowance=gamma - new.GAP)
        h.compare(small, cell, variance=moment - alpha**2)
        h.compare(light, cell, allowance=4)
    high = 13 + 2 * lm.tail(small[2], small[1])
    fee = ceil(4 * p.L3**3 * p.pc.ci.second(4, 16, 9, 16, 8, light[2], light[1]))
    assert high < lm.tail(h.specs["linear"][2], h.specs["linear"][1])
    print("high, light, total", high, fee, high + fee)
    return high + fee


if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    new.verify()
    retained(723197989)
