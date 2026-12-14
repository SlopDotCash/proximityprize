"""Exact retained (16,8,1) comparisons using the extra cubic discriminant order."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: repeated_cubic_half.py")


from collections import Counter
from fractions import Fraction as Q
from math import ceil
from unittest.mock import patch

if __package__:
    from . import stopped_half as h
else:
    import stopped_half as h

p = h.prior
lm = p.lm
N, D, M = h.n, h.D, lm.SCALE
GAP = 5000000
MOMENT = Q(45402, 100000)
BANDS = ((48, 890000000, Q(2)), (56, 675000000, Q(8, 5)))


def cubic(t, weights):
    """Enumerate every g, including both sides of the new exceptional state."""
    c, s, q, w, z, v = weights
    assert min(c, q, w, z) >= 0 and v == 0 and 4 * z <= 3 * (M + w)
    assert lm.BANDS[6] == (6, 3, 2, 1, 1, 1)
    band = lm.BANDS[6] + (0,) * 10
    count = 0
    for a in range(4):
        for b in range(min(a, 3 - a) + 1):
            x, y = 3 * a, 3 * b
            for order in range(7):
                top = min(
                    x + order + 6 - band[order + x],
                    x
                    + y
                    + 2 * order
                    + 6
                    - min(u + band[u] for u in range(order, order + y + 1)),
                    15 + order - band[order],
                )
                assert top >= 0 and (order < 6 or top == x + order + 6)
                for g in range(top + 1):
                    charge = (
                        a * (a - 1)
                        + b * b
                        + (order == 0 and g > x + y)
                        + ((a, b, order, g) == (2, 1, 1, 13))
                    )
                    intercept = c + (M + w) * order + z * charge
                    slope = s - M * g
                    assert intercept >= 0 and intercept + slope + q >= 0
                    if -2 * q < slope < 0:
                        assert slope**2 <= 4 * q * intercept
                    count += 1
    assert count == 547
    mu, E, _ = BANDS[-1]
    assert mu <= 57
    margin = (
        M * (14 * D + t - GAP - 4)
        - s * t
        - c * N
        - q * MOMENT * N
        - w * (D + E)
        - 6 * z * D
    )
    return margin // M, 6, (3, 3, 3), E


def duals(t):
    assert (lm.N, lm.K, lm.D, M) == (N, h.k, D, 10**8)
    lm.check_bands()
    # The five stopped-half replacements followed by the four new rows.
    replacements = {
        (7, (1,) * 6): (345000000, -800000000, 1535000000, 21000000, 6400000, 0),
        (7, (2,) * 3): (282000000, -800000000, 1535000000, 31000000, 39100000, 0),
        (8, (1,) * 5): (344000000, -800000000, 1537000000, 16000000, 11200000, 0),
        (8, (1,) * 4): tuple(
            Q(x, 10)
            for x in (50072996071, -145660714286, 116785714286, 5000, 162500000, 0)
        ),
        (4, (1,) * 4 + (2,) * 4): tuple(
            Q(x, 10)
            for x in (
                50074175101,
                -146207417582,
                118672161172,
                5000,
                83333333,
                66666667,
                270833333,
                0,
                0,
            )
        ),
        (4, (1, 1, 2, 2, 2, 2, 2)): (
            1784800000,
            -5019207801,
            4678769826,
            20511178,
            30292214,
            2137302,
            22154002,
            0,
            0,
        ),
    }
    rows6 = {
        (1,) * 9: (1730, -2690, 11500, 60, 66, 0),
        (1,) * 3 + (2,) * 3: (4180, -9310, 16450, 100, 0, 332, 216, 0, 0),
        (3,) * 3: (1830, -5880, 13370, 420, 920, 0),
    }
    for part, row in rows6.items():
        replacements[6, part] = tuple(x * 100000 for x in row)
    margins = []
    for r, rows in lm.DUALS.items():
        parts = (
            part
            for m in range(16 - r, -1, -1)
            for part in lm.partitions(m)
            if all(d >= 2 for d in Counter(part).values())
        )
        for part, base in zip(parts, rows, strict=True):
            weights = replacements.pop((r, part), base)
            if (r, part) == (6, (3, 3, 3)):
                margins.append(cubic(t, weights))
            else:
                margins.append(h.check_local(r, part, weights))
    assert not replacements and len(margins) == 233 and min(margins)[0] > 0
    print("retained duals", t, len(margins), min(margins), flush=True)


def retained(t):
    """Verify the retained cell at t agreements. Return its high charge without Light."""
    if not __debug__:
        raise RuntimeError("Enable assertions")
    gamma = t - D + 4
    alpha = Q(t, N)
    assert GAP + 4 < gamma < D and alpha**2 < MOMENT
    linear = h.specs["linear"]
    ordinary = tuple(x // 8 for x in linear)
    small = tuple(x // 10 for x in p.hh.specs["linear"])
    light = h.specs["light"]
    for m, W, v, c, C in (linear, ordinary, small, light):
        assert 0 < 4 * c <= W and C >= 3 * v and max(v, W) < h.k - 2600
        assert (
            max(m + 50000, v + 2 * W + 1, C, v * D, m * t + W + gamma + 8000 * 20 * N)
            < h.B
        )
    cell = (16, 8, 1, 48)
    with (
        patch.multiple(
            h, A=t, GAP=GAP, MOMENT=MOMENT, BANDS=BANDS, gamma=gamma, alpha=alpha
        ),
        patch.multiple(p, A=t, delta=t - D, gamma=gamma),
    ):
        duals(t)
        for mu, E, slope in BANDS:
            h.compare(linear, (16, 8, 1, mu), E, slope)
        h.compare(ordinary, cell, allowance=gamma - GAP)
        h.compare(small, cell, variance=MOMENT - alpha**2)
        h.compare(light, cell, allowance=4)
    high, other, tight = (lm.tail(sp[2], sp[1]) for sp in (linear, ordinary, small))
    fee = ceil(4 * p.L3**3 * p.pc.ci.second(4, 16, 9, 16, 8, light[2], light[1]))
    assert (
        other + tight + 13 < high and high + fee == 602753255654021009871739180639129458
    )
    print("high, ordinary, tight, light", high, other, tight, fee)
    return high


if __name__ == "__main__":
    for t in (723225000, 723236500):
        retained(t)
