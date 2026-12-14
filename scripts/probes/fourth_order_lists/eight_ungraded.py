"""Weight-eight linear cuts at 722500000 hits. See eight-ungraded.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: eight_ungraded.py")


import json
from collections import Counter
from fractions import Fraction as F
from math import lcm
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import eight_ranges as er
else:
    import eight_ranges as er

nw, ep, wc = er.nw, er.ep, er.wc
N, D, M = er.N, er.D, er.M
A = 722500000
GAMMA = A - D + 4
COMMON = (140000, 120492, 188109, 24727)
AFFINE = {
    22: (50000, 43030, 67183, 8831, 17, 835),
    23: (*COMMON, 18, 2352),
    24: (*COMMON, 18, 2273),
    25: (*COMMON, 19, 2286),
    26: (*COMMON, 20, 2228),
    27: (*COMMON, 20, 2156),
    28: (*COMMON, 21, 2103),
    29: (*COMMON, 21, 2100),
    30: (*COMMON, 22, 2050),
    31: (*COMMON, 23, 2003),
    32: (*COMMON, 24, 1957),
    33: (*COMMON, 24, 1955),
}
SCHEDULES = {
    21: ((40160748, 0), (21501942, 5585), (1263866, 11577), (0, 18077)),
    22: ((37291764, 0), (25263431, 3553), (11958762, 7416), (0, 11689)),
}
# d, retained partition, support, content multiplier and upper-triangular pair prices.
DIRECT = (
    (21, (1,) * 12, (140000, 119431, 189554, 24342), M, (4543668,)),
    (21, (1,) * 13, (140000, 123220, 193260, 26180), M, (3853879,)),
    (22, (1,) * 12, COMMON, M, (4545454,)),
    (22, (1,) * 13, COMMON, 152049430, (4001300,)),
    (22, (1,) * 14, (140000, 122254, 189774, 25535), 147287500, (3506845,)),
    (
        22,
        (1,) * 8 + (2,) * 3,
        (100000, 89574, 137610, 20121),
        M,
        (2737537, 17109714, 10265820),
    ),
)


def cost(d):
    """Regular charge with root exclusions for the Newton rows only."""
    if d in SCHEDULES:
        return len(SCHEDULES[d]) * er.prior.charge(d, 8, er.sp[2], er.sp[1]) + d - 3
    assert d in AFFINE
    return er.prior.charge(d, 8, COMMON[2], COMMON[1])


def supports(d, board):
    m, W, v, c = board
    assert 4 * c <= W <= v and 4 * (c - 1) <= W - 8 <= v - d
    assert W <= er.sp[1] and v <= er.sp[2] and 2 * m < ep.BUDGET
    p = (W, v, c)
    q = (W - 8, v - d, c - 1)
    Z, t, w = er.dim(p)
    y, a, b = er.dim(q)
    assert Z > y > 0
    return p, q, Z - y, y, -D * (t - a) + w - b


def affine(d):
    m, W, v, c, j, price = AFFINE[d]
    p, q, z, y, constant = supports(d, (m, W, v, c))
    L = m + price * j
    assert L > (price + 1) * (d + 8) and 0 < price * z < y and L < ep.BUDGET
    left = (A * L - price * (d * D - 8 + GAMMA)) * z + constant + (d * D - 8) * y

    def debit(g):
        o = L - price * g
        return N * (er.rank(o, p) - er.rank(o - g, q))

    worst, g = max((debit(g), g) for g in range(d + 9))
    if d == 22:
        cutoff = (worst - left) // (y - price * z) + 1
        assert cutoff == 285294329
        print("degree 22 excess cutoff", cutoff, flush=True)
        return cutoff
    floor = (left - worst) // ((L - price) * z)
    assert (
        floor
        == {
            23: 74367,
            24: 242731,
            25: 447224,
            26: 638030,
            27: 836773,
            28: 985885,
            29: 1181224,
            30: 1366111,
            31: 1509169,
            32: 1612615,
            33: 1842965,
        }[d]
        > 0
    )
    print("affine degree, floor, contact", d, floor, g, flush=True)


def direct(d, part, board, w, prices):
    """Charge all sites using a supporting line to the multiplier rank."""
    m = board[0]
    p, q, z, y, constant = supports(d, board)
    lam, ds, pairs, states, _ = er.ceilings(8, part)
    d0 = 8 + sum(part)
    beta = y // z
    assert 0 < beta * z <= y and d0 <= d and w >= M
    missing = d - d0
    assert missing == 0 or (missing <= 2 and 1 in lam)
    charges = (0, 2) if missing == 2 else (0,)
    bill = 0
    used = [0] * len(lam)
    for (i, j), x in zip(pairs, prices, strict=True):
        assert x >= 0
        bill += x * ds[i] * (ds[j] - (i == j)) * D
        used[i] += x * (ds[j] - (i == j))
        used[j] += x * (ds[i] - (i == j))
    assert all(x <= w * t for x, t in zip(used, lam, strict=True))
    costs = []
    for ell in charges:
        order = m - beta * ell
        assert order > d + 8
        j = d - 5
        t = order - ell - j
        slope = er.rank(t, q) - er.rank(t - 1, q)
        base = er.rank(order, p) - er.rank(t, q) - j * slope
        assert 0 <= slope <= y
        costs.append(
            max(
                M * (base + slope * g)
                - y * (w * h + sum(x * a for x, a in zip(prices, cs, strict=True)))
                for g, cs, h in states
            )
        )
    left = m * A * z + constant + (d0 * D - 8) * y
    margin = M * left - y * bill - N * max(costs)
    assert margin > 0
    if w > M:
        assert not missing or missing == 1
        lower = (margin - 1) // ((w - M) * y) + 1
        assert lower - missing * D >= 285294329
        print(
            "degree, retained degrees, forced excess",
            d,
            ds,
            lower - missing * D,
            flush=True,
        )
    else:
        print(
            "degree, retained degrees, uniform floor",
            d,
            ds,
            margin // (M * y),
            flush=True,
        )


def intervals(d, curves):
    m, W, v, c, C = er.sp
    with wc.parameters(A):
        wc.support(er.sp)
        Z, _, S = wc.p.source(er.sp)
    L = ep.mass(er.sp, 1, d, 8, 1)[2]
    X = 82726
    assert C >= 3 * v + 2 * X and v + 3 * ((C - 3 * v) // 2) - 4 * X > m * (2 - F(A, N))
    _, i, j, a, r, _ = (ep.hl.LinearForm(e + (0,)) for e in ep.hl.I)
    box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
    P = wc.h.tc.count(box, [wc.weight - W])
    U = wc.h.tc.count(box, [wc.weight - W, i + j + a + r - X])
    J = F(9 * P - 2 * U, 7)
    K = 3 * P - 2 * U
    scale = round(Z / J)
    assert (P, U, scale) == (
        5209216725962606562,
        1778858162341403409,
        275784,
    ) and scale <= m
    hi = None
    for lo, j in SCHEDULES[d]:
        gain = S
        if hi is not None:
            V = F(j, 10**7)
            assert 0 <= lo < hi and 0 < 144 * V <= 1
            assert min(b - z * N * V / M for b, z in curves) > hi
            gain += (int(N * scale * V) - A) * Z - N * (
                J * scale**2 * V / 2 + F(K * scale, 12)
            )
        else:
            assert j == 0 and 0 < lo < GAMMA
        assert gain > (GAMMA - lo) * L
        hi = lo
    assert hi == 0


def weighted():
    old = {**nw.ROWS, **er.hp.EXTRA}
    previous = json.loads(Path(er.__file__).with_suffix(".json").read_text())[
        "weighted"
    ]
    extra = json.loads(Path(__file__).with_suffix(".json").read_text())
    new = {(r, tuple(part)): row for r, part, row in previous + extra}
    curves = {}
    for d in SCHEDULES:
        selected = []
        exclusions = {(8, part) for degree, part, *_ in DIRECT if degree == d}
        for r in range(3, 9):
            for mass in range(d - r + 1):
                for part in nw.parts(mass):
                    if 1 in Counter(part).values():
                        continue
                    key = r, part
                    if key in exclusions:
                        exclusions.remove(key)
                        continue
                    if key not in curves:
                        row = (
                            old[r, "".join(map(str, part))]
                            if r + mass <= 17
                            else new[key]
                        )
                        assert all(type(x) is int for x in row)
                        b, _ = nw.check_row(r, part, row)
                        curves[key] = (b, row[2])
                    selected.append(curves[key])
        assert not exclusions and len(selected) == {21: 790, 22: 984}[d]
        intervals(d, set(selected))
        print(
            "weighted degree, partitions, least intercept, charge",
            d,
            len(selected),
            min(selected),
            cost(d),
            flush=True,
        )


def replay():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (D, N, M, GAMMA) == (2**29 - 1, 2**30, 10**8, 185629093)
    assert 6 * A >= N and 10 * (A - D - 1) >= N and D + 1301 < ep.BUDGET
    er.hp.bands()
    counter = er.prior.prior.sh.prices.cached_counter()
    numerator, denominator = (F(A, N) ** 2).as_integer_ratio()
    nw.polygons.cache_clear()
    try:
        with (
            patch.multiple(
                nw,
                SCALE=lcm(*range(1, 20)),
                LO=A,
                HI=A,
                GAP=0,
                Q=numerator,
                DEN=denominator,
            ),
            patch.object(wc.h.tc, "count", counter),
            patch.object(er.prior.prior.sh.triangular_profiles, "count", counter),
        ):
            for d in AFFINE:
                affine(d)
            for row in DIRECT:
                direct(*row)
            weighted()
    finally:
        nw.polygons.cache_clear()
        er.ceilings.cache_clear()
    ceiling = max(cost(d) for d in range(21, 34))
    assert ceiling == 91284449783346545738035165805226683
    return ceiling


if __name__ == "__main__":
    print("maximum charge", replay())
