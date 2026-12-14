"""Regular weight-eight linear cuts at 722400000 hits. See eight-7224.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: eight_7224.py")


from fractions import Fraction as F
from math import lcm
from types import SimpleNamespace
from unittest.mock import patch

if __package__:
    from . import eight_ungraded as u
else:
    import eight_ungraded as u

er, nw, ep = u.er, u.nw, u.ep
N, D, M = u.N, u.D, u.M
A = 722400000
GAMMA = A - D + 4
CUTOFF = 397621345
AFFINE = {**u.AFFINE, 34: (*u.COMMON, 25, 1911), 35: (*u.COMMON, 26, 1869)}
PRICES = (2338, 2336, 2333, 2331, 2329, 2327, 2324, 2340, 2337)
SCHEDULES = {
    21: (
        (47360515, 0),
        (34990621, 3723),
        (21571750, 7696),
        (7018034, 12005),
        (0, 16679),
    ),
    22: (
        (44635499, 0),
        (38679142, 1790),
        (32090524, 3703),
        (24802748, 5819),
        (16743487, 8159),
        (7830082, 10747),
        (0, 13610),
    ),
}
CEILING = 159747787120856455041561540159146681


def cost(d, schedules=SCHEDULES):
    """Regular population including the excluded roots in degrees 21 and 22."""
    assert 21 <= d <= 35
    if d in schedules:
        return len(schedules[d]) * er.prior.charge(d, 8, er.sp[2], er.sp[1]) + d - 3
    return er.prior.charge(d, 8, u.COMMON[2], u.COMMON[1])


def affine(d, grade=None, *, A=A, cutoff=CUTOFF):
    gamma = A - D + 4
    m, W, v, c, j, price = AFFINE[d]
    assert (grade is not None) == (d == 23)
    if grade is None:
        p, q, z, y, constant = u.supports(d, AFFINE[d][:4])
        rank = er.rank
    else:
        assert 46 <= grade <= 54 and 4 * c <= W <= v and 4 * (c - 1) <= W - 8 <= v - d
        j = 17 if grade <= 52 else 18
        price = PRICES[grade - 46]
        p = (W, v, c, ((2, 1, 429000),))
        q = (W - 8, v - d, c - 1, ((2, 1, 429000 - grade),))

        def dims(s):
            return ep.hl.dimensions(SimpleNamespace(W=s[0], v=s[1], c=s[2]), s[3])

        def rank(o, s):
            return ep.hl.rank(o, *s, k=100003)[2]

        Z, t, w = dims(p)
        y, a, b = dims(q)
        z = Z - y
        constant = -D * (t - a) + w - b
    L = m + price * j
    assert L > (price + 1) * (d + 8) and 0 < price * z < y and L < ep.BUDGET
    left = (A * L - price * (d * D - 8 + gamma)) * z + constant + (d * D - 8) * y

    def debit(g):
        o = L - price * g
        return N * (rank(o, p) - rank(o - g, q))

    worst = max(debit(g) for g in range(d + 9))
    if d == 22:
        assert (worst - left) // (y - price * z) + 1 == cutoff
        print("degree 22 excess cutoff", cutoff, flush=True)
        return
    floor = (left - worst) // ((L - price) * z)
    assert floor > 0
    print("degree, grade, floor", d, grade, floor, flush=True)
    return floor


def direct(row, A=A, cutoff=CUTOFF):
    """Reserve the extra excess cost before invoking the previous Newton test."""
    d, _, board, w, _ = row
    reserve = 0
    if w > M:
        assert d == 22
        _, _, z, y, _ = u.supports(d, board)
        unit = M * board[0] * z
        reserve = ((w - M) * y * (cutoff - 285294329) + unit - 1) // unit
    with patch.object(u, "A", A - reserve):
        u.direct(*row)


def verify_at(A, cutoff, schedules, ceiling):
    GAMMA = A - D + 4
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (D, N, M) == (2**29 - 1, 2**30, 10**8) and 722000000 <= A <= 722400000
    assert cutoff >= 285294329 and schedules.keys() == {21, 22}
    assert 6 * A >= N and 10 * (A - D - 1) >= N and D + 1301 < ep.BUDGET
    er.hp.bands()
    counter = er.prior.prior.sh.prices.cached_counter()
    num, den = (F(A, N) ** 2).as_integer_ratio()
    nw.polygons.cache_clear()
    er.ceilings.cache_clear()
    try:
        with (
            patch.multiple(
                nw, SCALE=lcm(*range(1, 20)), LO=A, HI=A, GAP=0, Q=num, DEN=den
            ),
            patch.multiple(u, A=A, GAMMA=GAMMA, SCHEDULES=schedules),
            patch.object(u.wc.h.tc, "count", counter),
            patch.object(er.prior.prior.sh.triangular_profiles, "count", counter),
        ):
            affine(22, A=A, cutoff=cutoff)
            for row in u.DIRECT:
                direct(row, A, cutoff)
            assert min(affine(23, g, A=A) for g in range(46, 55)) == 107523 - (
                722400000 - A
            )
            assert min(affine(d, A=A) for d in range(24, 36)) == 142731 - (
                722400000 - A
            )
            u.weighted()
    finally:
        nw.polygons.cache_clear()
        er.ceilings.cache_clear()
    assert cost(21, schedules) == 108629367603443799101718491675733348
    assert (
        max(cost(d, schedules) for d in range(21, 36)) == cost(22, schedules) == ceiling
    )
    return ceiling


def verify():
    return verify_at(A, CUTOFF, SCHEDULES, CEILING)


if __name__ == "__main__":
    print("maximum charge", verify())
