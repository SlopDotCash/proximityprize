"""Regular population at weights eight to ten. See affine-722350.md."""

import argparse
from fractions import Fraction
from math import lcm
from types import SimpleNamespace
from unittest.mock import patch

if __package__:
    from . import combined_7224 as base
else:
    import combined_7224 as base

e, a, s = base.eight, base.affine, base.signed
u, er, nw = e.u, e.er, e.nw
N, D, A = base.pr.N, base.pr.D, 722350000
GAMMA = A - D + 4
CUTOFF = 453784853
MAXIMUM = 7757159263955670273527207422825267248
SCHEDULES = {
    21: (
        (50960398, 0),
        (41731582, 2793),
        (31724003, 5756),
        (20868667, 8970),
        (9094646, 12456),
        (0, 16238),
    ),
    22: (
        (48307367, 0),
        (45388719, 908),
        (42161571, 1845),
        (38590010, 2882),
        (34639594, 4029),
        (30272439, 5297),
        (25440326, 6700),
        (20095039, 8252),
        (14184914, 9968),
        (7647958, 11866),
        (415288, 13966),
        (0, 16288),
    ),
}


def graded_direct(row):
    """Recompute the multiplier and both removed masses for every grade."""
    d, part, _, w, prices = row
    assert (d, part, w, prices) == (22, (1,) * 12, 10**8, (4545454,))
    board = (266125, 228935, 357407, 46981)
    m, W, v, c = board
    H = 805000
    assert W <= er.sp[1] and v <= er.sp[2] and 2 * m * N + 5 < e.ep.BUDGET
    assert 4 * c <= W <= v and 4 * (c - 1) <= W - 8 <= v - d

    def dims(p):
        return e.ep.hl.dimensions(SimpleNamespace(W=p[0], v=p[1], c=p[2]), p[3])

    p = (W, v, c, ((2, 1, H),))
    Z, T, U = dims(p)
    for mu in range(44, 53):
        q = (W - 8, v - d, c - 1, ((2, 1, H - mu),))
        Y, t, b = dims(q)
        assert 2 * v <= H and 2 * (v - d) <= H - mu and Z > Y > 0
        values = (p, q, Z - Y, Y, -D * (T - t) + U - b)
        print("direct grade", mu, flush=True)
        with patch.object(u, "supports", return_value=values) as supports:
            e.direct((d, part, board, w, prices), A, CUTOFF)
            supports.assert_called_once_with(d, board)


def eight():
    assert e.M == 10**8 and 722000000 <= A <= e.A
    assert CUTOFF >= 285294329 and D + 1301 < e.ep.BUDGET
    er.hp.bands()
    counter = er.prior.prior.sh.prices.cached_counter()
    num, den = (Fraction(A, N) ** 2).as_integer_ratio()
    nw.polygons.cache_clear()
    er.ceilings.cache_clear()
    try:
        with (
            patch.multiple(
                nw, SCALE=lcm(*range(1, 20)), LO=A, HI=A, GAP=0, Q=num, DEN=den
            ),
            patch.multiple(u, A=A, GAMMA=GAMMA, SCHEDULES=SCHEDULES),
            patch.dict(e.AFFINE, {36: (*u.COMMON, 27, 1991)}),
            patch.object(u.wc.h.tc, "count", counter),
            patch.object(er.prior.prior.sh.triangular_profiles, "count", counter),
        ):
            e.affine(22, A=A, cutoff=CUTOFF)
            for i, row in enumerate(u.DIRECT):
                if i == 2:
                    graded_direct(row)
                else:
                    e.direct(row, A, CUTOFF)
            assert min(e.affine(23, g, A=A) for g in range(46, 55)) == 57523
            assert min(e.affine(d, A=A) for d in range(24, 36)) == 92731
            assert e.affine(36, A=A) == 1289170
            u.weighted()
    finally:
        nw.polygons.cache_clear()
        er.ceilings.cache_clear()


def signed():
    old, nr = s.old, s.nr
    compare, moment, schedule = old.comparisons, old.moments, nr.schedule
    checked = []

    def upgraded(un, prices):
        for q in (1, 2):
            key = (10, 25, q, 8, (1,) * 8 + (2,) * 4)
            row = prices[(*key, 94)]
            assert all(prices[(*key, mu)] == row for mu in range(88, 95))
            assert (
                row[0] == [50000, 42013, 67994, 8482]
                and row[1] == 1
                and len(row[2]) == 2
            )
            prices[(*key, 95)] = row
        compare(un, prices)

    def repriced(source, prices, un):
        prices[4, (4,) * 5] = [9577101852, -23709570000, 31000000000, 448490000, 0]
        moment(source, prices, un)

    def track(*args):
        seq = schedule(*args)
        checked.append((min(step[3] for step in seq), len(seq)))
        return seq

    with (
        patch.multiple(old, comparisons=upgraded, moments=repriced),
        patch.object(nr, "schedule", track),
    ):
        assert s.verify(A) == MAXIMUM
    assert len(checked) == 1208 and min(checked)[0] == 114
    assert max(n for _, n in checked) == 11


def affine(full):
    assert a.eight is u and u.COMMON == (140000, 120492, 188109, 24727)
    counter = er.prior.prior.sh.prices.cached_counter()
    high, floors = {}, {}
    with (
        patch.object(u.wc.h.tc, "count", counter),
        patch.object(er.prior.prior.sh.triangular_profiles, "count", counter),
    ):
        for key in list(a.TABLE):
            q, w, d = key
            board, pair = (
                ((141150, 117000, 188700, 24700), (20, 1964 - 2 * q))
                if (w, d) == (10, 26)
                else (u.COMMON, a.TABLE[key])
            )
            assert (
                max(board) < base.pr.K - 2600
                and (board[0] + pair[0] * pair[1]) * N + 5 < base.pr.B
            )
            with patch.object(u, "COMMON", board), patch.dict(a.TABLE, {key: pair}):
                high[key] = a.cost(d, w, q)
                if full:
                    floors[key] = a.affine(*key, hits=A)
    if full:
        assert min(floors.values()) == floors[2, 10, 26] == 9380
        assert floors[1, 10, 26] == 11187 and floors[1, 9, 25] == 9883
    assert all(
        high[q, 10, 26] == q * 92578913325022859160307090494208000 for q in (1, 2)
    )
    assert max(high.values()) == 220449009986438626617427683402137600
    return high


def verify(full=False):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (N, D, GAMMA) == (2**30, 2**29 - 1, 185479093)
    assert 6 * A >= N and 10 * (A - D - 1) >= N and max(er.sp) < base.pr.K - 2600
    high = affine(full)
    low = {
        (q, w, d): s.cost(d, w, q)
        for w in s.TOP
        for d in range(s.LOW[w], s.TOP[w] + 1)
        for q in range(1, w - 7)
    }
    linear = {(1, 8, d): e.cost(d, SCHEDULES) for d in range(21, 36)}
    linear[1, 8, 36] = er.prior.charge(36, 8, u.COMMON[2], u.COMMON[1])
    assert linear[1, 8, 36] == 19404912218598636550780397634560000
    assert linear[1, 8, 21] == 130355241124132558922062190010880014
    assert (
        max(linear.values()) == linear[1, 8, 22] == 273853349350039637214105497415680011
    )
    cover = linear | low | high
    assert (len(linear), len(low), len(high), len(cover)) == (16, 9, 19, 44)
    assert set(cover) == {key for key in base.pr.TERMINAL if key[1] <= 10} | {
        (1, 8, 36)
    }
    assert (
        min(cover.values()) > 0
        and max(cover.values()) == cover[1, 9, 24] == MAXIMUM < base.pr.REMAINING
    )
    if full:
        signed()
        eight()
    print("agreements, triples, maximum", A, len(cover), MAXIMUM)
    return cover


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--full", action="count", help="recompute all terminal comparisons"
    )
    full = parser.parse_args().full
    if full and full > 1:
        parser.error("--full may be given at most once")
    verify(bool(full))
