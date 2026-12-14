"""Two leading-coefficient tests at 723000000. See terminal-below-half.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: terminal_below_half.py")


from fractions import Fraction as F
from itertools import pairwise, product
from unittest.mock import patch

if __package__:
    from . import nine_both_half as nine
    from . import squarefree_layers_half as sq
else:
    import nine_both_half as nine
    import squarefree_layers_half as sq

A, E = 723000000, 610000000
D, N, M = nine.D, nine.N, nine.M
wc, h, p, lm = nine.wc, nine.h, nine.p, nine.lm
BANDS = {**nine.nine.BANDS, 10: (10, 5, 3, 2, 2, 1, 1, 1, 1, 1)}
PRICES = (
    (9, 11, 13, 45000000, F(45550, 100000)),
    (9, 14, 17, 12500000, F(45400, 100000)),
    (10, 8, 11, 45000000, F(45550, 100000)),
)


def ten():
    terms = [
        e
        for e in product(range(11), range(6), range(4), range(2))
        if lm.weight(e) <= 10
    ]
    columns = {e: lm.expand(e) for e in terms}
    for r, band in BANDS.items():
        targets = [e for e in terms if lm.weight(e) == 10 and sum(e) == r]
        assert targets and r == len(band) == band[0]
        for u, loss in enumerate(band):

            def row(e, loss=loss):
                return [
                    col[e] for f, col in columns.items() if lm.weight(f) >= 11 - loss
                ]

            basis = {}
            for e in terms:
                if lm.weight(e) < 10 - u or (lm.weight(e) == 10 and sum(e) < r):
                    lm.independent(basis, row(e))
            assert all(not lm.independent(basis, row(e)) for e in targets)


def moments():
    nine.nine.bands(last=2)
    ten()
    rows = nine.verify_duals()
    ((_, _, cost, s, b, z),) = [x for x in rows if x[0] == 9 and not x[1]]
    assert cost % N == 0
    with patch.object(lm, "BANDS", BANDS):
        states = nine.sv.local_tests(10, (), [], [], [], cost // N, s + M, b, z, [], [])
    assert states == 149
    rows.append((10, (), cost, s + M, b, z))
    print("extra length-ten states", states)
    for w, d, hi, gap, mom in PRICES:
        margins = []
        for r, part, cost, s, b, z in rows:
            j = r + sum(part)
            if r > w or j > hi:
                continue
            excess = (17 - j) * D + E
            margin = (
                M * ((j - 1) * D + A + 4 - w - gap)
                - cost
                - s * A
                - b * mom * N
                - z * excess
            )
            margins.append((margin // M, r, part))
        assert (len(margins), min(margins)[0]) == {
            (9, 11): (106, 13845544),
            (9, 14): (321, 429929),
            (10, 8): (57, 64470923),
        }[w, d]
        print("weight, degree, rows, worst", w, d, len(margins), min(margins))


def compare(q, sp):
    wc.support(sp)
    m, W, v, c, _ = sp
    Z, _, S = p.source(sp)
    J = h.tc.count([(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)], [wc.weight - W])
    scale = round(F(7 * Z, 9 * J))
    assert 0 < scale * A < m * N and m + scale < h.B
    print("last degree, scale, caps", q, scale, 2 * v, 2 * W)
    assert 2 * v <= 6897440 and 2 * W <= 3748800
    for w, d, hi, gap, mom in PRICES:
        if w == 10 and q == 2:
            continue
        cell = (d, w, q, 3 * d)
        variance = mom - h.alpha**2
        assert 0 < variance < F(1, 400) and h.gamma - gap > 4
        cutoff = (m - 1) * A + int(N * scale * variance)
        debit = J * N * (F(9, 14) * scale**2 * variance + F(3, 20) * scale)
        floors = tuple(
            x // (m * Z)
            for x in (
                S - h.loss(sp, cell, allowance=h.gamma - gap),
                S + (cutoff - m * A) * Z - debit - h.loss(sp, cell, cutoff=cutoff),
                S - h.loss(sp, cell, excess=(17 - d) * D + E),
            )
        )
        print("lower cell, upper degree, floors", cell, hi, floors, flush=True)
        assert (
            floors
            == {
                (1, 9, 11): (396441, 626571, 3871),
                (1, 9, 14): (26022, 110432, 6906),
                (1, 10, 8): (501096, 764245, 184886),
                (2, 9, 11): (417955, 691347, 21332),
                (2, 9, 14): (59755, 152089, 24045),
            }[q, w, d]
            and min(floors) > 0
        )


def quadratic():
    assert sq.A == 722000000 < A and sq.ap.GAMMA == 185129093
    sq.local()
    data = sq.counts(sq.FULL)
    z, t, u, rank, _ = data
    m, W, v, _, _ = sq.FULL
    mass = sq.ep.mass(sq.FULL, 1, 12, 8, 2)[2]
    assert 2 * mass == 966822676388414816576
    low = (m * sq.A * z - D * t + u - N * rank - 93000000 * mass) // (m * z)
    pts = (46500000, 56000000, 71000000, 94000000)
    floors = [
        sq.margin(sq.FULL, data, 15877, x, 2 * y * mass) for x, y in pairwise(pts)
    ]
    assert low == 13388 and floors == [13109, 26356, 68167]
    assert 2 * pts[-1] >= sq.ap.GAMMA
    assert (4 * v, 4 * W) == (107584, 58496)
    print("minimal weight, low and high", low, floors)


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert (N, D, M) == (2**30, 2**29 - 1, 10**10)
    assert 6 * A >= N and 10 * (A - D - 1) >= N and 150 * A + 300 * h.k * N < N * N * A
    quadratic()
    with wc.parameters(A):
        assert h.A == p.A == A and h.alpha == F(A, N) and h.gamma == A - D + 4
        moments()
        compare(1, nine.nine.SMALL)
        compare(2, nine.nine.hh.MIDDLE)


if __name__ == "__main__":
    verify()
