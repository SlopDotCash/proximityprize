"""Verify mixed-quadratic-layers.md and the independent weight-nine quadratic charge."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: mixed_quadratic_layers.py")


from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement as cwr
from itertools import pairwise, product
from math import ceil

if __package__:
    from . import adjacent_defect as ad
    from . import adjacent_layers as adjacent
else:
    import adjacent_defect as ad
    import adjacent_layers as adjacent

ap, sq = ad.ap, ad.sq
expand, independent, weight = ad.lm.expand, ad.lm.independent, ad.lm.weight
MIXED_CHARGE = 179240428062790232619100887698636800
MAX_CHARGE = 341726320556025446173841759358156800
COUNTS = (
    (3, 3, 3, 3, 4, 4, 4, 6, 9, 9, 7, 9, 6)
    + (5, 6, 5, 4, 4, 3, 4, 4, 3, 3, 2, 2, 2)
    + (1,) * 11
)

N, A, D, GAMMA = ap.N, ap.A, ap.D, ap.GAMMA
ALPHA = F(A, N)
U = (0, *range(2, 46))
CG, CJ = F(74, 1000), F(233, 1000)
CAP = sq.CAP
SCALE = 15877
SUPPORT = sq.FULL


def rows():
    ad.local(2)
    # Same translated blocks as adjacent_defect. Check the two valuations
    # and the ordinary equality test on B directly as well.
    E = [e for e in product(range(10), range(5), range(4), range(3)) if weight(e) <= 9]
    ex = {e: expand(e) for e in E}
    terms = [((0, 3, 1, 0), 2), ((1, 2, 0, 1), 1), ((2, 0, 1, 1), 2)]

    def test(lo, minimum, kind):
        cols = [ex[e] for e in E if weight(e) >= minimum]
        basis = {}
        for e in E:
            if weight(e) < lo or (weight(e) == 9 and sum(e) < 4):
                independent(basis, [col[e] for col in cols])
        target = (
            [col[0, 0, 0, 2] for col in cols]
            if kind == "C"
            else [sum(c * col[e] for e, c in terms) for col in cols]
        )
        assert len(cols) == len(basis)
        assert not independent(basis, target)
        print("row", kind, lo, minimum, "columns, rank", len(cols), len(basis))

    test(8, 8, "C")  # nu2(C) >= g-1
    for b in range(3):
        test(9 - b, 7 + b, "B")  # nu2(B) >= g-1
    test(6, 9, "B")  # nu1(B) = g-4 forces T exponent >= 4


def k(u):
    return max(F(8), F(3 * u, 5))


@cache
def peak(u, offset, y, bonus=0, v=-1, layers=4):
    """Exact maximum for one layer. v=-1 denotes the ordinary price."""
    assert 0 <= bonus <= y <= u // 2
    s = (
        ALPHA
        if u in (2, 3)
        else F(
            {0: 0, 4: 9700, 5: 8965, 6: 8646, 7: 8910, 8: 9200, 9: 9100, 10: 9500}.get(
                u, 9400
            ),
            10000,
        )
    )
    assert 0 <= s <= 1
    h = u + offset if u in (2, 3) else F(3 * (u + 1), 4)
    ratio = F(1)
    # Label 5/16 selects the second B option, overriding both h and ratio.
    if offset == F(5, 16) and u in (2, 3):
        ratio = F(1, 2) if u == 2 else F(21, 25)
        h = F(13, 16) + ratio * (u - F(1, 2))
    best = None
    for b in range(y, u - y + 1):
        cost = F(b * (b - 1) + y * y + bonus, 2 * (u - 1)) if u else F(0)
        a = 1 + ratio * b
        c = F(y - 1)
        base = -s * ratio * (cost - F(u, 4)) - (ratio * u + 1) / 2
        if v >= 0:
            a += F(v, layers)
            c += F(1 + v, layers)
            base -= F(v, layers)
        for lo, hi, slope in [(0, F(4, 5), a + c / 4), (F(4, 5), 1, a - c)]:
            p = min(F(hi), max(F(lo), ALPHA + (slope - h) / (2 * k(u))))
            val = (
                base
                + a * p
                + c * min(p / 4, 1 - p)
                - h * (p - ALPHA)
                - k(u) * (p - ALPHA) ** 2
            )
            if best is None or val > best:
                best = val
    return best


@cache
def normal(u, offset):
    return max(peak(u, offset, y) for y in range(u // 2 + 1))


def c_bounds():
    offset = F(3, 8)
    ordinary, exceptional = [], []
    for b, a in cwr(U, 2):
        if a + b > 45:
            continue
        correction = (k(a) + k(b) - 16) * CAP
        ordinary.append((normal(a, offset) + normal(b, offset) + correction, a, b))

        content = peak(a, offset, 0, 0, 1, 2) + peak(b, offset, 0, 0, 1, 2)
        exceptional.append((content + correction, a, b))
        if a >= 2:
            special = peak(a, offset, 1, 0, 0, 2) + peak(b, offset, 0, 0, 0, 2)
            exceptional.append((special + correction, a, b))
    print("C normal and exceptional", max(ordinary), max(exceptional), flush=True)
    assert max(ordinary) == (F(968559673, 13107200000), 6, 6) and max(ordinary)[0] < CG
    assert (
        max(exceptional) == (F(24412537049, 104857600000), 6, 3)
        and max(exceptional)[0] < CJ
    )


def mixed_bounds(budget):
    states = [
        (v, ys[::-1])
        for v in (0, 1, 2)
        for ys in cwr(range(4), 4)
        if v + sum(ys) == 3 and ys[-1] >= 1 + (v == 0)
    ]
    assert len(states) == 5
    # At fixed degree and slope only the largest intercept is needed.
    table = {(0, F(16)): (CG, ())}  # B = 0
    count = 0

    def tuples(rem, length, limit):
        if not length:
            yield ()
        else:
            for i in U:
                if i > min(rem, limit):
                    break
                for tail in tuples(rem - i, length - 1, i):
                    yield (i,) + tail

    for us in tuples(budget, 4, budget):
        if any(a - b == 1 for a, b in pairwise(us)):
            continue
        count += 1

        def price(offset, us=us):
            g = sum(normal(u, offset) for u in us)
            js = []
            for v, ys in states:
                if any(2 * y > u for y, u in zip(ys, us, strict=True)):
                    continue
                jumps = 1 + int(v == 0)
                es = ys if ys[0] == jumps else (jumps, 0, 0, 0)
                js.append(
                    sum(
                        peak(u, offset, y, bonus, v)
                        for u, y, bonus in zip(us, ys, es, strict=True)
                    )
                )
            t = F(2, 3)
            if js:
                diff = max(F(0), g - max(js))
                t = min(t, diff / (diff + CJ - CG))
            assert 0 <= t <= 2 * (1 - t)
            c = t * CG + (1 - t) * g
            if js:
                c = max(c, t * CJ + (1 - t) * max(js))
            return c, 16 * t + (1 - t) * sum(map(k, us))

        c, slope = min(price(F(1, 4)), price(F(5, 16)))
        key = sum(us), slope
        if key not in table or table[key][0] < c:
            table[key] = c, us
    assert count == 4706
    print("B budget, tuples", budget, count, flush=True)
    return [(degree, slope, c, us) for (degree, slope), (c, us) in table.items()]


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (N, A, D, GAMMA) == (2**30, 722000000, 2**29 - 1, 185129093)
    assert ap.DEGREES[9 - 4] == 47 and ceil(ap.layer(ap.T, 48, 9, 1)) > GAMMA
    assert SUPPORT == (20000, 14624, 26896, 2203, 94275)
    assert CAP == F(62, 10000) < F(2, 25) ** 2
    rows()
    c_bounds()
    table = mixed_bounds(43)
    m, wcap, dcap, _, _ = SUPPORT
    counts = sq.counts(SUPPORT)
    z, total, weight_sum, rank, positive = counts
    assert SCALE * A < m * N
    charges, margins = [], []
    for d in range(11, 48):
        mass = ap.ep.mass(SUPPORT, 1, d, 9, 2)[2]
        x = ceil(ap.layer(ap.W, d, 9, 2))
        first = x
        cuts = []
        while x <= GAMMA:
            var, witness = min(
                ((F(x - 56, N) - c) / slope, us)
                for size, slope, c, us in table
                if size <= d - 4
            )
            var = min(CAP, var)
            assert 0 < var <= CAP
            cutoff = (m - 1) * A + int(N * SCALE * var)
            debit = N * positive * (F(9, 14) * SCALE**2 * var + F(6, 25) * SCALE)
            surplus = cutoff * z - D * total + weight_sum - N * rank - debit
            y = min(GAMMA, ceil(surplus / mass) - 1 - 10000)
            assert x <= y and len(cuts) < 18, (d, cuts, x, y)
            floor = (surplus - y * mass) // (m * z)
            assert floor > 0
            margins.append((floor, d, x, y))
            cuts.append((y, floor, int(var * 10**9), witness))
            x = y + 1
        assert len(cuts) == COUNTS[d - 11]
        if d == 24:
            assert first == 124845736
            assert [cut[:2] for cut in cuts] == [
                (132239801, 118),
                (142336430, 118),
                (155502674, 118),
                (172537337, 117),
                (185129093, 98015),
            ]
        caps = len(cuts) * dcap + 56, len(cuts) * wcap
        assert 10 <= d and max(caps) < D + 1 - 2600
        charge = ceil(ap.ep.GRAPH * ap.ep.phi(d, 9, *caps))
        charges.append((charge, d, caps))
        print(
            "d, first, mass, (right, floor, V*1e9 floored, tuple)",
            d,
            first,
            mass,
            cuts,
            flush=True,
        )

    print("minimum normalized floor", min(margins))
    print("minimum normalized floor d>=24", min(row for row in margins if row[1] >= 24))
    print("maximum charge", max(charges))
    print("maximum charge d>=24", max(row for row in charges if row[1] >= 24))

    assert len(margins) == 128 and min(margins) == (96, 36, 153689404, 181598290)
    assert max(charges) == (MIXED_CHARGE, 22, (242120, 131616))
    assert max(row for row in charges if row[1] >= 24) == (
        136242377221982631147329319195989334,
        25,
        (161432, 87744),
    )
    assert adjacent.SUPPORT == SUPPORT and adjacent.SCALE == SCALE
    short = []
    covered = []
    for lo, hi, number, floor in adjacent.ROWS[2]:
        cuts = list(adjacent.intervals(2, lo, hi, counts))
        assert len(cuts) == number and min(cut[2] for cut in cuts) == floor > 0
        assert cuts[-1][0] == GAMMA
        covered.extend(range(lo, hi + 1))
        caps = number * dcap + 56, number * wcap
        assert max(caps) < D + 1 - 2600
        short.append((ceil(ap.ep.GRAPH * ap.ep.phi(hi, 9, *caps)), hi, caps))
    assert covered == list(range(11, 48))
    assert (
        max(short) == (MAX_CHARGE, 21, (484184, 263232)) and MAX_CHARGE > MIXED_CHARGE
    )
    census()
    return MAX_CHARGE


def census():
    """One quadratic leaves weight at most eight in other active factors."""

    def cost(w, d):
        return ceil(ap.ep.GRAPH * ap.ep.phi(max(d, w + 1), w, 129200, 70700))

    # The active product has weight <=17. After deleting the quadratic,
    # all other first directions have combined weight <=17-9.
    remaining_weight = 17 - 9
    other = max(cost(w, ap.DEGREES[w - 4]) for w in range(4, remaining_weight + 1))
    common = max(cost(w, d) for w, d in ap.ep.DEGREES.items())
    assert other == 157400076630553395243767785005465600
    assert MAX_CHARGE + other == 499126397186578841417609544363622400
    assert MAX_CHARGE + other <= common == 854248302679247313960229538420326400
    left = ap.ep.BUDGET + 1 - 6480995765648818804262219516799435850 - common
    assert left == 146759943553630590310599705471681762236
    print(
        "quadratic, other, common allowance, residual", MAX_CHARGE, other, common, left
    )


if __name__ == "__main__":
    verify()
