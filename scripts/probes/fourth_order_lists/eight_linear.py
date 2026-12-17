"""Weight-eight regular linear cuts at 723000000 agreements. See eight-linear.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: eight_linear.py")


from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import lcm
from unittest.mock import patch

if __package__:
    from . import linear_last_half as prior
else:
    import linear_last_half as prior

ranges, earlier = prior.ranges, prior.prior
wc, nw, ep, sh = ranges.wc, ranges.nw, ranges.ep, earlier.sh
N, D, A = prior.N, prior.D, 723000000
GAMMA = A - D + 4
GAP, VARIANCE = 20000000, F(9, 10000)


def degree_eighteen():
    """Use all length and multiplicity partitions through total degree eighteen."""
    prices = ranges.prices
    prices.bands()
    assert (nw.N, nw.D, nw.M) == (N, D, 10**8)
    assert not nw.ROWS.keys() & prices.EXTRA.keys()
    rows = {**nw.ROWS, **prices.EXTRA}
    moment = F(A, N) ** 2 + VARIANCE
    margins = []
    states = 0
    nw.polygons.cache_clear()
    try:
        with patch.multiple(
            nw,
            LO=A,
            HI=A,
            GAP=GAP,
            Q=moment.numerator,
            DEN=moment.denominator,
            SCALE=lcm(*range(1, 16)),
        ):
            for r in range(3, 9):
                for total in range(19 - r):
                    for part in nw.parts(total):
                        if 1 in Counter(part).values():
                            continue
                        assert all(1 <= i <= 7 for i in part)
                        row = rows.pop((r, "".join(map(str, part))))
                        margin, count = nw.check_row(r, part, row)
                        margins.append((margin, r, part))
                        states += count
    finally:
        nw.polygons.cache_clear()
    assert all(r == 9 for r, _ in rows)
    assert (len(margins), states) == (388, 387029)
    assert min(margins) == (19445682, 3, (3,) * 5)
    print("degree 18 rows, states, least margin", len(margins), states, min(margins))
    sp = ranges.SUPPORT
    wc.support(sp)
    m, W, v, c, _ = sp
    z, _, surplus = wc.p.source(sp)
    mass = ep.mass(sp, 1, 18, 8, 1)[2]
    box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
    tuples = wc.h.tc.count(box, [wc.weight - W])
    scale = round(F(7 * z, 9 * tuples))
    assert scale == 19604 and scale * A < m * N and 0 < VARIANCE < F(1, 1000)
    cutoff = (m - 1) * A + int(N * scale * VARIANCE)
    debit = tuples * N * (9 * scale**2 * VARIANCE / 14 + F(scale, 10))
    ordinary = surplus - (GAMMA - GAP) * mass
    weighted = surplus + (cutoff - m * A) * z - debit - GAMMA * mass
    floors = (ordinary // (m * z), weighted // (m * z))
    assert floors == (68049, 130217)
    cost = 2 * prior.charge(18, 8, v, W) + 15
    print("degree 18 mass, floors, caps, charge", mass, floors, 2 * v, 2 * W, cost)
    return cost


def signed():
    """Recheck the two transferred prices and compute the new degree-21 prices."""
    counter = sh.prices.cached_counter()
    spec = (5035500, 3894300, 771300, 23820100)
    grades = contacts = 0
    costs = []
    with (
        patch.object(sh.h.tc, "count", counter),
        patch.object(sh.triangular_profiles, "count", counter),
    ):
        for d, center, reference, expected in [
            (19, 14, 723120000, 31401),
            (20, 15, 723080000, 140322),
            (21, 16, A, 206292),
        ]:
            results = []
            with (
                patch.multiple(sh, A=reference, G=reference - D + 4),
                patch.object(sh, "profile", return_value=(spec, center, 2)),
            ):
                for mu in range(3 * d, 3 * d + 17):
                    value, grade, g, alpha, b = sh.compare(d, 8, 1, mu)
                    assert grade == mu and b == spec[0] // 2 + alpha * center
                    wc.support((b, spec[1] // 2, 3400000, spec[2] // 2, spec[3] // 2))
                    results.append((value + A - reference, grade, g, alpha, b))
                    grades += 1
                    contacts += d + 9
            assert min(results)[0] == expected > 0
            if d == 21:
                assert min(results) == (206292, 63, 16, 42607, 3199462)
            costs.append(prior.charge(d, 8, 3400000, spec[1] // 2))
            print(
                "signed degree, minimum, charge", d, min(results), costs[-1], flush=True
            )
    assert (grades, contacts) == (51, 1479)
    return max(costs)


def replay():
    """Run inside wc.parameters(A). The charge returned covers degrees 17 through 21."""
    assert wc.h.A == wc.p.A == A and wc.h.gamma == GAMMA == 186129093
    assert 6 * A >= N and 10 * (A - D - 1) >= N and D + 1301 < ep.BUDGET
    assert ranges.A < A
    charge = max(ranges.COST, degree_eighteen(), signed())
    assert charge == 179375697895829299416361644045866666 < ep.BUDGET
    sp = prior.SUPPORT
    wc.support(sp)
    z, _, surplus = wc.p.source(sp)
    mass = ep.mass(sp, 1, 22, 8, 1)[2]
    margin = (surplus - GAMMA * mass) // (sp[0] * z)
    assert mass == 1322760838054451159870915726 and margin == 3956
    print("uniform degree 22 and higher, mass, floor", mass, margin)
    return charge


# Independent strengthening for degree eighteen only.
LOW = 722000000
QUINTIC = (
    (2435177022, -6890483839, 6127651377, 33620074, 0),
    (1312144797, -3548302960, 3642435783, 33619691, 0),
    (738333642, -1838894773, 2371110773, 33622372, 0),
    (425140488, -904597130, 1676581044, 33618969, 0),
)
BANDS = (
    (81638063, 0),
    (75833627, 155),
    (72419147, 243),
    (69237473, 325),
    (66094600, 406),
    (62951727, 487),
    (59847655, 567),
    (56743583, 647),
    (52087474, 767),
    (44986909, 950),
    (34200258, 1228),
    (13907386, 1751),
    (0, 2878),
)


def low_lines():
    """Return alternatives for each Newton partition, keeping all four quintic prices."""
    ranges.prices.bands()
    rows = {**nw.ROWS, **ranges.prices.EXTRA}
    square = F(LOW, N) ** 2
    lines = []
    nw.polygons.cache_clear()
    try:
        with patch.multiple(
            nw,
            LO=LOW,
            HI=LOW,
            GAP=0,
            Q=square.numerator,
            DEN=square.denominator,
            SCALE=lcm(*range(1, 16)),
        ):
            for r in range(3, 9):
                for total in range(19 - r):
                    for part in nw.parts(total):
                        if 1 in Counter(part).values():
                            continue
                        row = rows.pop((r, "".join(map(str, part))))
                        options = QUINTIC if (r, part) == (3, (3,) * 5) else (row,)
                        lines.append(
                            [
                                (
                                    nw.check_row(r, part, choice)[0],
                                    F(choice[2] * N, nw.M),
                                )
                                for choice in options
                            ]
                        )
    finally:
        nw.polygons.cache_clear()
    assert len(lines) == 388 and sum(map(len, lines)) == 391
    return lines


def secants(scale, tuples, curvature):
    """Prove a quadratic bound for real orders between exact integer ranks."""
    m, W, v, c, C = prior.SUPPORT
    assert scale * LOW < 199000 * N and scale * (N - LOW) < 98000 * N and 199000 < m

    @cache
    def rank(offset):
        return wc.h.tc.rank(m + offset, W, v, c, ((3, 2, C),))[2]

    slope = F(rank(1) - rank(-1), 2)
    intervals = 0
    for sign, limit in ((-1, 199000), (1, 98000)):
        x = 0
        while x < limit:
            y = min(limit, max(128, 9 * x // 8))
            a, b = sign * x, sign * y
            u, w = ((rank(t) - rank(0) - t * slope) / tuples for t in (a, b))
            gradient = (w - u) / (b - a)
            point = min(max(a, b), max(min(a, b), gradient / curvature))
            assert u + gradient * (point - a) - curvature * point**2 / 2 <= 2048
            intervals += 1
            x = y
    assert intervals == 122
    print("rank secants, slope", intervals, slope)


def lower():
    """Check the independent 722 million schedule, including every secant."""
    lines = low_lines()
    sp = prior.SUPPORT
    m, W, v, c, _ = sp
    with wc.parameters(LOW):
        wc.support(sp)
        z, _, surplus = wc.p.source(sp)
    mass = ep.mass(sp, 1, 18, 8, 1)[2]
    assert mass == 1430022686255596488429391238
    box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
    tuples = wc.h.tc.count(box, [wc.weight - W])
    curvature = F(97, 100)
    scale = round(z / (tuples * curvature))
    assert scale == 251932 and tuples == 1678718729162113231
    with patch.object(wc.h.tc, "count", sh.prices.cached_counter()):
        secants(scale, tuples, curvature)
    upper = None
    floors = []
    for lower_bound, j in BANDS:
        variance = F(j, 10**6)
        if upper is None:
            assert j == 0 and lower_bound < LOW - D + 4
            cutoff = m * LOW
            debit = 0
        else:
            assert j > 0 and 0 <= lower_bound < upper
            gap = (
                min(max(b - s * variance for b, s in options) for options in lines)
                - upper
            )
            assert gap > 0
            cutoff = (m - 1) * LOW + int(N * scale * variance)
            debit = tuples * N * (curvature * scale**2 * variance / 2 + 2048)
        margin = (
            surplus
            + (cutoff - m * LOW) * z
            - debit
            - (LOW - D + 4 - lower_bound) * mass
        )
        floors.append(margin // (m * z))
        upper = lower_bound
    assert upper == 0 and floors == [1452] * 12 + [434589]
    cost = len(BANDS) * prior.charge(18, 8, v, W) + 15
    print(
        "722 million floors, caps, population",
        floors,
        len(BANDS) * v,
        len(BANDS) * W,
        cost,
    )
    return cost


if __name__ == "__main__":
    lower()
    with wc.parameters(A):
        replay()
