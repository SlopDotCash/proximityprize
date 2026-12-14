"""Half-rate certificate in docs/research/proximity-gap/graded-bases.md.

Run python3 -B scripts/probes/fourth_order_lists/graded_bases.py.
Both rank calculations use the rational cone routines in brion_bands.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: graded_bases.py")


import json
from fractions import Fraction
from functools import cache
from itertools import accumulate, pairwise
from math import ceil

if __package__:
    from . import taylor_base_points as tb
    from .graded_isolation import ISOLATED, LIGHT, LINEAR
    from .triangular_profiles import clipped
else:
    import taylor_base_points as tb
    from graded_isolation import ISOLATED, LIGHT, LINEAR
    from triangular_profiles import clipped

ih, ct, ci = tb.ih, tb.ct, tb.ci
N, K, D = tb.N, tb.K, tb.D
A, ELL = 723348684, 33
CAPS = (27, 25, 22, 19, 15, 9)
PRIMARY = ih.PRIMARY, ct.PRIMARY_TILTS[0]
MIDDLE = ((8000, 5792, 10784, 760), (3, 2, 37768))
QUADRATIC = ((600000, 431400, 808800, 56700), (3, 2, 2826000))


class Board(tb.Graded):
    """Only the clipped prefix and progression tables are needed, even at m=600000."""

    def __init__(self, support, tilt):
        self.m, self.W, self.v, self.c = support
        self.tilt = tilt
        assert tilt[:2] == (3, 2) and tilt[2] >= 3 * self.v
        self.Q = ct.cr.tq.table(self.W + 2, range(1, 5), (1, 2, 3, 4, 6, 9, 12))
        self.F = self.Q[0]
        self.P = list(accumulate(self.F, initial=0))
        # The initial support uses zero removals. graded_loss sets these
        # parameters on its own copy for each quotient chain.
        self.degree, self.mu = 1, 3


def recount(board):
    assert 0 < 4 * board.c <= board.W
    assert max(board.m * A, board.v + 2 * board.W + 1, board.tilt[2]) < ih.BUDGET
    data = ct.audit(board, board.tilt)
    assert clipped(board, (board.tilt,)) == tuple(
        data[key] for key in ("jets", "moment", "weight_moment", "rank")
    )
    assert data["jets"] == board.clipped_count(board.v, board.W, board.c, 0)
    return data


def tests(agreement):
    """Each tuple gives d,w,q, contact allowance, degree excess and mu."""
    gamma = agreement - D + 4

    def ordinary(d, w, q):
        return d, w, q, gamma, 0, 3 * d

    # Retain the two-derivative alternative and the frequency cutoff.
    higher = list(tb.higher_cuts(agreement))
    yield "light", LIGHT, (ordinary(3, 12, 2), ordinary(4, 12, 1), (1, 4, 1, 4, 0, 3))
    yield (
        "middle",
        MIDDLE,
        tuple(
            cut
            for cut in higher
            if cut[:3] in {(2, 8, 2), (3, 9, 2), (3, 10, 2), (40, 4, 1)}
        ),
    )
    yield (
        "linear",
        LINEAR,
        tuple(ordinary(d + 1, w, 1) for w, d in enumerate(CAPS, 4))
        + (ordinary(3, 10, 1),),
    )
    yield "graded_linear", ISOLATED, ((15, 8, 1, gamma, 0, 49),)
    yield "quadratic", QUADRATIC, ((12, 8, 2, gamma, 0, 40), ordinary(13, 8, 2))


def auxiliary(spec, cuts):
    board = Board(*spec)
    data = recount(board)
    m, W, v, _ = spec[0]

    def surplus(a):
        assert m * a + W < v * D
        signed = (
            m * a * data["jets"]
            - D * data["moment"]
            + data["weight_moment"]
            - N * data["rank"]
        )
        correction = tb.correction(board, a)
        return signed + correction, correction

    source, extra = surplus(A)
    margins = []
    for cut in cuts:
        d, w, q, gap, excess, mu = cut
        assert 4 * q <= w <= 4 * d and q > 0
        assert 0 <= gap < D and excess >= 0 and mu >= 3 * d
        loss = board.graded_loss(A, D, *cut)
        assert source > loss
        margins.append({"cut": cut, "loss": loss, "margin": source - loss})
    if spec == QUADRATIC:
        old = surplus(A - 1)[0] - board.graded_loss(
            A - 1, D, 12, 8, 2, A - 1 - D + 4, 0, 40
        )
        assert old == -6241095807996635631914559936760
        assert margins[0]["margin"] == 14473970567620667025937035017546
        data["previous_margin"] = old
    return dict(data, correction=extra, surplus=source, tests=margins)


def fourth_difference(values, step):
    for _ in range(4):
        values = [b - a for a, b in pairwise(values)]
    (delta,) = values
    return Fraction(delta, step**4)


def graph_count(r, d, w, shift):
    """Bounded hypersurface multiples, using the extra grading only at (15,8)."""
    limit = (w - 3) * r - w * shift
    parts = [1] + [0] * limit
    length = [0] * (limit + 1)
    for i in range(1, 5):
        for a in range(i, limit + 1):
            parts[a] += parts[a - i]
            length[a] += length[a - i] + parts[a - i]
    ans = 0
    for a in range(limit + 1):
        top = (d - 1) * r - d * shift
        if (d, w) == (15, 8):
            top = min(top, (57 * r - 64 * shift - a) // 4)
        assert top >= a
        ans += (top + 1) * parts[a] - length[a]
    return ans


def check_endpoint(d, w):
    """Check the degree caps on every displayed deformation term."""
    # Each pair is (total degree, derivative weight), before a power of Y0.
    graded = (d, w) == (15, 8)
    if w == 8:
        degrees = [d - i - int(graded) for i in (2, 4, 6, 3)]
        terms = (
            ((1, 4), (0, 0)),
            ((4, 8), (2, 8)),
            ((5, 5), (0, 0)),
            ((3, 9), (2, 8)),
            ((d - 1, 0), (5, 5), (2, 4), (2, 5), (0, 0)),
        )
    else:
        assert w == 9
        degrees = [d - i for i in (2, 3, 7, 5)]
        terms = (
            ((1, 4), (0, 0)),
            ((3, 9), (2, 8)),
            ((6, 6), (0, 0)),
            ((5, 10), (2, 8)),
            ((d - 1, 0), (6, 6), (3, 6), (2, 6), (0, 0)),
        )
    # S,H,R,B,C in that order, with no univariate multiplier for C.
    limits = (
        (d - 1, w - 4, 56),
        (d, w, 64),
        (d - 1, w - 3, 57),
        (d, w + 1, 65),
        (d - 1, w - 3, 57),
    )
    for power, row, (v, weight, cap) in zip([*degrees, 0], terms, limits, strict=True):
        assert power >= 0
        for t, a in row:
            assert power + t <= v and a <= weight
            if graded:
                assert 4 * (power + t) + a <= cap


def base_data(d, w, volume):
    """Count the five disjoint classes of simple points. Check every period residue."""
    if w == 8 and 12 <= d <= 15:
        offset = int(d == 15)
        points = (
            60 * (d - 1),
            70 * (d - 2 - offset),
            30 * (d - 4 - offset),
            60 * (d - 6 - offset),
            20 * (d - 3 - offset),
        )
        assert sum(points) == 240 * d - 740 - 180 * offset
        if offset:
            graded = Fraction(15 + 16 * (5**4 - 1), 24) + Fraction(8 * 5**3, 6) * (
                13 - Fraction(125, 48)
            )
            assert graded == volume - Fraction(422, 3) == Fraction(154747, 72)
            volume = graded
    elif w == 9 and d in (8, 9):
        points = (90 * (d - 1), 120 * (d - 2), 60 * (d - 3), 90 * (d - 7), 54 * (d - 5))
        assert sum(points) == 414 * d - 1410
    else:
        return None
    check_endpoint(d, w)
    for start in range(3, 15):
        counts = [
            graph_count(r, d, w, 0) - graph_count(r, d, w, 1)
            for r in range(start, start + 49, 12)
        ]
        assert fourth_difference(counts, 12) == volume
    return volume, points


def charges():
    _, W, v, _ = ih.PRIMARY
    d0, w0 = v // ELL, W // ELL
    assert (d0, w0) == (93, 51)
    B = Fraction(K * N, A)

    @cache
    def outside(r):
        weight = max(4 * ELL, W - ELL * r)
        assert (
            4 * ELL <= weight <= W
            and 10 * d0 + ih.POWER * (weight // ELL) >= 10 + 4 * ih.POWER
        )
        args = 2, A, weight, v, ELL, ih.POWER
        cost = ih.tc.cross_order.charge(*args, 0, 0) / 2
        assert ih.tc.cross_order.fourth.cost(*args, pinned=True)[0] <= cost
        return cost

    def deletion(s, t, spec):
        _, weight, total, _ = spec[0]
        assert s >= t >= 0
        return ci.deletion(s, t, total, weight) * B**3

    E, G = d0 - 1, w0 - 4
    assert 1 <= G <= E and 36 * E >= 25 * G
    singular = ci.second(4, E, G, d0, w0, E, G) * sum((2 * B) ** j for j in range(4))
    exceptions = (w0 + 1) * N**2
    assert all(
        LIGHT[0][i] <= MIDDLE[0][i] <= LINEAR[0][i] <= ISOLATED[0][i] for i in (1, 2)
    )
    quadratic = deletion(d0, 8, QUADRATIC)
    plain = (
        outside(0)
        + exceptions
        + singular
        + deletion(d0, w0, MIDDLE)
        + quadratic
        + deletion(39, 11, ISOLATED)
    )
    bases = []
    rows = []
    for volume, d, w in ih.volumes(CAPS):
        base = base_data(d, w, volume)
        if base:
            degree, points = base
            isolated = degree * K**4 - Fraction(sum(points), 6) * (K - 3) ** 4
            bases.append(
                {
                    "cell": (d, w),
                    "cases": points,
                    "degree": str(degree),
                    "isolated": ceil(isolated),
                }
            )
        else:
            isolated = volume * (K + 4) ** 4
        assert isolated > 0
        for r in range(w, w0 + 1):
            if 0 < r - w < 4:
                continue
            earlier = deletion(max(d0 - d, r - w), r - w, LIGHT if w >= 8 else MIDDLE)
            if w <= 7:
                earlier += quadratic
            last = deletion(max(d, w), w, LIGHT)
            parts = outside(r), singular, exceptions, earlier, last, isolated
            assert all(isinstance(x, (int, Fraction)) for x in parts)
            rows.append((sum(parts), (d, w, r), parts))
    worst = []
    for w in range(4, 10):
        value, cell, parts = max(row for row in rows if row[1][1] == w)
        worst.append(
            {"cell": cell, "ceiling": ceil(value), "parts": list(map(ceil, parts))}
        )
    top, cell, _ = max(rows)
    ceiling = ceil(max(top, plain))
    assert len(rows) == 4784 and cell == (15, 8, 8)
    assert ceiling == 151255994014620944053308125330683671977 < ih.BUDGET
    return {
        "rows": len(rows),
        "bases": bases,
        "no_split": ceil(plain),
        "worst": worst,
        "cell": cell,
        "ceiling": ceiling,
        "budget": ih.BUDGET,
        "slack": ih.BUDGET - ceiling,
    }


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert (N, K) == (2**30, 2**29) and 150 * A + 300 * K * N < N**2 * A
    for start in range(1, 7):
        assert fourth_difference(
            [tb.weighted_jets(start + 6 * i) for i in range(5)], 6
        ) == Fraction(1, 6)
    primary = ih.primary(A, ELL)
    assert all(primary[k] == v for k, v in recount(Board(*PRIMARY)).items())
    sources = {key: auxiliary(spec, cuts) for key, spec, cuts in tests(A)}
    assert [len(s["tests"]) for s in sources.values()] == [3, 5, 7, 1, 2]
    result = {
        "agreements": A,
        "safe_errors": N - A,
        "first_failure_floor": N - A + 1,
        "caps": CAPS,
        "primary": primary,
        "auxiliaries": sources,
        "charges": charges(),
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
