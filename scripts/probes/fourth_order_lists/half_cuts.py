"""Recompute the half-rate certificate in half-cuts.md, with assertions enabled."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: half_cuts.py")


import json
from fractions import Fraction
from math import ceil

if __package__:
    from . import graded_bases as gb
    from . import primary_cylinder as pc
else:
    import graded_bases as gb
    import primary_cylinder as pc

N, K, D, ELL = gb.N, gb.K, gb.D, gb.ELL
A = 723347518
L3 = K + 80
GRADED = ((120000, 87120, 161760, 16080), (3, 2, 566040))
QUADRATIC = ((1200000, 860700, 1617600, 110400), (3, 2, 5658000))


def tests():
    """One test covers every non-frequency quadratic at weight eight."""
    for key, spec, cuts in gb.tests(A):
        if key == "graded_linear":
            spec = GRADED
        elif key == "quadratic":
            spec = QUADRATIC
            cuts = ((12, 8, 2, A - D + 4, 0, 40),)
        yield key, spec, cuts


def auxiliary(spec, cuts):
    """Use triangular ranks and the positive-part width correction."""
    board = gb.Board(*spec)
    m, W, v, c = spec[0]
    assert 0 < 4 * c <= W and max(m * A + W, v + 2 * W + 1, spec[1][2]) < gb.ih.BUDGET
    z, p, u, r = gb.clipped(board, (board.tilt,))
    assert 0 <= r <= m * z and z == board.clipped_count(v, W, c, 0)

    def source(a):
        assert m * a + W < D * v
        extra = gb.tb.correction(board, a)
        return m * a * z - D * p + u - N * r + extra, extra

    free, correction = source(A)
    margins = []
    for cut in cuts:
        d, w, q, gap, excess, mu = cut
        assert 1 <= q and 4 * q <= w <= 4 * d
        assert 0 <= gap < D and excess >= 0 and mu >= 3 * d
        margin = free - board.graded_loss(A, D, *cut)
        assert margin > 0
        margins.append((margin, *cut))
    data = {
        "support": spec,
        "jets": z,
        "moment": p,
        "weight_moment": u,
        "rank": r,
        "surplus": free,
        "correction": correction,
        "tests": margins,
        "weakest": min(margins),
    }
    if spec == QUADRATIC:
        a = A - 1
        old = source(a)[0] - board.graded_loss(a, D, 12, 8, 2, a - D + 4, 0, 40)
        assert old <= 0
        data["previous_margin"] = old
    return data


def terminal():
    """Retain the six graded-base calculations for the isolated class."""
    for start in range(1, 7):
        values = [gb.tb.weighted_jets(start + 6 * i) for i in range(5)]
        assert gb.fourth_difference(values, 6) == Fraction(1, 6)
    rows = []
    special = []
    for volume, d, w in gb.ih.volumes(gb.CAPS):
        base = gb.base_data(d, w, volume)
        if base:
            degree, points = base
            cost = degree * K**4 - Fraction(sum(points), 6) * (K - 3) ** 4
            special.append(
                {
                    "cell": (d, w),
                    "degree": str(degree),
                    "points": points,
                    "ceiling": ceil(cost),
                }
            )
        else:
            cost = volume * (K + 4) ** 4
        assert cost > 0
        rows.append((cost, (d, w)))
    assert len(special) == 6
    value, cell = max(rows)
    return value, {
        "cell": cell,
        "cells": len(rows),
        "special": special,
        "ceiling": ceil(value),
    }


def verify():
    assert (N, K) == (2**30, 2**29) and 6 * A >= N and 10 * (A - K) >= N and K > 10**4
    assert 150 * A + 300 * K * N < N**2 * A and K + 1300 < gb.ih.BUDGET
    primary = gb.ih.primary(A, ELL)
    assert all(
        primary[key] == val for key, val in gb.recount(gb.Board(*gb.PRIMARY)).items()
    )
    _, W, v, _ = gb.PRIMARY[0]
    d0, w0 = v // ELL, W // ELL
    assert (d0, w0) == (93, 51)
    assert max(2 * v, 2 * W, *(max(spec[0][1:3]) for _, spec, _ in tests())) <= K - 2600
    checks = pc.guards(v, W, ELL, 0, (0,))
    B = Fraction(K * N, A)
    K2 = 1 + 2 * B + 4 * B**2
    factor = 4 * L3**3 + K2

    def threefolds(s, t):
        assert s > t >= 4
        phi = pc.ci.second(4, s, t + 1, s, t, s, t)
        return (pc.vol(3, s, t + 1) + phi) * factor + pc.vol(2, s, t) * K2

    def deletion(s, t, spec):
        assert s > t >= 4
        _, weight, total, _ = spec[0]
        return pc.ci.second(4, s, t + 1, s, t, total, weight) * 4 * L3**3

    assert all(gb.LINEAR[0][j] <= GRADED[0][j] for j in (1, 2))
    isolated, details = terminal()
    parts = {
        "small": pc.vol(4, v, W) * K2,
        "outside": threefolds(2 * v // ELL, 2 * W // ELL),
        "singular": threefolds(d0, w0),
        "exceptions": (w0 + 1) * N**2,
        "light": deletion(d0, w0, gb.LIGHT),
        "middle": deletion(d0, 11, gb.MIDDLE),
        "linear": deletion(39, 11, GRADED),
        "quadratic": deletion(d0, 8, QUADRATIC),
        "isolated": isolated,
    }
    ceiling = ceil(sum(parts.values()))
    assert min(parts.values()) >= 0 and ceiling <= gb.ih.BUDGET
    aux = {key: auxiliary(spec, cuts) for key, spec, cuts in tests()}
    assert [len(row["tests"]) for row in aux.values()] == [3, 5, 7, 1, 1]
    return {
        "agreements": A,
        "first_failure_floor": N - A + 1,
        "primary": primary,
        "auxiliary": aux,
        "guards": checks,
        "terminal": details,
        "parts": {key: ceil(x) for key, x in parts.items()},
        "ceiling": ceiling,
        "slack": gb.ih.BUDGET - ceiling,
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(verify(), sort_keys=True))
