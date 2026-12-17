"""Recompute the sixteenth-rate certificate in shared-weight.md.

Run with assertions enabled. The three ranks, quotient boundaries, joint
factor inequalities and terminal partition maxima are all regenerated.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: shared_weight.py")


import json
from fractions import Fraction
from functools import cache
from math import ceil

if __package__:
    from . import separant_ladder as ladder
else:
    import separant_ladder as ladder

pc = ladder.pc
ELL = 40
PRIMARY = (4310, 6301, 13046, 918)
EARLY = (10805, 15441, 33166, 2135)
LATE = (32415, 46800, 99498, 6750)
RATIO = Fraction(503, 1000)
# Row q starts at weight 4q. Each entry is the last permitted degree.
CAPS = (
    (
        125,
        123,
        122,
        119,
        117,
        115,
        113,
        111,
        109,
        106,
        104,
        101,
        98,
        96,
        93,
        90,
        86,
        83,
        79,
        75,
        70,
        66,
        60,
        54,
        47,
        40,
        32,
        24,
        15,
    ),
    (
        116,
        114,
        112,
        110,
        107,
        105,
        102,
        100,
        97,
        94,
        92,
        88,
        85,
        82,
        78,
        74,
        69,
        65,
        59,
        53,
        46,
        39,
        31,
        23,
        13,
    ),
    (
        106,
        103,
        101,
        98,
        96,
        93,
        90,
        87,
        84,
        80,
        76,
        72,
        68,
        63,
        58,
        52,
        45,
        37,
        29,
        21,
        12,
    ),
    (94, 91, 88, 85, 82, 78, 74, 70, 66, 61, 55, 49, 42, 35, 27, 18, 9),
    (78, 75, 71, 66, 62, 56, 51, 44, 38, 30, 23, 14),
    (55, 49, 43, 37, 30, 22, 14),
    (18, 10),
)
# First excluded degrees at selected (weight, last degree) pairs.
CUTS = (
    (53, 27, 2),
    (59, 25, 3),
    (52, 26, 3),
    (46, 27, 3),
    (41, 28, 3),
    (37, 29, 3),
    (57, 25, 4),
    (50, 26, 4),
    (44, 27, 4),
    (40, 28, 4),
    (50, 26, 5),
    (44, 27, 5),
)


def late_phase(A, D, cells):
    """Only these additional boundaries need the larger auxiliary."""
    board, data = pc.low.auxiliary(LATE, A, D)
    m, W, v, c = LATE
    u = (m * A + W) // D + 1
    assert W < u <= v
    count = board.count(v, W, c) - board.count(v - 1, W, c)
    refund = count * (v - u + 1) * (D * (u + v) - 2 * (m * A + W)) // 2
    assert refund > 0
    surplus = data["surplus"] + refund
    tests = []
    for d, w, q in CUTS:
        assert (d, w, q) in cells
        test = pc.low.tangent.test(
            board, A, D, surplus, (d, w, q), "ordinary", A - D + 4
        )
        tests.append((test["margin"], d, w, q))
        cells = [(i, j, h) for i, j, h in cells if (j, h) != (w, q) or i < d]
    assert min(tests)[0] > 0
    data.update(
        start=u,
        refund=refund,
        refunded=surplus,
        tests=len(tests),
        weakest=min(tests),
        boundaries=tests,
    )
    return cells, data


def guards(dmax, weights):
    """Check the three classes of factors after clearing denominators."""
    _, W, v, _ = PRIMARY
    ordinary, large, other = Fraction(0), Fraction(0), Fraction(0)
    checked = 0
    for r in range(ELL):
        z = min(r, ELL - r)
        assert all(
            e * (2 * max(0, ELL - r * e) + z * (e - 1)) >= 2 * (ELL - r)
            for e in range(1, ELL + 2)
        )
        for d in (0, dmax):
            x = v - ELL * d
            V = 2 * x // ELL
            assert V == 2 * v // ELL - 2 * d
            for w in weights:
                y = W - ELL * w
                T = 2 * y // ELL
                assert 4 * ELL <= y <= x and 24 * V >= 25 * (T + 1)
                rhs = pc.phi288(V, T + 1, V, T, V, T)
                for j in range(4, min(T, y // max(1, r)) + 1):
                    G = j + 1
                    b = 2 * (y - r * j) + z * (j - 4)
                    big = r == ELL - 1 and 100 * j > 43 * T
                    if big:
                        assert 100 * j <= 52 * T and 100 * (y - r * j) < 21 * T * 31
                    companion = 100 * j <= 57 * T and (r <= 30 or 100 * j <= 21 * T)
                    # Endpoints i = si/s, with i >= j/4 from the slot weights.
                    for si, s in ((j, 4), ((V, 1) if 2 * r <= ELL else (x, r))):
                        a = 2 * (s * x - r * si) + z * (si - s)
                        E = max(si, s * G)
                        lhs = (
                            G
                            * G
                            * (
                                12 * G * (si * b + a * j)
                                + (36 * E - 25 * G * s) * j * b
                            )
                        )
                        ratio = Fraction(lhs * T, rhs * 2 * (ELL - r) * j * s)
                        if big:
                            large = max(large, ratio)
                        else:
                            ordinary = max(ordinary, ratio)
                            if companion:
                                other = max(other, ratio)
                        checked += 1
    assert ordinary <= RATIO and other <= large
    assert 52 * large + 48 * other <= 100 * RATIO
    return checked, {
        "ordinary": str(ordinary),
        "large": str(large),
        "companion": str(other),
    }


def verify():
    k = pc.N // 16
    D = k - 1
    _, W, v, c = PRIMARY
    d0, w0, q0 = v // ELL, W // ELL, c // ELL
    A, first = pc.primary(PRIMARY, ELL, D)
    cells, early = pc.auxiliary(EARLY, A, D, CAPS)
    dmax, wmax, qmax = map(max, zip(*cells, strict=True))
    assert dmax <= d0 and wmax <= 45 and 125 < w0 and qmax <= q0
    cells, late = late_phase(A, D, cells)
    checks, ratios = guards(dmax, (*range(wmax + 1), 46, 91, 126))
    B = Fraction(k * pc.N, A)
    K2 = 4 * B**2 + 2 * B + 1
    K3 = 8 * B**3 + K2
    proper = RATIO * (Fraction(8, 3) * B**3 + K2)

    @cache
    def outside(d, w):
        x, y = v - ELL * d, W - ELL * w
        V, T = 2 * x // ELL, 2 * y // ELL
        phi = Fraction(pc.phi288(V, T + 1, V, T, V, T), 288)
        assert phi == pc.ci.second(4, V, T + 1, V, T, V, T)
        return pc.vol(4, x, y) * K2, pc.vol(3, V, T) * K3, phi * proper

    @cache
    def deleted(d, w, support):
        assert d >= 0 and w >= 0
        return pc.sc.deletion(d, w, support[2], support[1]) * (k + 4) ** 3

    def interval(lo, hi):
        E, G = d0 - 1, hi - 4
        assert E >= G >= 1 and 36 * E >= 25 * G
        singular = pc.ci.second(4, E, G, d0, hi, E, G) * K3
        regular = pc.sc.deletion(d0, hi, v, W) * B**3 / (ELL - 1)

        def price(d, w, q):
            term = ladder.partitions(d, w, q) * (k + 4) ** 4 if q else 0
            parts = (
                *outside(d, max(lo, w)),
                singular,
                regular,
                deleted(d0 - d, hi - w, EARLY),
                deleted(dmax - d, wmax - w, LATE),
                term,
            )
            return sum(parts), (d, w, q), parts

        worst, where, parts = max(price(*cell) for cell in cells)
        return {
            "interval": (lo, hi),
            "maximizer": where,
            "ceiling": ceil(worst),
            "parts": list(map(ceil, parts)),
        }

    cases = [interval(0, 45), interval(46, 90), interval(91, 125), interval(126, w0)]
    ceiling = max(row["ceiling"] for row in cases)
    assert ceiling <= pc.tc.BUDGET
    assert A == 204413334 and checks == 1313124 and len(cells) == 7221
    return {
        "primary": first,
        "early": early,
        "late": late,
        "checks": checks,
        "ratios": ratios,
        "cells": len(cells),
        "cases": cases,
        "ceiling": ceiling,
        "slack": pc.tc.BUDGET - ceiling,
        "agreements": A,
        "first_failure_floor": pc.N - A + 1,
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(verify(), sort_keys=True))
