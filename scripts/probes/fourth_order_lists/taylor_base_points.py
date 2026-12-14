"""Half-rate certificate using weighted Taylor jets at singular base points.

Run python3 -B scripts/probes/fourth_order_lists/taylor_base_points.py.
The geometric argument is in docs/research/proximity-gap/taylor-base-points.md.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: taylor_base_points.py")


import itertools
import json
from fractions import Fraction
from math import ceil, comb

if __package__:
    from . import isolated_half as ih
    from .graded_isolation import correction
    from .graded_tilt import Graded
else:
    import isolated_half as ih
    from graded_isolation import correction
    from graded_tilt import Graded

ct, ci = ih.ct, ih.ci
N, K, D = ih.N, ih.K, ih.D
A, ELL, U = 723445878, 34, 15000000
CAPS = (26, 24, 21, 18, 13, 6)
HIGHER = ct.AUXILIARIES[0]["higher"]
LINEAR = ct.AUXILIARIES[0]["linear"]


def weighted_jets(m):
    """Length below weight m, counting the two weight-one slots together."""
    return sum(
        comb(m - 3 * i - 2 * j + 1, 2)
        for i in range((m - 1) // 3 + 1)
        for j in range((m - 1 - 3 * i) // 2 + 1)
    )


def base_points(d):
    """The five disjoint root cases of the explicit deformation."""
    cases = (
        4 * 5 * 3 * (d - 1),
        5 * 2 * 7 * (d - 2),
        5 * 3 * 2 * (d - 4),
        4 * 3 * 5 * (d - 6),
        4 * 5 * (d - 3),
    )
    assert 10 <= d <= 13 and sum(cases) == 240 * d - 740
    return sum(cases)


def higher_cuts(agreement):
    """Yield d,w,q, contact allowance, degree excess, graded subtraction."""
    gamma = agreement - D + 4
    assert 0 < U < gamma < D
    yield 2, 8, 2, ci.fi.gamma(agreement, D) + 8, 0, 6
    yield 12, 8, 2, gamma, 0, 40
    yield 13, 8, 2, gamma, 0, 39
    yield 3, 9, 2, gamma - U, 0, 9
    extra = D - 4 + 4 * (agreement - U) + 5 * max(0, D - 4 - U) - (3 * D - 9)
    yield 3, 9, 2, gamma, extra, 9
    yield 3, 10, 2, gamma, 0, 9
    yield 1, 4, 1, 4, 0, 3
    yield 40, 4, 1, gamma, 0, 120
    yield 4, 12, 1, gamma, 0, 12


def higher():
    support, tilt = HIGHER
    m, W, v, c = support
    board = ct.cr.Capped(*support, tilt)
    data = ct.audit(board, tilt)
    z = data["jets"]
    assert z == board.clipped_count(v, W, c, 0)
    chain = Graded(*support, tilt)

    def evaluate(agreement):
        signed = (
            m * agreement * z
            - D * data["moment"]
            + data["weight_moment"]
            - N * data["rank"]
        )
        extra = correction(board, agreement)
        shells = {}
        for t in range((m * agreement + W) // D + 1, v + 1):
            shells[t] = board.clipped_count(t, W, c, 0) - board.clipped_count(
                t - 1, W, c, 0
            )
        assert extra == sum(
            size * (D * t - m * agreement - W) for t, size in shells.items()
        )
        return {
            "signed": signed,
            "shells": shells,
            "correction": extra,
            "surplus": signed + extra,
        }

    source = evaluate(A)
    tests = []
    for cut in higher_cuts(A):
        assert 0 <= cut[3] < D and cut[4] >= 0 and cut[5] >= 3 * cut[0]
        loss = chain.graded_loss(A, D, *cut)
        margin = source["surplus"] - loss
        assert margin > 0
        tests.append({"cut": cut, "loss": loss, "margin": margin})
    previous = evaluate(A - 1)
    (cut,) = (cut for cut in higher_cuts(A - 1) if cut[:3] == (12, 8, 2))
    loss = chain.graded_loss(A - 1, D, *cut)
    previous.update(cut=cut, loss=loss, margin=previous["surplus"] - loss)
    assert previous["margin"] < 0
    return dict(data, **source, tests=tests, previous=previous)


def isolation():
    # Exact controls for the leading coefficient on all six residue classes.
    for start in range(1, 7):
        counts = [weighted_jets(start + 6 * i) for i in range(5)]
        for _ in range(4):
            counts = [b - a for a, b in itertools.pairwise(counts)]
        assert Fraction(counts[0], 6**4) == Fraction(1, 6)
    costs = {}
    points = {}
    for volume, d, w in ih.volumes(CAPS):
        if w == 8 and 10 <= d <= 13:
            assert (
                volume == (625 * d + 4000 * (d - 1) - Fraction(625 * 8 * 25, 12)) / 24
            )
            count = base_points(d)
            cost = volume * K**4 - Fraction(count, 6) * (K - 3) ** 4
            points[d] = {"volume": str(volume), "base": count, "ceiling": ceil(cost)}
        else:
            cost = volume * (K + 4) ** 4
        assert cost > 0
        costs[d, w] = cost
    return costs, points


def charges():
    _, W, v, _ = ih.PRIMARY
    d0, w0 = v // ELL, W // ELL
    B = Fraction(K * N, A)
    args = (2, A, W, v, ELL, ih.POWER)
    outside = ih.tc.cross_order.charge(*args, 0, 0) / 2
    assert ih.tc.cross_order.fourth.cost(*args, pinned=True)[0] <= outside
    exceptions = (1 + w0) * N**2

    def deletion(s, t, spec=HIGHER):
        _, weight, total, _ = spec[0]
        assert s >= t >= 4
        return ci.deletion(s, t, total, weight) * B**3

    small = deletion(d0, w0)
    large = deletion(39, 11, LINEAR)
    costs, points = isolation()
    key = (13, 8)
    special = costs.pop(key)
    other, cell = max((cost, cell) for cell, cost in costs.items())
    specific = deletion(d0 - 13, w0 - 8) + deletion(*key)
    common = outside + exceptions
    ceilings = {
        "empty": ceil(common + small + large),
        "other": ceil(common + small + other),
        "special": ceil(common + specific + special),
    }
    ceiling = max(ceilings.values())
    assert ceiling == ceilings["special"] < ih.BUDGET
    return {
        "limits": (d0, w0),
        "outside": ceil(outside),
        "exceptions": exceptions,
        "deletions": list(map(ceil, (small, large, specific))),
        "cells": len(costs) + 1,
        "other_cell": cell,
        "points": points,
        "branches": ceilings,
        "ceiling": ceiling,
        "budget": ih.BUDGET,
        "slack": ih.BUDGET - ceiling,
    }


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert 150 * A + 300 * K * N < N**2 * A
    primary = ih.PRIMARY, ct.PRIMARY_TILTS[0]
    for (m, W, v, c), tilt in (primary, HIGHER, LINEAR):
        assert 0 < 4 * c <= W and tilt[:2] == (3, 2) and tilt[2] >= 3 * v
        assert max(m * A, v + 2 * W + 1, tilt[2]) < ih.BUDGET
    result = {
        "agreements": A,
        "safe_errors": N - A,
        "first_failure_floor": N - A + 1,
        "threshold": U,
        "caps": CAPS,
        "primary": ih.primary(A, ELL),
        "higher": higher(),
        "linear": ih.auxiliary("linear", A, U, CAPS),
        "charges": charges(),
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
