"""Recompute the rate-one-eighth bound in conditional-eighth.md.

Use exact arithmetic throughout. Combine all charges at each fixed pair of
terminal product and initial exceptional weight before maximizing.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

import json
from fractions import Fraction
from functools import cache
from math import ceil, prod

if __package__:
    from . import discriminant_caps as dc
    from . import terminal_caps as tc
else:
    import discriminant_caps as dc
    import terminal_caps as tc

N, ci = tc.N, tc.ci
A = 312534660
K = N // 8
D = K - 1
B = Fraction(K * N, A)
PRIMARY = (4626, 5487, 10643, 867, 98, 110)
AUXILIARY = (18840, 22274, 43870, 3143)
ONE = (34, 32, 30, 27, 24, 19, 14, 7)
TWO = (21, 16, 10, 3)
D0 = PRIMARY[2] // PRIMARY[4]
W0 = PRIMARY[1] // PRIMARY[4]


def interpolation():
    m4, W4, v4, c4, ell, b = PRIMARY
    m, W, v, c = AUXILIARY
    assert N == 8 * K and 6 <= K < A < N
    assert 4 <= ell <= m4 and ell**3 <= 108 * (ell - 3) ** 2
    assert b >= 10 and 2 * v4 // ell >= 2 and 10 * D0 + b * W0 >= 10 + 4 * b
    assert 0 < c4 <= W4 // 4 and 0 < c <= W // 4
    assert (
        max(
            ell * (10 * v4 + b * W4),
            2 * W4 + v4 + 1,
            2 * W + v + 1,
            m4,
            m,
            N,
            K * (2 * D0 + 5),
        )
        < tc.BUDGET
    )

    first = tc.cc.board(m4, W4, v4, c4)
    z4, p4, _ = tc.moments(first)
    target = D * p4 + N * first.r
    L = target // (z4 - 1) + 1
    contact = m4 * A - L - (ell - 1) * (A - D)
    assert D * v4 < L and target < (z4 - 1) * L and contact >= 0
    first.audit.update(jets=z4, moment=p4, L=L, contact=contact, ell=ell, b=b)

    assert D * v <= m * (A - 1)
    board = tc.cc.board(*AUXILIARY)
    z, p, u = tc.moments(board)
    surplus = m * A * z - D * p + u - N * board.r

    def margin(a, d, w, q):
        loss = ci.fi.hm.loss(board, a, D, d, w, q, a - D + 4, shift=W)
        return surplus + (a - A) * m * z - loss

    # The last ordinary quadratic test also covers q >= 3.
    assert 8 + len(TWO) == 12
    cuts = []
    for d, w, q, sharp in ci.cuts_for(ONE, TWO):
        assert not sharp
        cuts.append({"cut": (d, w, q), "margin": margin(A, d, w, q)})
    assert cuts[-1]["cut"] == (3, 12, 2)
    critical = min(cuts, key=lambda row: row["margin"])
    previous = margin(A - 1, *critical["cut"])
    assert previous < 0 < critical["margin"]
    board.audit.update(
        jets=z,
        moment=p,
        weight_moment=u,
        surplus=surplus,
        cuts=cuts,
        critical=critical,
        previous_margin=previous,
    )
    return first.audit, board.audit


@cache
def outside(r):
    """Charge jets away from the common product, with one small-component term."""
    _, W4, v4, _, ell, b = PRIMARY
    W = max(4 * ell, W4 - ell * r)
    assert 4 * ell <= W <= W4
    doubled = tc.cross_order.charge(8, A, W, v4, ell, b, 0, 0)
    J = 10 * v4 + b * W
    M = prod(10 + i * b for i in range(5))
    degree = 10 + 4 * b + K * (b + 2 * J)
    small = Fraction(J**3 * (degree**2 + J * degree + J**2), M) * Fraction(N, A) ** 3
    assert 0 < 2 * small <= doubled
    return doubled - small, small


@cache
def deletion(s, t):
    """Extended Taylor graph, followed by one proper auxiliary cut."""
    if s < 1 or t < 4:
        return Fraction(0)
    _, W, v, _ = AUXILIARY
    E, F = s - 1, t - 3
    R = max(0, F - 5)
    assert 1 <= F <= E and 0 <= R <= E - 1
    # Check both bilinear coefficients after removing the shifted cap.
    assert F**4 >= R**4
    assert F**3 * (240 * E - 137 * F) >= R**3 * (240 * (E - 1) - 137 * R) >= 0
    main = ci.second(5, E, F, s, t, s, t + 1)
    shifted = ci.second(5, E - 1, R, s, t, s - 1, t - 4)
    assert main - shifted == ci.quadratic(s, t)
    height = max((v + E - 1) // E, (W + F - 1) // F)
    assert height * E >= v and height * F >= W
    return (main - shifted) * height


def terminals():
    yield (0, 0, 0), Fraction(0)
    for q, caps in enumerate((ONE, TWO), 1):
        for w, cap in enumerate(caps, 4 * q):
            assert w <= W0 and w <= 4 * cap and cap <= D0
            for d in range((w + 3) // 4, cap + 1):
                if q == 1:
                    yield (d, w, q), ci.linear(A, d, w)
                    continue
                bound = dc.quadratic(A, K, d, w)
                for t in range(4, w - 3):
                    for h in range(1, d):
                        if t <= 4 * h and w - t <= 4 * (d - h):
                            split = ci.linear(A, h, t) + ci.linear(A, d - h, w - t)
                            bound = max(bound, split)
                yield (d, w, q), bound


def charges():
    E, F = D0 - 1, W0 - 4
    assert 1 <= F <= E and 36 * E >= 25 * F
    singular = ci.second(4, E, F, D0, W0, E, F) * sum((2 * B) ** i for i in range(4))
    cells = cases = 0
    maximum = doubled = Fraction(0)
    for (d, w, q), multiplier in terminals():
        cells += 1
        terminal = multiplier * B**4
        for r in range(w, W0 + 1):
            cases += 1
            off, small = outside(r)
            deleted = deletion(D0 - d, r - w) * B**3
            total = singular + off + deleted + terminal
            doubled = max(doubled, total + small)
            if total > maximum:
                maximum = total
                active = {
                    "degrees": (d, w, q),
                    "initial_weight": r,
                    "multiplier": str(multiplier),
                    "outside": str(off),
                    "deleted": str(deleted),
                    "terminal": str(terminal),
                    "singular": str(singular),
                }
    assert (cells, cases) == (221, 10840)
    assert ceil(maximum) < tc.BUDGET < ceil(doubled)
    return {
        "cells": cells,
        "cases": cases,
        "active": active,
        "total": str(maximum),
        "ceiling": ceil(maximum),
        "slack": tc.BUDGET - ceil(maximum),
        "doubled_ceiling": ceil(doubled),
    }


def certify():
    if not __debug__:
        raise RuntimeError("Certificate checks require assertions")
    primary, auxiliary = interpolation()
    return {
        "rate": 8,
        "A": A,
        "first_failure_at_least": N - A + 1,
        "primary": primary,
        "auxiliary": auxiliary,
        "one": ONE,
        "two": TWO,
        "budget": tc.BUDGET,
        "charges": charges(),
    }


if __name__ == "__main__":
    print(json.dumps(certify()))
