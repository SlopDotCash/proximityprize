"""Rate-one-sixteenth list bounds with a last-degree cap on deleted charts.

Run python3 -B last_degree_caps.py. See last-degree-caps.md for the
recurrence, the filtered-degree argument and the scope of this calculation.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

import json
from fractions import Fraction
from math import ceil

if __package__:
    from . import clipped_rank as cr
    from . import discriminant_caps as dc
    from . import terminal_caps as tc
else:
    import clipped_rank as cr
    import discriminant_caps as dc
    import terminal_caps as tc

N, ci = tc.N, tc.ci
K = N // 16
D = K - 1
A = 206192233
B = Fraction(K * N, A)
# Support m, W, v, c, followed by the positive-order slot count cap.
PRIMARY = (2148, 3081, 6485, 454, 2659)
ELL, POWER = 46, 59
AUXILIARY = (16200, 23164, 49774, 3201, 20662)
ONE = (46, 44, 41, 38, 35, 32, 28, 22, 16, 7)
TWO = (33, 29, 25, 19, 13, 4)


def source(support):
    m, W, v, c, cap = support
    assert 0 < c <= W // 4 and c <= v and 0 < cap < min(W, v)
    assert max(m, 2 * W + v + 1) < tc.BUDGET
    board = cr.Capped(m, W, v, c, (0, 1, cap))
    z, p, u, rank = cr.counts(board, (board.tilt,))
    assert z > 1 and z == board.clipped_count(v, W, c, 0)
    audit = {
        "support": support,
        "jets": z,
        "moment": p,
        "weight_moment": u,
        "rank": rank,
    }
    return board, z, p, u, rank, audit


def interpolation():
    m4, W4, v4, _, _ = PRIMARY
    assert N == 16 * K and 6 <= K < A < N
    assert 4 <= ELL <= m4 and ELL**3 <= 54 * (ELL - 3) ** 2
    assert POWER >= 10 and 2 * v4 // ELL >= 2
    assert 10 * (v4 // ELL) + POWER * (W4 // ELL) >= 10 + 4 * POWER
    assert max(N, ELL * (10 * v4 + POWER * W4), K * (2 * (v4 // ELL) + 5)) < tc.BUDGET
    _, z4, p4, _, rank4, first = source(PRIMARY)
    target = D * p4 + N * rank4
    L = target // (z4 - 1) + 1
    contact = m4 * A - L - (ELL - 1) * (A - D)
    assert D * v4 < L and (z4 - 1) * L > target and contact >= 0
    first.update(L=L, contact=contact, ell=ELL, power=POWER)

    m, _, v, _, _ = AUXILIARY
    assert D * v <= m * (A - 1)
    board, z, p, u, rank, aux = source(AUXILIARY)
    surplus = m * A * z - D * p + u - N * rank

    def margin(a, d, w, q):
        loss = board.loss(a, D, d, w, q, a - D + 4, 0)
        return surplus + (a - A) * m * z - loss

    tests = []
    for d, w, q, sharp in [*ci.cuts_for(ONE, TWO), (3, 12, 3, False)]:
        assert not sharp
        tests.append({"cut": (d, w, q), "margin": margin(A, d, w, q)})
    critical = min(tests, key=lambda row: row["margin"])
    previous = margin(A - 1, *critical["cut"])
    assert previous < 0 < critical["margin"]
    aux.update(
        surplus=surplus, tests=tests, critical=critical, previous_margin=previous
    )
    return first, aux


def deletion(s, t, r):
    """Return the ordinary bound and the verified reduction in units of B^3."""
    _, W, v, c, _ = AUXILIARY
    E, F, g = 2 * s - 2, 2 * t - 7, 2 * r - 1
    assert 1 <= r <= s and 4 * r <= t and 1 <= F <= E
    ordinary = ci.deletion(s, t, v, W)
    e, f = E - g, F - 4 * g
    if f <= 0:
        return ordinary, Fraction(0)
    # Both mixed coefficients decrease under the shift. The difference
    # can therefore be enlarged using the actual last degrees first.
    assert 1 <= f <= e and F**3 >= f**3
    assert F**2 * (36 * E - 25 * F) >= f**2 * (36 * e - 25 * f) >= 0
    reduction = ci.second(4, e, f, s - r, t - 4 * r, v - c, W - 4 * c)
    assert 0 <= reduction <= ordinary
    return ordinary, reduction


def products():
    yield (0, 0, 0), Fraction(0)
    for q, caps in enumerate((ONE, TWO), 1):
        for w, cap in enumerate(caps, 4 * q):
            assert 4 * cap >= w
            for d in range((w + 3) // 4, cap + 1):
                if q == 1:
                    yield (d, w, q), ci.linear(A, d, w)
                    continue
                value = dc.quadratic(A, K, d, w)
                for t in range(4, w - 3):
                    for h in range(1, d):
                        if t <= 4 * h and w - t <= 4 * (d - h):
                            split = ci.linear(A, h, t) + ci.linear(A, d - h, w - t)
                            value = max(value, split)
                yield (d, w, q), value


def charges():
    _, W4, v4, c4, _ = PRIMARY
    d0, w0, q0 = v4 // ELL, W4 // ELL, c4 // ELL
    args = (16, A, W4, v4, ELL, POWER)
    off = tc.cross_order.charge(*args, 0, 0) / 2
    assert tc.cross_order.fourth.cost(*args, pinned=True)[0] <= off
    reserve = (w0 + 1) * N**2
    maximum = control = Fraction(0)
    cells = 0
    for (d, w, q), multiplier in products():
        cells += 1
        s, t, r = d0 - d, w0 - w, q0 - q
        ordinary, reduction = deletion(s, t, r)
        total = off + reserve + (ordinary - reduction) * B**3 + multiplier * B**4
        control = max(control, total + reduction * B**3)
        if total > maximum:
            maximum = total
            active = {
                "terminal": (d, w, q),
                "remaining_caps": (s, t, r),
                "multiplier": str(multiplier),
                "ordinary": str(ordinary),
                "reduction": str(reduction),
            }
    assert cells == 406 and ceil(maximum) < tc.BUDGET < ceil(control)
    return {
        "cells": cells,
        "active": active,
        "off": str(off),
        "reserve": reserve,
        "ceiling": ceil(maximum),
        "slack": tc.BUDGET - ceil(maximum),
        "ordinary_ceiling": ceil(control),
    }


def certify():
    if not __debug__:
        raise RuntimeError("Certificate checks require assertions")
    first, aux = interpolation()
    return {
        "rate": 16,
        "A": A,
        "first_failure_at_least": N - A + 1,
        "primary": first,
        "auxiliary": aux,
        "one": ONE,
        "two": TWO,
        "budget": tc.BUDGET,
        "charges": charges(),
    }


if __name__ == "__main__":
    print(json.dumps(certify()))
