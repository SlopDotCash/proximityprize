"""Check two rates with tangent multiplicity on the early deletions.

Run python3 -B tangent_caps.py. Each JSON line records one complete profile,
including every boundary inequality and the largest joint incidence charge.
"""

import argparse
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
# Rate denominator, agreement, primary (m,W,v,c,ell,b), early (m,W,c),
# tangent order and transition caps, late (m,W,c), residual limits,
# and weight at which to use the second derivative.
BASELINE = (
    (
        8,
        312506879,
        (2352, 2799, 5399, 442, 47, 51),
        (11035, 13030, 1827),
        (6, 65, 18),
        (66000, 78200, 10700),
        (42, 40, 38, 34, 30, 25, 17, 12, 9, 6),
        (30, 16, 10, 7, 5),
        10,
    ),
    (
        16,
        206117048,
        (1962, 2813, 5921, 414, 40, 58),
        (10805, 15441, 2135),
        (8, 90, 24),
        (64800, 92700, 12900),
        (55, 52, 50, 46, 42, 39, 34, 30, 23, 17, 12, 6),
        (42, 36, 30, 21, 14, 10, 7),
        12,
    ),
)


# Additional positive-order caps for early and late supports. The total
# degree v is kept fixed in the adjacent agreement check.
CLIPPED = (
    (312505147, (25693, 11596), (153670, 69598)),
    (206116160, (33185, 13742), (199022, 82503)),
)


def clipped_profile(base, changes):
    den, _, primary, small, phase, large, one, two, refine = base
    A, early, late = changes
    return den, A, primary, (*small, *early), phase, (*large, *late), one, two, refine


PROFILES = tuple(clipped_profile(*row) for row in zip(BASELINE, CLIPPED, strict=True))


def primary_source(primary, A, D):
    m, W, v, c, ell, b = primary
    d0, w0, q0 = v // ell, W // ell, c // ell
    assert 4 <= ell <= m and ell**3 <= 54 * (ell - 3) ** 2
    assert 0 < c <= W // 4 and 2 * v // ell >= 2 and q0 >= 1
    assert b >= 10 and 10 * d0 + b * w0 >= 10 + 4 * b
    assert (
        max((D + 1) * (2 * d0 + 5), ell * (10 * v + b * W), 2 * W + v + 1, m, N)
        < tc.BUDGET
    )
    first = tc.cc.board(m, W, v, c)
    z, p, _ = tc.moments(first)
    target = D * p + N * first.r
    L = target // (z - 1) + 1
    contact = m * A - L - (ell - 1) * (A - D)
    assert D * v < L and target < L * (z - 1) and contact >= 0
    return dict(
        first.audit,
        jets=z,
        moment=p,
        ell=ell,
        power=b,
        L=L,
        contact=contact,
        degree_caps=(d0, w0, q0),
        delta_cap=(L - 1) // ell,
    )


def auxiliary(support, A, D):
    m, W, c, *extra = support
    v, cap = extra if extra else (m * A // D, W)
    assert D * v <= m * A and 0 < cap <= W
    assert 0 < c <= W // 4 and max(m, 2 * W + v + 1) < tc.BUDGET
    if extra:
        board = cr.Capped(m, W, v, c, (0, 1, cap))
        z, p, u, rank = cr.counts(board, (board.tilt,))
        assert board.clipped_count(v, W, c, 0) == z
    else:
        board = tc.cc.board(m, W, v, c)
        z, p, u = tc.moments(board)
        rank = board.r
    surplus = m * A * z - D * p + u - N * rank
    return board, {
        "support": (m, W, v, c),
        "positive_order_cap": cap,
        "jets": z,
        "moment": p,
        "weight_moment": u,
        "rank": rank,
        "surplus": surplus,
    }


def test(board, A, D, surplus, cut, name, gap, lower=0):
    d, w, q = cut
    excess = max(0, lower - (D * d - w))
    assert gap > 0
    if isinstance(board, cr.Capped):
        loss = board.loss(A, D, d, w, q, gap, excess)
    else:
        loss = ci.fi.hm.loss(
            board, A, D, d, w, q, gap, shift=board.W, degree_excess=excess
        )
    return {
        "cut": cut,
        "branch": name,
        "gap": gap,
        "degree_lower": max(D * d - w, lower),
        "excess": excess,
        "loss": loss,
        "margin": surplus - loss,
    }


def early_phase(support, phase, first, A, D):
    board, audit = auxiliary(support, A, D)
    h, s, t = phase
    d0, w0, q0 = first["degree_caps"]
    M = first["delta_cap"]
    z = audit["jets"]
    gamma = A - D + 4
    theta = 2 * gamma - 1
    assert 0 < h < tc.BUDGET and 0 < s <= d0 and 4 <= t <= w0
    limit = (board.m * A - h * (M + theta) - M) // D
    assert min(limit, board.v - h * d0, board.W - h * w0, board.c - h * q0) > 0
    # At each stage the discarded monomials inject into the discarded
    # initial support by multiplying by a maximal positive-order term of G^j.
    discarded = board.count(board.v, board.W, board.c) - z
    assert discarded >= 0
    recovery = [
        board.count(min(board.v - j * d0, limit), board.W - j * w0, board.c - j * q0)
        - discarded
        for j in range(1, h + 1)
    ]
    assert all(0 <= count <= z for count in recovery)
    penalty = h * theta * z + M * sum(z - count for count in recovery)
    available = audit["surplus"] - penalty
    cuts = ((s + 1, 4, 1), ((t + 4) // 4, t + 1, 1))
    rows = [test(board, A, D, available, cut, "tangent", gamma) for cut in cuts]
    assert all(row["margin"] > 0 for row in rows), rows
    return dict(
        audit,
        order=h,
        theta=theta,
        limit=limit,
        discarded=discarded,
        full_width_lower_bounds=recovery,
        penalty=penalty,
        tests=rows,
    )


def late_cases(den, one, two, refine, A, D):
    gamma = A - D + 4
    assert 8 <= refine < 8 + len(two)
    for d, w, q, sharp in [*ci.cuts_for(one, two), (3, 12, 3, False)]:
        assert not sharp
        cut = (d, w, q)
        if q == 2 and w == refine:
            u = 2500000
            lower = D - 4 + 4 * (A - u) + 5 * max(D - 4 - u, 0)
        elif q == 3 and den == 16:
            u = 5000000
            lower = D - 4 + 4 * (A - u)
        else:
            yield cut, "ordinary", gamma, 0
            continue
        assert 0 < u < gamma
        yield cut, "low-contact", gamma - u, 0
        yield cut, "high-degree", gamma, lower


def late_phase(support, den, one, two, refine, A, D):
    board, audit = auxiliary(support, A, D)
    rows = [
        test(board, A, D, audit["surplus"], *case)
        for case in late_cases(den, one, two, refine, A, D)
    ]
    worst = min(rows, key=lambda row: row["margin"])
    assert worst["margin"] > 0, worst
    # A local control on the same support and one ordinary boundary cut.
    assert D * board.v <= board.m * (A - 1) and worst["branch"] == "ordinary"
    previous = test(
        board,
        A - 1,
        D,
        audit["surplus"] - board.m * audit["jets"],
        worst["cut"],
        "ordinary",
        A - 1 - D + 4,
    )
    assert previous["margin"] <= 0
    return dict(audit, tests=rows, critical=worst, previous=previous)


def products(one, two, A, k):
    yield (0, 0, 0), Fraction(0)
    for q, limits in enumerate((one, two), 1):
        for w, cap in enumerate(limits, 4 * q):
            assert w <= 4 * cap
            for d in range((w + 3) // 4, cap + 1):
                if q == 1:
                    yield (d, w, q), ci.linear(A, d, w)
                    continue
                bound = dc.quadratic(A, k, d, w)
                for j in range(4, w - 3):
                    for i in range((j + 3) // 4, d + 1 - (w - j + 3) // 4):
                        split = ci.linear(A, i, j) + ci.linear(A, d - i, w - j)
                        bound = max(bound, split)
                yield (d, w, q), bound


def charges(den, A, first, early, late, phase, one, two):
    k = N // den
    B = Fraction(k * N, A)
    h, s, t = phase
    d0, w0, _ = first["degree_caps"]
    _, W4, v4, _ = first["support"]
    _, We, ve, _ = early["support"]
    _, Wl, vl, _ = late["support"]
    # Include the degrees of G_44 whenever it multiplies the late equation.
    assert 2 * (Wl + t) + vl + s + 1 < tc.BUDGET
    args = (den, A, W4, v4, first["ell"], first["power"])
    off = tc.cross_order.charge(*args, 0, 0) / 2
    assert tc.cross_order.fourth.cost(*args, pinned=True)[0] <= off
    cells = 0
    maximum = Fraction(0)
    for (d, w, q), multiplier in products(one, two, A, k):
        assert d <= s and w <= t
        cells += 1
        tangent = ci.deletion(d0 - d, w0 - w, ve, We) * B**3 / (h + 1)
        ordinary = ci.deletion(max(s - d, t - w), t - w, vl + s, Wl + t) * B**3
        final = multiplier * B**4
        total = off + tangent + ordinary + final
        if total > maximum:
            maximum = total
            control = total + h * tangent
            active = {
                "degrees": (d, w, q),
                "multiplier": str(multiplier),
                "off": str(off),
                "early": str(tangent),
                "late": str(ordinary),
                "terminal": str(final),
            }
    assert ceil(maximum) < tc.BUDGET < control
    return {
        "cells": cells,
        "active": active,
        "total": str(maximum),
        "ceiling": ceil(maximum),
        "slack": tc.BUDGET - ceil(maximum),
        "undiscounted_active_ceiling": ceil(control),
    }


def certify(den, A, primary, small, phase, large, one, two, refine):
    if not __debug__:
        raise RuntimeError("Certificate checks require assertions")
    k = N // den
    assert N % den == 0 and 6 <= k < A < N
    first = primary_source(primary, A, k - 1)
    early = early_phase(small, phase, first, A, k - 1)
    late = late_phase(large, den, one, two, refine, A, k - 1)
    return {
        "rate": den,
        "A": A,
        "first_failure_at_least": N - A + 1,
        "primary": first,
        "transition": phase[1:],
        "early": early,
        "late": late,
        "one": one,
        "two": two,
        "second_derivative_weight": refine,
        "budget": tc.BUDGET,
        "charges": charges(den, A, first, early, late, phase, one, two),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--baseline", action="store_true", help="replay the unclipped support profiles"
    )
    args = parser.parse_args()
    for profile in BASELINE if args.baseline else PROFILES:
        print(json.dumps(certify(*profile)), flush=True)
