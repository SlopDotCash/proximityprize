"""Check conditional deletion charges at rates one half and one quarter.

Run python3 -B terminal_caps.py for one JSON record per rate. All ranks,
moments, losses and charges are recomputed. See terminal-caps.md.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: terminal_caps.py")


import json
from fractions import Fraction
from math import ceil

if __package__:
    from . import compressed_contact as cc
    from . import cross_order
else:
    import compressed_contact as cc
    import cross_order

sc, ci, N = cc.sc, cc.ci, cc.N
BUDGET = cross_order.BLS
# Agreement, multiplicity, terminal caps for last degrees one and two,
# and the thresholds for shared contact at each quadratic weight.
PROFILES = (
    (724060862, 39, (23, 20, 16, 10, 4), (), {}),
    (
        475550311,
        44,
        (27, 25, 22, 19, 15, 10),
        (0, 4),
        {8: (100000, 500000, 2000000, 6000000, 14000000), 9: (15000000,)},
    ),
)
# Primary m, W, v, b. Auxiliary m, W, v, c.
PRIMARY = ((2330, 1714, 3100, 47), (2330, 2302, 4093, 46))
SUPPORTS = (
    {
        "linear": (18811, 13438, 25048, 2434),
        "isolated": (120000, 85722, 159787, 15524),
        "higher": (2500, 1786, 3329, 232),
    },
    {
        "linear": (38000, 36850, 67201, 6440),
        "higher": (26000, 25213, 45979, 3379),
        "light": (1000, 970, 1768, 141),
    },
)
ISOLATED = (11, 7, 1)


def cases(index, D, A):
    """Select one support for each entire quotient chain."""
    profiles = list(PROFILES)
    profiles[index] = (A, *profiles[index][1:])
    for d, w, q, name, gap, excess in sc.cases(index, D, profiles):
        if index == 0 and (d, w, q) == ISOLATED:
            assert name == "ordinary"
            yield "isolated", d, w, q, name, gap, excess
            d += 1
        if index == 1 and (d, w, q) == (3, 10, 1):
            # The first derivative alone forces extra degree if even
            # one regular word violates the lower contact allowance.
            u = 1000000
            assert name == "ordinary" and 0 < u < gap
            lower = D - 4 + 4 * (A - u)
            yield "linear", d, w, q, "low", gap - u, 0
            yield "linear", d, w, q, "high", gap, max(0, lower - (D * d - w))
            d += 1
        yield "linear" if q == 1 else "higher", d, w, q, name, gap, excess
    if index == 1:
        yield "light", 3, 12, 2, "ordinary", A - D + 4, 0


def moments(board):
    W, v, c = board.W, board.v, board.c
    z = board.count(v, W, c)
    p = v * z - sum(board.count(t, W, c) for t in range(v))
    u = W * z - sum(board.count(v, t, c) for t in range(W))
    assert z > 1 and 0 <= p <= v * z and 0 <= u <= W * z
    return z, p, u


def primary(index, A, k):
    m, W, v, b = PRIMARY[index]
    ell = PROFILES[index][1]
    D = k - 1
    assert 6 <= k < A < N and 0 < A - D < N // 4
    assert 4 <= ell <= m and ell**3 <= 54 * (ell - 3) ** 2
    assert b >= 10 and 2 * v // ell >= 2
    assert 10 * (v // ell) + b * (W // ell) >= 10 + 4 * b
    assert max(ell * (10 * v + b * W), v + 2 * W + 1, m, N) < BUDGET
    assert k * (v // ell + 1) < BUDGET and v // ell <= 150
    assert 150 * A + 300 * k * N < N**2 * A and N**2 - 9 >= N * (A - D)
    board = cc.board(m, W, v, W // 4)
    z, p, _ = moments(board)
    target = D * p + N * board.r
    L = target // (z - 1) + 1
    contact = m * A - L - (ell - 1) * (A - D)
    assert D * v < L and L * (z - 1) > target and contact >= 0
    return dict(board.audit, ell=ell, b=b, jets=z, moment=p, L=L, contact=contact)


def auxiliary(index, key, D, A):
    m, W, v, c = SUPPORTS[index][key]
    assert D * v <= m * (A - 1) and max(v + 2 * W + 1, m) < BUDGET
    board = cc.board(m, W, v, c)
    z, p, u = moments(board)

    def cuts(a):
        surplus = m * a * z - D * p + u - N * board.r
        for group, d, w, q, name, gap, excess in cases(index, D, a):
            if group != key:
                continue
            assert 0 <= gap < D and excess >= 0
            loss = ci.fi.hm.loss(
                board, a, D, d, w, q, gap, shift=W, degree_excess=excess
            )
            yield {
                "cut": (d, w, q, name),
                "gap": gap,
                "excess": excess,
                "loss": loss,
                "margin": surplus - loss,
            }

    tests = list(cuts(A))
    assert tests and all(row["margin"] > 0 for row in tests)
    previous = min(cuts(A - 1), key=lambda row: row["margin"])
    return dict(
        board.audit,
        jets=z,
        moment=p,
        weight_moment=u,
        surplus=m * A * z - D * p + u - N * board.r,
        cuts=tests,
        previous=previous,
    )


def survivors(index, A):
    """Include every residual degree pair and every quadratic factor split."""
    _, _, one, two, _ = PROFILES[index]
    yield (0, 0, 0), Fraction(0)
    linear = sc.direct_chart if index == 0 else ci.linear
    for w, top in enumerate(one, 4):
        for d in range((w + 3) // 4, top + 1):
            yield (d, w, 1), linear(A, d, w)
    for w, top in enumerate(two, 8):
        for d in range((w + 3) // 4, top + 1):
            bound = ci.quadratic(d, w)
            for t in range(4, w - 3):
                for h in range((t + 3) // 4, d + 1 - (w - t + 3) // 4):
                    bound = max(bound, ci.linear(A, h, t) + ci.linear(A, d - h, w - t))
            yield (d, w, 2), bound


def charges(index, A, k, *, supports=SUPPORTS):
    _, W, v, b = PRIMARY[index]
    _, ell, _, two, thresholds = PROFILES[index]
    d0, w0 = v // ell, W // ell
    B = Fraction(k * N, A)
    args = (N // k, A, W, v, ell, b)
    off = cross_order.charge(*args, 0, 0)
    if index == 1:
        off /= 2
    assert cross_order.fourth.cost(*args, pinned=True)[0] <= off
    assert sc.deletion_padding(thresholds) == (0, 0)
    exceptions = (1 + w0) * N**2 * (1 + int(0 in two))
    caps = {name: (v1, W1) for name, (_, W1, v1, _) in supports[index].items()}

    def dominates(key, other):
        return all(a >= b for a, b in zip(caps[key], caps[other], strict=True))

    assert dominates("linear", "higher")
    if index == 1:
        assert dominates("higher", "light")

    rows = []
    for (d, w, q), multiplier in survivors(index, A):
        assert d <= d0 and w <= w0
        if q == 0:
            j = ci.deletion(d0, w0, *caps["linear"])
            if index == 0:
                # At most one final deletion on the isolated support.
                j += ci.deletion(*ISOLATED[:2], *caps["isolated"])
        else:
            # Each earlier product has last degree >= 2 and weight >= w + 4.
            key = "light" if index == 1 and w >= 8 else "higher"
            j = ci.deletion(d0 - d, w0 - w, *caps[key])
        value = off + exceptions + j * B**3 + multiplier * B**4
        rows.append(
            {
                "terminal": (d, w, q),
                "deletion": str(j),
                "multiplier": str(multiplier),
                "ceiling": ceil(value),
            }
        )
    active = max(rows, key=lambda row: row["ceiling"])
    slack = BUDGET - active["ceiling"]
    assert slack > 0
    return {
        "off": str(off),
        "exceptions": exceptions,
        "empty": rows[0]["ceiling"],
        "cells": len(rows),
        "active": active,
        "slack": slack,
    }


def certify(index):
    if not __debug__:
        raise RuntimeError("Certificate checks require assertions")
    A = PROFILES[index][0]
    den = 2 ** (index + 1)
    assert N % den == 0
    k = N // den
    first = primary(index, A, k)
    sources = {name: auxiliary(index, name, k - 1, A) for name in SUPPORTS[index]}
    assert any(src["previous"]["margin"] <= 0 for src in sources.values())
    return {
        "rate": den,
        "A": A,
        "first_failure_at_least": N - A + 1,
        "primary": first,
        "sources": sources,
        "budget": BUDGET,
        "charges": charges(index, A, k),
    }


if __name__ == "__main__":
    for index in range(len(PROFILES)):
        print(json.dumps(certify(index)), flush=True)
