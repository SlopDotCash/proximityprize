"""Regenerate the differential-cut certificate in quarter-cuts.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: quarter_cuts.py")


import json
from fractions import Fraction
from math import ceil

if __package__:
    from . import isolated_quarter as iq
    from . import separant_ladder as ladder
else:
    import isolated_quarter as iq
    import separant_ladder as ladder

pc = ladder.pc
N, K, D = iq.N, iq.K, iq.D
A = 474508137
ELL = 32
L3, L4 = K + 80, K + 260
B = Fraction(K * N, A)
K2 = 1 + 2 * B + 4 * B**2
V4, W4 = iq.PRIMARY[2], iq.PRIMARY[1]
D0, W0 = V4 // ELL, W4 // ELL
AUX = (
    iq.AUX["middle"],
    iq.AUX["late"],
    (300000, 292200, 530400, 48300, 1449000),
)
# The first auxiliary leaves d<=43 and w<=14. Caps after the second
# auxiliary are indexed by last degree q then weight starting at 4q.
CAPS = (
    (43, 43, 43, 43, 43, 33, 28, 23, 18, 14, 12),
    (35, 27, 25, 20, 15, 10, 8),
    (12, 7, 5),
)
FINAL = ((19, 11, 2), (14, 12, 2))


def primary():
    m, W, v, c, C = iq.PRIMARY
    data = iq.ct.audit(iq.ct.Board(*iq.PRIMARY))
    L = m * A - (ELL - 1) * (A - D + 4)
    assert 4 <= ELL < m and ELL**3 <= 54 * (ELL - 3) ** 2
    assert 4 * ELL <= W and D * v < L and C >= v and c // ELL >= 3
    margin = (
        L * (data["jets"] - 1)
        - D * data["moment"]
        + data["weight_moment"]
        - N * data["rank"]
    )
    assert margin > 0
    assert max(L + 4, ELL * (10 * v + 51 * W), 3 * (K + 1) * (D0 + 1)) < iq.BUDGET
    return dict(data, ell=ELL, cutoff=L, margin=margin)


def auxiliary(support, tests):
    m, W, v, c, C = support
    assert C >= v and m * A + W < iq.BUDGET
    board = iq.ct.Board(*support)
    data = iq.ct.audit(board)
    signed = (
        m * A * data["jets"]
        - D * data["moment"]
        + data["weight_moment"]
        - N * data["rank"]
    )
    refund = 0
    for t in range((m * A + W) // D + 1, v + 1):
        count = board.prefix(t, W, c, C) - board.prefix(t - 1, W, c, C)
        assert count >= 0
        refund += (D * t - m * A - W) * count
    margins = []
    for d, w, q in tests:
        loss = board.graded_loss(A, D, d, w, q, A - D + 4, 0, d)
        margins.append((signed + refund - loss, d, w, q))
    assert min(margins)[0] > 0, margins
    return dict(
        data, signed=signed, refund=refund, tests=len(margins), weakest=min(margins)
    )


def boundaries():
    first = ((44, 4, 1), (4, 15, 1))
    second = []
    saved = [(0, 0, 0)]
    reduced = []
    assert len(CAPS) == 14 // 4
    for q, row in enumerate(CAPS, 1):
        assert len(row) + 4 * q == 15
        for w, top in enumerate(row, 4 * q):
            assert (w + 3) // 4 <= top <= 43
            if top < 43:
                second.append((top + 1, w, q))
            for d in range((w + 3) // 4, top + 1):
                if any(d >= i and w >= j and q >= h for i, j, h in FINAL):
                    reduced.append((d, w, q))
                else:
                    saved.append((d, w, q))
    a, b, _ = map(max, zip(*reduced, strict=True))
    return saved, (first, second, FINAL), ((D0, W0), (43, 14), (a, b))


def charges(cells, limits):
    V, T = 2 * V4 // ELL, 2 * W4 // ELL
    checks = pc.guards(V4, W4, ELL, 0, (0,))
    factor = 4 * L3**3 + K2

    def threefolds(s, t):
        assert s > t >= 4
        lead = pc.vol(3, s, t + 1) * factor + pc.vol(2, s, t) * K2
        phi = pc.ci.second(4, s, t + 1, s, t, s, t)
        return lead + phi * factor

    def deletion(s, t, support):
        assert s > t >= 4
        return 4 * L3**3 * pc.ci.second(4, s, t + 1, s, t, support[2], support[1])

    base = (
        pc.vol(4, V4, W4) * K2,
        threefolds(V, T),
        threefolds(D0, W0),
        *(deletion(*caps, support) for caps, support in zip(limits, AUX, strict=True)),
    )
    maxima = []
    for j in range(4):
        volume, cell = max(
            (ladder.partitions(d, w, q) if q else 0, (d, w, q))
            for d, w, q in cells
            if q == j
        )
        total = sum(base) + volume * L4**4
        maxima.append({"cell": cell, "volume": str(volume), "ceiling": ceil(total)})
    worst = max(row["ceiling"] for row in maxima)
    assert worst <= iq.BUDGET < 10**44, maxima
    return {
        "guards": checks,
        "base": list(map(ceil, base)),
        "maxima": maxima,
        "cells": len(cells),
        "ceiling": worst,
        "slack": iq.BUDGET - worst,
    }


def verify():
    assert 10000 < K < A < N and 0 < A - D + 4 < D
    assert 6 * A >= N and 10 * (A - K) >= N
    assert max(2 * V4, 2 * W4, *(max(row[1:3]) for row in AUX)) < K - 2600
    assert max(N, K + 1300, 10**44) < iq.BUDGET * 2**128
    cells, tests, limits = boundaries()
    first = primary()
    data = charges(cells, limits)
    aux = [auxiliary(s, cuts) for s, cuts in zip(AUX, tests, strict=True)]
    return {
        "agreements": A,
        "safe_errors": N - A,
        "first_failure_floor": N - A + 1,
        "primary": first,
        "auxiliary": aux,
        "limits": limits,
        "charges": data,
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(verify(), sort_keys=True))
