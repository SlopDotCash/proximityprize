"""Quarter-rate clipped tangent certificate. Run python3 -B clipped_tangent.py."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: clipped_tangent.py")


import json
from copy import copy
from fractions import Fraction
from functools import cache
from itertools import accumulate
from math import ceil

if __package__:
    from . import graded_tilt as gt
else:
    import graded_tilt as gt

ct = gt.ct
tc, cr = ct.tc, ct.cr
ci, N, BUDGET = tc.ci, tc.N, tc.BUDGET
A, K = 475514980, N // 4
D = K - 1
GAMMA = A - D + 4
ELL, POWER, ORDER = 44, 46, 2
# Each support gives m, W, v, c, C for the cut t+4x <= C.
PRIMARY = (2310, 2264, 4058, 416, 11180)
AUX = {
    "early": (12500, 12000, 22142, 1688, 60500),
    "linear": (60000, 58200, 106285, 10140, 290400),
    "higher": (29000, 27811, 51371, 3552, 140438),
    "isolated": (320000, 306880, 566858, 39200, 1549664),
}
LINEAR = (28, 25, 23, 20, 16, 10, 4)
STEPS = (200, 1600, 12000, 40000, 180000, 650000, 2300000, 7500000, 16000000)
EARLY = ((19, 8, 2), (3, 11, 2), (32, 4, 1), (4, 12, 1))
L = PRIMARY[0] * A - (ELL - 1) * (A - D)
D0, W0, Q0, U0, M = (x // ELL for x in (PRIMARY[2], PRIMARY[1], *PRIMARY[3:], L - 1))


class Board(gt.Graded):
    """Keep only the partition tables used by the clipped counts and losses."""

    def __init__(self, m, W, v, c, cap):
        self.m, self.W, self.v, self.c = m, W, v, c
        self.tilt = (1, 4, cap)
        self.Q = cr.tq.table(W + 2, [1, 2, 3, 4], range(1, 5))
        self.F = self.Q[0]
        self.P = list(accumulate(self.F, initial=0))

    def prefix(self, v, W, c, cap):
        view = copy(self)
        view.tilt = (1, 4, cap)
        return cr.Capped.clipped_count(view, v, W, c, 0)


def audit(board):
    m, W, v, c = board.m, board.W, board.v, board.c
    assert 0 < c <= W // 4 and max(v + 2 * W + 1, m) < BUDGET
    data = ct.audit(board, board.tilt)
    assert data["jets"] == board.prefix(v, W, c, board.tilt[2])
    return data


def primary():
    m, W, v, _, _ = PRIMARY
    assert N == 2**30 and 6 <= K < A < N and 0 < A - D < N // 4
    assert 4 <= ELL <= m and ELL**3 <= 54 * (ELL - 3) ** 2
    assert POWER >= 10 and D0 >= 1 and 4 * ELL <= W
    assert max(ELL * (10 * v + POWER * W), 3 * (K + 1) * (D0 + 1), N) < BUDGET
    assert D0 <= 150 and 150 * A + 300 * K * N < N**2 * A and N**2 - 9 >= N * (A - D)
    data = audit(Board(*PRIMARY))
    margin = L * (data["jets"] - 1) - D * data["moment"] - N * data["rank"]
    assert margin > 0 and L > D * v
    return dict(data, cutoff=L, margin=margin, caps=(D0, W0, Q0, U0, M))


def refund(board, z):
    theta = 2 * GAMMA - 1
    limit = (board.m * A - ORDER * (M + theta) - M) // D
    counts = []
    for j in range(1, ORDER + 1):
        cap = board.tilt[2] - j * U0
        v = min(board.v - j * D0, limit, cap)
        W, c = board.W - j * W0, board.c - j * Q0
        assert min(v, W, c) > 0
        counts.append(board.prefix(v, W, c, cap))
    assert all(0 < x <= z for x in counts)
    penalty = ORDER * theta * z + M * sum(z - x for x in counts)
    return {"limit": limit, "counts": counts, "penalty": penalty}


def alternatives(a, d, w, steps, mu):
    """At each failure retain the previous allowance and increase the degree."""
    gap = a - D + 4
    old = 0
    for u in steps:
        assert old < u < gap
        lower = D - 4 + 4 * (a - u) + 5 * max(D - 4 - u, 0)
        yield d, w, 2, gap - old, max(0, lower - d * D + w), mu
        old = u
    yield d, w, 2, gap - old, 0, mu


def cases(key):
    if key == "early":
        for d, w, q in EARLY:
            yield d, w, q, GAMMA, 0, d
    elif key == "linear":
        for w, cap in enumerate(LINEAR, 4):
            yield cap + 1, w, 1, GAMMA, 0, cap + 1
        yield 4, 11, 1, GAMMA, 0, 4
    elif key == "higher":
        yield 2, 8, 2, ci.fi.gamma(A, D) + 8, 0, 2
        yield from alternatives(A, 5, 9, (15000000,), 5)
        yield 3, 10, 2, GAMMA, 0, 3
    else:
        assert key == "isolated"
        yield from alternatives(A, 12, 8, STEPS, 20)


def auxiliary(key):
    board = Board(*AUX[key])
    assert board.v == board.m * A // D
    data = audit(board)
    z = data["jets"]
    surplus = (
        board.m * A * z - D * data["moment"] + data["weight_moment"] - N * data["rank"]
    )
    penalty = 0
    if key == "early":
        data["refund"] = refund(board, z)
        penalty = data["refund"]["penalty"]

    def test(a, cut):
        d, w, q, gap, excess, mu = cut
        assert 0 < gap < D and excess >= 0
        loss = board.graded_loss(a, D, d, w, q, gap, excess, mu)
        margin = surplus - (A - a) * board.m * z - loss - penalty
        return {"cut": cut, "loss": loss, "margin": margin}

    tests = [test(A, cut) for cut in cases(key)]
    assert all(row["margin"] > 0 for row in tests)
    if key == "isolated":
        assert board.v * D <= board.m * (A - 1)
        previous = test(A - 1, next(alternatives(A - 1, 12, 8, STEPS, 20)))
        assert previous["margin"] < 0
        data["previous"] = previous
    return dict(data, surplus=surplus, tests=tests)


def products():
    yield (0, 0, 0), Fraction(0)
    for w, cap in enumerate(LINEAR, 4):
        for d in range((w + 3) // 4, cap + 1):
            yield (d, w, 1), ci.linear(A, d, w)
    for d in (3, 4):
        cost = ci.quadratic(d, 9)
        for j in (4, 5):
            for r in range((j + 3) // 4, d + 1 - (9 - j + 3) // 4):
                cost = max(cost, ci.linear(A, r, j) + ci.linear(A, d - r, 9 - j))
        yield (d, 9, 2), cost


def charges():
    B = Fraction(K * N, A)
    E, F = D0 - 1, W0 - 4
    assert 1 <= F <= E and 36 * E >= 25 * F
    singular = ci.second(4, E, F, D0, W0, E, F) * sum((2 * B) ** j for j in range(4))

    @cache
    def outside(r):
        W = max(4 * ELL, PRIMARY[1] - ELL * r)
        assert 4 * ELL <= W <= PRIMARY[1]
        assert 10 * D0 + POWER * (W // ELL) >= 10 + 4 * POWER
        args = (4, A, W, PRIMARY[2], ELL, POWER)
        out = tc.cross_order.charge(*args, 0, 0) / 2
        assert tc.cross_order.fourth.cost(*args, pinned=True)[0] <= out
        return out

    def degrees(key):
        return AUX[key][2], AUX[key][1]

    assert all(x >= y for x, y in zip(degrees("isolated"), degrees("higher")))
    rows = []
    terminal = list(products())
    for (d, w, q), term in terminal:
        higher = ci.deletion(
            max(0, 18 - d, 10 - w), max(0, 10 - w), *degrees("isolated")
        )
        last = 0 if q else ci.deletion(31, 11, *degrees("linear"))
        for r in range(w, W0 + 1):
            if 0 < r - w < 4:
                continue
            early = ci.deletion(max(D0 - d, r - w), r - w, *degrees("early")) / (
                ORDER + 1
            )
            parts = (
                outside(r),
                singular,
                2 * (W0 + 1) * N**2,
                early * B**3,
                higher * B**3,
                last * B**3,
                term * B**4,
            )
            assert all(isinstance(x, (int, Fraction)) for x in parts)
            rows.append((sum(parts), (d, w, q, r), parts))
    total, cell, parts = max(rows)
    assert (len(terminal), len(rows)) == (121, 5202)
    assert cell == (16, 8, 1, 51)
    assert ceil(total) < BUDGET < total + ORDER * parts[3]
    return {
        "products": len(terminal),
        "rows": len(rows),
        "cell": cell,
        "ceiling": ceil(total),
        "parts": list(map(ceil, parts)),
        "budget": BUDGET,
        "undiscounted": ceil(total + ORDER * parts[3]),
    }


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    result = {
        "agreements": A,
        "first_failure_floor": N - A + 1,
        "primary": primary(),
        "charges": charges(),
        "auxiliaries": {key: auxiliary(key) for key in AUX},
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
