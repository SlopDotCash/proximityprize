"""Quarter-rate quadratics with the two trace coordinates priced separately.

See docs/research/proximity-gap/quadratic-trace.md. Run with assertions enabled.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: quadratic_trace.py")


from fractions import Fraction as F
from math import ceil

if __package__:
    from . import amplified_hankel as ah
    from . import graded_hit_orders as gr
else:
    import amplified_hankel as ah
    import graded_hit_orders as gr

g = ah.gq
tq, sq, K, D, N = ah.tq, ah.sq, ah.K, ah.D, ah.N
A = 474333122
L = K + 4
SPECIAL = {
    (23, 11, 2): (1300000, gr.UNIFORM),
    (18, 12, 2): (1700000, gr.OTHER),
    (17, 12, 2): (4100000, gr.OTHER),
    (12, 13, 2): (1300000, gr.OTHER),
}


def volume(e, h):
    assert e >= h > 0
    return F(h**3, 6) * (4 * e - F(11, 6) * h)


def trace(d, w):
    assert 11 <= w <= 13 and 12 <= d <= 23
    # Residual ordinate factors when the leading coefficient uses slot three.
    q = max((2 * d - 5) // 2, (4 * d - 6) // 3, (4 * d - 8) // 3)
    assert q == (4 * d - 6) // 3
    e, h = d - 2 + q + F(1, L), w - 7
    without = 2 * volume(d - 2 + (2 * d - 2) + F(1, L), h)
    ordinary = volume(e, h) + volume(e + d - 2, h + w - 8)
    ramified = 2 * volume(e + F(d - 2, 2), h + F(w - 8, 2))
    costs = (without, ordinary, ramified)
    print("ordinate degree cap", q, "multipliers", *map(ceil, costs))
    return max(costs) * L**4


def prior(d, w, limits, stages, a, *, primary=tq.PRIMARY, last=2, ell=tq.ELL):
    pc = tq.pc
    m = 4 * (K + 80) ** 3
    b = F(K * N, a)
    k2 = 1 + 2 * b + 4 * b**2

    def three(s, t):
        assert s > t >= 4 and 24 * s >= 25 * (t + 1)
        return (pc.vol(3, s, t + 1) + pc.ci.second(4, s, t + 1, s, t, s, t)) * (
            m + k2
        ) + pc.vol(2, s, t + 1) * k2

    _, weight, total, _, _ = primary
    result = (
        pc.vol(4, total, weight) * k2
        + three(total // ell, weight // ell)
        + three(2 * total // ell - 2 * d, 2 * weight // ell - 2 * w)
    )
    for (i, j, r), (board, _) in zip(limits, stages, strict=True):
        s, t = i - d, j - w
        assert r >= last and s >= 0 and t >= 0
        if r > last and t >= 4 and s > 0:
            s = max(s, t + 1)
            result += m * pc.ci.second(4, s, t + 1, s, t, board[2], board[1])
    return result


def retained(cell, saving, board, limits, stages, a):
    d, w, last = cell
    assert last == 2 and 0 < saving < a - D and 3 * D <= 4 * (a - D + 4 - saving)
    assert all(0 < x <= y for x, y in zip(board, stages[2][0], strict=True))
    assert board[2] <= board[4] and 4 * board[3] <= board[1]
    loss = sq.late_loss(board, cell, a, grade=max(d, 5 * (w // 3)), saving=saving)
    gap = sq.surplus(board, a) - loss
    print("cell", cell, "saving", saving, "uniform margin", gap)
    assert gap > 0
    base = prior(d, w, limits[:3], stages[:3], a)
    low = gr.charge(d, w, board[2], board[1])
    split = gr.split_charge(d, w)
    ladder = tq.old.ladder.ladder(max(d, w), w, last)
    assert 2 * (16 * saving + 100) < K
    hankel = ladder * (16 * saving + 70) * L**3
    other = trace(d, w)
    total = ceil(base + max(split, low + max(other, hankel)))
    print(
        "ladder",
        ladder,
        "prior split low Hankel trace total",
        *map(ceil, (base, split, low, hankel, other, total)),
        flush=True,
    )
    assert total < tq.BUDGET
    return total


def terminal(limits, stages):
    # vq.stages computes the previous 600 costs, omitting the four stops.
    # Replay the actual schedule independently of the placeholder tests.
    assert limits == [(130, 73, 13), (64, 23, 5), (47, 15, 3), (18, 13, 2)]
    ordinary = [c for _, tests in stages[:3] for c in tests if c != g.vq.CELL]
    assert len(stages[2][1]) == 16 and g.vq.CELL in stages[2][1]
    assert set(stages[3][1]) | {g.vq.CELL} == set(SPECIAL)

    def dominates(u, t):
        return all(x >= y for x, y in zip(u, t, strict=True))

    dm, wm, qm = limits[0]
    live = {(0, 0, 0)} | {
        (d, w, q)
        for q in range(1, qm + 1)
        for w in range(4 * q, wm + 1)
        for d in range((w + 3) // 4, dm + 1)
        if not any(dominates((d, w, q), t) for t in ordinary)
    }
    assert len(live) == 604 and set(SPECIAL) <= live
    assert {u for u in live if any(dominates(u, t) for t in SPECIAL)} == set(SPECIAL)
    assert all(
        max(u[j] for u in live) == max(u[j] for u in live - SPECIAL.keys())
        for j in (0, 1)
    )
    print("terminal triples including empty", len(live))


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for certificate verification")
    assert (N, K, D, tq.ELL) == (2**30, 2**28, 2**28 - 1, 31)
    m = tq.PRIMARY[0]
    z, p, u, rank = tq.counts(tq.PRIMARY)
    for a in (A, A - 1):
        margin = (m * a - 30 * (a - D + 4)) * (z - 1) - D * p + u - N * rank
        print("primary", a, margin, flush=True)
        assert (margin > 0) == (a == A)
    ah.symbols(max(saving for saving, _ in SPECIAL.values()))
    limits, stages = g.vq.stages(A, g.SPECIAL, g.LATE)
    terminal(limits, stages)
    costs = [
        retained(cell, saving, board, limits, stages, A)
        for cell, (saving, board) in SPECIAL.items()
    ]
    assert max(costs) == 150607262350769013137871785353875018766
    print("agreements, safe, first failure floor", A, N - A, N - A + 1)


if __name__ == "__main__":
    verify()
