"""Quarter-rate schedule retaining a low-grade (23,11,2) product."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: graph_quarter.py")


from fractions import Fraction as F
from math import ceil

if __package__:
    from . import four_cap_graph as graph
    from . import vertical_quarter as vq
else:
    import four_cap_graph as graph
    import vertical_quarter as vq

sq, tq, D, N = vq.sq, vq.tq, vq.D, vq.N
A = 474344126
SPECIAL = (24000000, 23457299, 42409669, 3915180, 115438928)
LATE = (SPECIAL[0], SPECIAL[1], sq.LATE[2], 4000000, vq.S13[4])


def retained(limits, stages, agreements=A, *, split_only=False):
    assert graph.K == tq.K and 7 * (agreements - tq.K) >= N
    assert limits == [(130, 73, 13), (64, 23, 5), (47, 15, 3), (18, 13, 2)]
    pc = tq.pc
    B = F(tq.K * N, agreements)
    K2 = 1 + 2 * B + 4 * B**2
    M = 4 * tq.old.L3**3
    assert tq.old.L3 == tq.K + 80

    def three(s, t):
        assert s > t >= 4 and 24 * s >= 25 * (t + 1)
        return (pc.vol(3, s, t + 1) + pc.ci.second(4, s, t + 1, s, t, s, t)) * (
            M + K2
        ) + pc.vol(2, s, t + 1) * K2

    _, W, v, _, _ = tq.PRIMARY
    l = tq.ELL
    assert (v // l, W // l, 2 * v // l - 46, 2 * W // l - 22) == (130, 73, 215, 124)
    base = pc.vol(4, v, W) * K2 + three(130, 73) + three(215, 124)
    costs = []
    for (s, t, q), (board, _) in zip(limits, stages, strict=True):
        if q <= 2:
            continue
        s, t = s - 23, t - 11
        assert s >= t + 1 and t >= 4
        costs.append(M * pc.ci.second(4, s, t + 1, s, t, board[2], board[1]))
    assert len(costs) == 3
    split = max(
        tq.graph(i, w, 1) + tq.graph(23 - i, 11 - w, 1)
        for w in range(4, 8)
        for i in range((w + 3) // 4, 24 - (11 - w + 3) // 4)
    )
    if split_only:
        total = ceil(base + sum(costs) + split + 22)
        assert total <= tq.BUDGET
        print("split-only ceiling", total)
        return
    bound = graph.graph()
    assert split < bound < tq.BUDGET
    total = ceil(base + sum(costs) + bound + 22)
    print("retained base and deletions", ceil(base), list(map(ceil, costs)))
    print(
        "split, graph, total, unused",
        ceil(split),
        ceil(bound),
        total,
        tq.BUDGET - total,
    )
    assert total <= tq.BUDGET


def verify():
    for a in (A, A - 1):
        diff = sq.surplus(SPECIAL, a) - sq.late_loss(SPECIAL, vq.CELL, a, grade=41)
        print("grade 41", a, diff, flush=True)
        assert diff > 0 if a == A else diff <= 0
    vq.weight_thirteen(A)
    sq.wq.local_checks()
    sq.adapted(17, 65000, 350000000, agreements=A)
    sq.adapted(18, 50400, 75000000, agreements=A)
    limits, stages = vq.stages(A, SPECIAL, LATE)
    retained(limits, stages)
    print("A, safe, first failure lower bound, gain", A, N - A, N - A + 1, vq.A - A)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify()
