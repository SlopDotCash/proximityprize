"""Quarter-rate quotient with graded hit orders and projections through length nine."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: long_quarter.py")


import json
from pathlib import Path

if __package__:
    from . import cubic_hit_moment as cubic
    from . import graded_hit_orders as graded
    from . import graph_quarter as graph
    from . import newton_quarter as nq
else:
    import cubic_hit_moment as cubic
    import graded_hit_orders as graded
    import graph_quarter as graph
    import newton_quarter as nq

vq, sq = graph.vq, graph.sq
A = 474343371
GRADE = 50
SPECIAL = (*graph.SPECIAL[:4], 115100000)
TABLES = {
    0: (9, 5, 1, 1, 1),
    1: (9, 5, 2, 2),
    3: (8, 4, 2, 1, 1, 1),
    4: (8, 4, 3, 1),
    5: (8, 4, 2, 1, 1),
}
STAGES = (
    (0, ((1, 1),)),
    (1, nq.units(2)),
    (3, ((1, 1, 1),)),
    (4, ((1, 0, 0),)),
    (5, nq.units(3)),
)


def long_lengths():
    nq.projection_check(STAGES, TABLES, 9)
    assert 5 * 10 >= GRADE
    records = json.loads(Path(__file__).with_suffix(".json").read_text())
    data = {(i, tuple(p)): z for i, p, z in records}
    assert len(data) == len(records)
    for i, masks in STAGES:
        table = TABLES[i]
        r = table[0]
        assert all(len(v) == (2 if r == 9 else 3) for v in masks)
        assert (r, GRADE - 1 - 5 * r) in ((9, 4), (8, 9))
        margins = [
            nq.check(table, part, data.pop((i, part)))
            for m in range(GRADE - 5 * r)
            for part in nq.partitions(m)
        ]
        print(i, table, len(margins), min(margins), flush=True)
    assert not data


def schedule():
    assert nq.AGREEMENTS[0] <= graded.LO <= A <= graded.HI <= nq.AGREEMENTS[1]
    assert nq.N == graph.N and nq.D == graph.D and nq.U == 405000
    assert graded.Q * 10**6 == nq.Q and nq.E == 33000000
    assert vq.CELL == (23, 11, 2)
    for a in (A, A - 1):
        margin = sq.surplus(SPECIAL, a) - sq.late_loss(SPECIAL, vq.CELL, a, grade=GRADE)
        print("grade", GRADE, a, margin, flush=True)
        assert margin > 0 if a == A else margin <= 0
    direct = sq.surplus(SPECIAL, A) - sq.late_loss(SPECIAL, vq.CELL, A, excess=nq.E)
    print("large excess", direct, flush=True)
    assert direct > 0
    for j in (1, 2, 3, 4):
        assert graded.SMALL[j] + graded.UNIFORM[j] <= graph.LATE[j]
    assert all(x <= y for x, y in zip(SPECIAL, graph.LATE, strict=True))
    vq.weight_thirteen(A)
    sq.wq.local_checks()
    sq.adapted(17, 65000, 350000000, agreements=A)
    sq.adapted(18, 50400, 75000000, agreements=A)
    limits, stages = vq.stages(A, SPECIAL, graph.LATE)
    graph.retained(limits, stages, A, split_only=True)
    print(
        "A, safe, first failure lower bound, gain",
        A,
        graph.N - A,
        graph.N - A + 1,
        graph.A - A,
    )


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    long_lengths()
    schedule()
    cubic.main()
    graded.main()
    nq.replay()


if __name__ == "__main__":
    verify()
