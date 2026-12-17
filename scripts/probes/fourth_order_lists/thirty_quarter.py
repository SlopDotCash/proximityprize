"""Quarter rate with primary multiplicity thirty and stopped quadratic comparisons."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: thirty_quarter.py")


from math import ceil
from types import SimpleNamespace

if __package__:
    from . import second_trace as st
else:
    import second_trace as st

qt, gr, tq, stop = st.qt, st.gr, st.tq, st.stop
N, K, D = st.N, st.K, st.D
A = 474242855
ELL = 30
LATE = qt.g.LATE
TESTS = (
    (31, 11, 1),
    (22, 12, 1),
    (17, 13, 1),
    (14, 14, 1),
    (12, 15, 1),
    (34, 10, 2),
    (26, 11, 2),
    (16, 13, 2),
    (10, 14, 2),
    (9, 15, 2),
    (18, 12, 3),
    (13, 13, 3),
    (8, 14, 3),
    (8, 15, 3),
)
TRACE = {
    (23, 11): 9,
    (24, 11): 8,
    (25, 11): 6,
    (17, 12): 11,
    (18, 12): 9,
    (19, 12): 8,
    (20, 12): 6,
    (21, 12): 5,
    (12, 13): 9,
    (13, 13): 8,
}
SPECIAL = (
    {(d, w, 2) for d, w in TRACE}
    | {(14, 13, 2), (15, 13, 2)}
    | {(d, 12, 3) for d in range(15, 18)}
    | {(d, 13, 3) for d in range(9, 13)}
)
STAGES = (
    *tq.STAGES[:2],
    (LATE, TESTS),
    (gr.UNIFORM, ((23, 11, 2), (17, 12, 2), (12, 13, 2), (15, 12, 3), (9, 13, 3))),
)


def ordinary(board, tests, a):
    if board != LATE:
        return tq.ordinary(board, tests, a)
    rows = []
    for cell in tests:
        support = qt.sq.late_support(cell)
        assert all(0 < x <= y for x, y in zip(support, board, strict=True))
        margin = qt.sq.surplus(support, a) - qt.sq.late_loss(support, cell, a)
        assert margin > 0
        rows.append((margin, cell))
    return {"weakest": min(rows)}


def quadratic_stop():
    assert stop.A == A and stop.GAMMA == A - D + 4
    m, v = stop.M, stop.V
    weight, cap, steps, excess = 11600000, 1950000, 300000, 600000000
    assert 4 * stop.GAMMA >= 3 * D and stop.GAMMA + excess >= 3 * D
    assert m * A + weight < tq.BUDGET and max(v, weight) < K - 2600
    assert gr.OTHER[2] <= v and gr.OTHER[1] <= weight
    stop.full(q=2, first=14, clipped=gr.OTHER, slope=3)
    z, moment, u = stop.dimensions(SimpleNamespace(v=v, W=weight, c=cap))
    surplus = m * A * z - D * moment + u - N * gr.tc.rank(m, weight, v, cap)[2]
    for d in (14, 15):
        stop.stopped(
            d,
            surplus,
            m * z,
            q=2,
            limits=(weight, cap, steps),
            excess_cap=excess,
            linear=4400000,
            penalty=220000000,
        )
    return {d: gr.charge(d, 13, v, weight) for d in (14, 15)}


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for certificate verification")
    assert (N, K, D) == (2**30, 2**28, 2**28 - 1)
    qt.ah.symbols(max(TRACE.values()) * 10**6, 25)
    cells, report = tq.initial_stages(
        A, STAGES, test=ordinary, final_cells=SPECIAL, ell=ELL
    )
    limits = report["limits"]
    print(
        "stage caps",
        limits,
        "primary",
        report["primary"],
        "minima",
        *[row["weakest"] for row in report["auxiliary"]],
        flush=True,
    )
    assert limits[:3] == [(135, 75, 13), (64, 23, 5), (47, 15, 3)]
    m, W, v, _, _ = tq.PRIMARY
    prev = report["primary"]["margin"] - (m - ELL + 1) * (report["primary"]["jets"] - 1)
    assert prev <= 0
    print("margin at A-1", prev)
    assert len(cells) == 619 and len(SPECIAL) == 19 and SPECIAL <= set(cells)
    dm, wm, qm = map(max, zip(*cells, strict=True))
    guards = tq.pc.guards(v, W, ELL, dm, range(wm + 1))
    print(
        "terminal triples, special, cofactor guards", len(cells), len(SPECIAL), guards
    )
    assert guards == 89284 and qm == 3
    assert st.lead.A <= A and st.top.LO <= A <= st.top.HI
    st.lead.verify()
    st.top.verify()
    cubic = stop.verify(A)
    quad = quadratic_stop()
    rows = []
    for d, w, q in cells:
        cell = (d, w, q)
        prior = qt.prior(d, w, limits[:3], STAGES[:3], A, last=q, ell=ELL)
        if cell not in SPECIAL:
            rows.append((prior + tq.partition(*cell), q, cell))
            continue
        if (d, w) in TRACE and q == 2:
            one = st.quadratic(
                d, w, agreements=A, saving=TRACE[d, w] * 10**6, slope=(7, 10)
            )
        elif q == 2:
            assert w == 13
            one = quad[d]
        elif w == 12:
            one = st.lead.charge(d)
        elif d <= 10:
            one = 2 * gr.charge(d, w, st.top.BOARD[2], st.top.BOARD[1])
        else:
            one = cubic[d]
        total = prior + max(one, st.split(d, w, q))
        print("special", cell, "ceiling", ceil(total), flush=True)
        rows.append((total, 4, cell))
    for label in range(5):
        price, _, cell = max(r for r in rows if r[1] == label)
        print("maximum", label, cell, ceil(price), tq.BUDGET - ceil(price))
    assert len(rows) == 619 and ceil(max(rows)[0]) < tq.BUDGET
    print("agreements, safe, first failure floor", A, N - A, N - A + 1)


if __name__ == "__main__":
    verify()
