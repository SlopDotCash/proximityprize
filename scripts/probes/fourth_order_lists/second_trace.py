"""Quarter-rate list certificate with two deletion stages and a second trace congruence."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: second_trace.py")


from fractions import Fraction as F
from math import ceil

if __package__:
    from . import leading_cubic_hit as lead
    from . import quadratic_trace as qt
    from . import stopped_cubic as stop
    from . import top_cubic_hit as top
else:
    import leading_cubic_hit as lead
    import quadratic_trace as qt
    import stopped_cubic as stop
    import top_cubic_hit as top

N, K, D, L, tq, gr = qt.N, qt.K, qt.D, qt.L, qt.tq, qt.gr
A = 474273625
PRIMARY = (2360, 2310, 4143, 425, 11422)
EARLY = (500, 487, 883, 81, 2410)
MIDDLE = (400000, 389920, 706840, 66668, 1928800)
EARLY_TESTS = ((63, 4, 1), (6, 21, 1))
MID_TESTS = (
    (43, 4, 1),
    (4, 15, 1),
    (27, 11, 1),
    (22, 12, 1),
    (17, 13, 1),
    (14, 14, 1),
    (29, 10, 2),
    (25, 11, 2),
    (21, 12, 2),
    (15, 13, 2),
    (10, 14, 2),
    (17, 12, 3),
    (12, 13, 3),
    (8, 14, 3),
)
STOPS = ((14, 12, 3), (9, 13, 3), (23, 11, 2), (17, 12, 2), (12, 13, 2))
SPECIAL = {
    (d, w, q)
    for (_, w, q), lo, hi in zip(
        STOPS, (14, 9, 23, 17, 12), (16, 11, 24, 20, 14), strict=True
    )
    for d in range(lo, hi + 1)
}
STAGES = ((EARLY, EARLY_TESTS), (MIDDLE, MID_TESTS), (gr.UNIFORM, STOPS))
SAVING = 9000000


def uniform(board, cell, a, saving=0, *, slope=(5, 7)):
    m, W, v, c, C = board
    d, w, q = cell
    assert 0 < 4 * c <= W and 0 < v <= C and max(W, v) < K - 2600
    b, h = slope if saving else (3, 4)
    gamma = a - D + 4 - saving
    assert 0 < b * D <= h * gamma < h * D
    j = gr.step
    grade = max(d, 5 * ((w + 3) // 4))
    box = [(0, v), (0, W), (0, W), (0, W), (0, c), (1, min(v // d, W // w, c // q))]
    cuts = [
        gr.total + d * j - v,
        gr.weight + w * j - W,
        gr.r + q * j - c,
        gr.total + 4 * gr.length + grade * j - C,
        h * gr.total + (h * d + b) * j - h * (m * a + W + gamma - 1) // D,
    ]
    margin = qt.sq.surplus(board, a) - gamma * gr.tc.count(box, cuts, k=100003)
    print("comparison", cell, saving, margin, flush=True)
    assert margin > 0
    return margin


def ordinary(board, tests, a):
    if board == EARLY:
        return tq.ordinary(board, tests, a)
    assert board == MIDDLE
    triple = (*board[:3], 55600, board[4])
    return {
        "weakest": min(
            (uniform(triple if cell[2] == 3 else board, cell, a), cell)
            for cell in tests
        )
    }


def quadratic(d, w, *, agreements=A, saving=SAVING, slope=(5, 7)):
    board = gr.UNIFORM if w == 11 else gr.OTHER
    assert 0 < saving < agreements - D and 32 * saving + 200 < tq.BUDGET
    uniform(board, (d, w, 2), agreements, saving, slope=slope)
    assert 12 <= d <= 25 and 11 <= w <= 13
    # Three alternatives for the discriminant in slot three.
    deg = max((2 * d - 5) // 3, (4 * d - 6) // 5, (4 * d - 8) // 5)
    assert deg == (4 * d - 6) // 5
    e, h = d - 2 + deg + F(1, L), w - 7
    vol = qt.volume
    trace = L**4 * max(
        2 * vol(d - 2 + 2 * d - 2 + F(1, L), h),
        vol(e, h) + vol(e + d - 2, h + w - 8),
        2 * vol(e + F(d - 2, 2), h + F(w - 8, 2)),
    )
    ladder = tq.old.ladder.ladder(max(d, w), w, 2)
    hankel = ladder * (16 * saving + 70) * L**3
    print("residual degree, Hankel, trace", deg, ceil(hankel), ceil(trace))
    return gr.charge(d, w, board[2], board[1]) + max(hankel, trace)


def split(d, w, q):
    assert q in (2, 3)
    return max(
        tq.graph(i, u, 1) + tq.partition(d - i, w - u, q - 1)
        for u in range(4, w - 4 * (q - 1) + 1)
        for i in range((u + 3) // 4, d - (w - u + 3) // 4 + 1)
    )


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for certificate verification")
    assert (N, K, D, tq.ELL) == (2**30, 2**28, 2**28 - 1, 31)
    assert 0 < SAVING < A - D and 32 * SAVING + 200 < tq.BUDGET
    qt.ah.symbols(SAVING, 24)
    m, W, v, _, _ = PRIMARY
    cells, rep = tq.initial_stages(
        A, STAGES, test=ordinary, final_cells=SPECIAL, primary=PRIMARY
    )
    limits = rep["limits"]
    print(
        "entry caps",
        limits,
        "primary",
        rep["primary"],
        "minima",
        *[r["weakest"] for r in rep["auxiliary"]],
    )
    assert limits == [(133, 74, 13), (62, 20, 5), (24, 13, 3)]
    prev = rep["primary"]["margin"] - (m - 30) * (rep["primary"]["jets"] - 1)
    assert prev <= 0
    print("primary margin at A-1", prev)
    assert len(SPECIAL) == 15 and len(cells) == 543 and SPECIAL <= set(cells)
    dm, wm, qm = map(max, zip(*cells, strict=True))
    guards = tq.pc.guards(v, W, 31, dm, range(wm + 1))
    print("terminal, special, cofactor guards", len(cells), len(SPECIAL), guards)
    assert guards == 81848 and qm == 3
    assert lead.A <= A and top.LO <= A <= top.HI and stop.A <= A
    lead.verify()
    top.verify()
    stopped = stop.verify(A)
    rows = []
    for d, w, q in cells:
        cell = (d, w, q)
        prior = qt.prior(d, w, limits[:2], STAGES[:2], A, primary=PRIMARY, last=q)
        if cell not in SPECIAL:
            rows.append((prior + tq.partition(*cell), q, cell))
            continue
        if q == 2:
            single = quadratic(d, w)
        elif w == 12:
            single = lead.charge(d)
        elif d in (9, 10):
            single = 2 * gr.charge(d, w, top.BOARD[2], top.BOARD[1])
        else:
            assert cell == (11, 13, 3)
            single = stopped[d]  # Includes the split bound too.
        two = split(d, w, q)
        price = prior + max(two, single)
        print(
            "special",
            cell,
            "prior, splitting, auxiliary, total",
            *map(ceil, (prior, two, single, price)),
            flush=True,
        )
        rows.append((price, 4, cell))
    assert len(rows) == len(cells)
    for group in range(5):
        price, _, cell = max(r for r in rows if r[1] == group)
        print("maximum", group, cell, ceil(price), tq.BUDGET - ceil(price))
    assert ceil(max(rows)[0]) < tq.BUDGET
    print("agreements, safe errors, first failure floor", A, N - A, N - A + 1)


if __name__ == "__main__":
    verify()
