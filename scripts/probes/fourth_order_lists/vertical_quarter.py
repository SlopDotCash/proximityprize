"""Exact tests for low graded degree in vertical-quarter.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: vertical_quarter.py")


from fractions import Fraction as F

if __package__:
    from . import reciprocal_top as rt
    from . import shifted_quarter as sq
    from . import third_moment_orders as third
else:
    import reciprocal_top as rt
    import shifted_quarter as sq
    import third_moment_orders as third

tq, tc, D, N = sq.tq, sq.tc, sq.D, sq.N
A = 474344556
G = A - D + 4
U = 405000
RHO = F(200461, 10**6)
CELL = (23, 11, 2)
OTHER = (12, 13, 2)
S23 = (24000000, 23453232, 42409728, 3913104, 115689048)
S13 = (24000000, 23347128, 42409728, 3990288, 115753104)
LATE = (24000000, S23[1], sq.LATE[2], 4000000, S13[4])


def population():
    assert (N, D) == (third.N, third.D)
    assert third.AGREEMENTS[0] <= A <= third.AGREEMENTS[1]
    third.main()
    assert 0 < U < G
    cut = 2 * D - A - 7 - U
    gap = (cut - A + N // 2) ** 2 - N * (N * RHO - A + N // 4)
    assert cut > A - N // 2 and gap > 0
    print("length three", cut, gap)
    # Reduce both lengths to the majorant with r=4, m+r<=12.
    for g, h in ((9, 0), (15, 3), (34, 22)):
        b = 26 + F(2 * g + 12 + 3 * h, 5)
        assert b * b <= 160 * F(32 + 3 * h, 5)
    for r in (4, 5):
        assert 28 - 4 * r <= 12
        gap = (
            22 * D
            + A
            - 7
            - U
            - (
                F(32, 5) * N
                - 26 * A
                + 40 * RHO * N
                + F(3, 5) * ((23 - r) * D + (r - 4) * A)
            )
        )
        print("length", r, "gap", gap)
        assert gap > 0
    assert 28 - 5 * 3 < 14 and 5 * 6 > 28


def by_grade():
    for a in (A, A - 1):
        slack = sq.surplus(S23, a) - sq.late_loss(S23, CELL, a, grade=29)
        print("grade", a, slack, flush=True)
        assert slack > 0 if a == A else slack <= 0
    tight = sq.surplus(S23, A) - sq.late_loss(S23, CELL, A, saving=U)
    print("reduced allowance", tight)
    assert tight > 0


def weight_thirteen(agreements=A):
    gamma = agreements - D + 4
    lengths = [rt.unrestricted(4, 13, 5 - b, b) for b in range(6)]
    assert lengths == [5, 7, 8, 8, 7, 5]
    m, W, v, c, C = S13
    z, _, _, R = sq.data(S13)
    L, E = 2400, 60000000
    assert 0 < E < D and L * (14 * D + gamma) + m * agreements + W < tq.BUDGET
    v0 = min(v, (m * agreements - E) // D)
    assert min(v0 - 12 * L, W - 13 * L, c - 2 * L, C - 64 * L) > 0
    y, i, j, a, f, step = (tc.LinearForm(e + (0,)) for e in tc.I)
    x = i + j + a + f
    box = [(0, v0), (0, W), (0, W), (0, W), (0, c), (1, L)]
    cuts = [
        y + x + 12 * step - v0,
        i + 2 * j + 3 * a + 4 * f + 13 * step - W,
        f + 2 * step - c,
        y + 5 * x + 64 * step - C,
    ]
    lower = F(tc.count(box, cuts, k=100003), L)
    S = sq.surplus(S13, agreements)

    def loss(e=0, offset=0):
        return tq.loss(S13, agreements, 20, offset=offset, excess=e, cell=OTHER)

    sigma = F(tq.counts((m + 25 * L, W, v, c, C))[-1] - R, 25 * L)
    eta = lower - (loss(0, D) - loss()) / D
    assert 0 < eta <= lower and 0 < sigma <= z and eta <= 3 * sigma
    direct = S - loss(E)
    print("weight thirteen", lengths, "large excess", direct)
    assert direct > 0
    rows = []
    for r in range(4, 13):
        phi = r - (4 if r <= 8 else 6)
        assert phi * agreements + E <= r * D - 13
        for e in (0, E):
            gain = (
                eta * (12 * D + gamma + e - phi * agreements)
                - 13 * lower
                - sigma * F(3 * N, 4 * D) * ((12 - r) * D + e)
            )
            rows.append((S - loss(e) + L * gain, r, e))
    print("weight thirteen minimum", min(rows))
    assert len(rows) == 18 and min(rows)[0] > 0


def stages(agreements=A, special_board=S23, late_caps=LATE):
    special = ((17, 12, 2), (18, 12, 2), OTHER)
    tests = tuple(cell for cell in tq.STAGES[2][1] if cell not in special) + (
        (19, 12, 2),
        (13, 13, 2),
        (24, 11, 2),
    )
    assert len(tests) == 16 and CELL in tests
    stages = (*tq.STAGES[:2], (late_caps, tests), (sq.FINAL, special))
    for board in (
        special_board,
        S13,
        *(sq.late_support(t) for t in tests if t != CELL),
    ):
        assert all(0 < x <= y for x, y in zip(board, late_caps, strict=True))
        assert board[2] <= board[4] and 4 * board[3] <= board[1]

    def ordinary(s, rows, a):
        if s != late_caps:
            return tq.ordinary(s, rows, a)
        margins = []
        for cell in sorted(rows, key=lambda c: -c[2]):
            if cell == CELL:
                continue  # verified separately for the chosen support
            b = sq.late_support(cell)
            diff = sq.surplus(b, a) - sq.late_loss(b, cell, a)
            print("ordinary", cell, diff, flush=True)
            assert diff > 0
            margins.append((diff, cell))
        return {"weakest": min(margins)}

    cells, report = tq.initial_stages(
        agreements, stages, test=ordinary, final_cells=special
    )
    print(
        "primary",
        report["primary"]["margin"],
        "other minima",
        [r["weakest"] for r in report["auxiliary"]],
    )
    print("limits", report["limits"])

    # Reconstruct the state immediately before the special weight-eleven test.
    # All strict dominators must already have triggered an ordinary test.
    def dominates(c, t):
        return all(i >= j for i, j in zip(c, t, strict=True))

    d_max, w_max, q_max = report["limits"][0]
    assert [
        (d, w, q)
        for q in range(CELL[2], q_max + 1)
        for w in range(max(4 * q, CELL[1]), w_max + 1)
        for d in range(max((w + 3) // 4, CELL[0]), d_max + 1)
        if not any(
            dominates((d, w, q), t)
            for _, rows in stages[:-1]
            for t in rows
            if t != CELL
        )
    ] == [CELL]
    assert all(not dominates(CELL, t) for t in special)
    for cell in special:
        cells.remove(cell)
    assert len(cells) == 600
    # Count both the low-grade exceptional population and the two separate
    # coefficient-root reserves, even if a single history cannot use all three.
    reserve = 10**34 + 13 + 8 + 14
    costs = tq.charges(
        cells, report["limits"], agreements, exceptions=reserve, stages=stages
    )
    print(
        "population",
        costs["guards"],
        [(r["cell"], r["ceiling"]) for r in costs["maxima"]],
        costs["slack"],
    )
    return report["limits"], stages


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    population()
    by_grade()
    weight_thirteen()
    sq.wq.local_checks()
    sq.adapted(17, 65000, 350000000, agreements=A)
    sq.adapted(18, 50400, 75000000, agreements=A)
    stages()
    print("A, safe, first failure lower bound, gain", A, N - A, N - A + 1, sq.A - A)
