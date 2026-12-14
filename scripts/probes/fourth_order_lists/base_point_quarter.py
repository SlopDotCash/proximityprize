"""Weighted base-point subtraction in the multiplicity-29 quarter-rate schedule."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: base_point_quarter.py")


from fractions import Fraction as F
from math import ceil, prod
from unittest.mock import patch

if __package__:
    from . import twenty_nine_quarter as prior
else:
    import twenty_nine_quarter as prior

st, tq, qt, gr = prior.st, prior.tq, prior.qt, prior.gr
N, K, D, L = prior.N, prior.K, prior.D, prior.L
M, ELL = prior.M, prior.ELL
A = 474144200
GAMMA = A - D + 4
HEIGHT, V = M * A // D, 12 * M * A // D
MIDDLE = (3200, 3119, 5655, 524, 15430)
LATE = (M, 980500, HEIGHT, 181000, 4822000)
STAGES = (
    prior.STAGES[0],
    (MIDDLE, prior.STAGES[1][1]),
    (LATE, prior.TESTS),
    ((12 * M, 11600000, V, 1950000, 5 * V), tuple(sorted(prior.SPECIAL))),
)
VARIANCES = {(12, 3): 140, (13, 2): 190, (13, 3): 300, (14, 2): 130, (14, 3): 180}
GROUPS = {
    key: (lo, hi, VARIANCES[key], penalty)
    for key, (lo, hi, _, penalty) in prior.GROUPS.items()
}


def ordinary(board, tests, a):
    if board != LATE:
        return tq.ordinary(board, tests, a)
    margins = []
    for cell in tests:
        W = {(28, 11, 2): 980500, (24, 12, 2): 977800}.get(cell, 974800)
        assert W <= LATE[1]
        support = (M, W, HEIGHT, (0, 181000, 165000, 139000)[cell[2]], LATE[4])
        margins.append((st.uniform(support, cell, a), cell))
    return {"weakest": min(margins)}


def adjusted():
    """High and low regular charges at (17,12,2), paid on a single factor."""
    d, w, U = 17, 12, 17500000
    directions = ((17, 12), (16, 8), (17, 13), (16, 9), (32, 18))
    base = (
        prod(y for _, y in directions)
        * (sum(F(x, y) for x, y in directions) - F(25, 12))
        / 24
    )
    full = tq.old.ladder.ladder(d, w, 2)
    assert base == tq.finite.base(d, w) == 52200 and full == 40581
    eta = F(999, 1000)
    adjusted_degree = full - base * eta**4 / 6
    assert adjusted_degree == F(319157478347913, 10**10)
    assert K - 4 >= eta * L and U < A - D and 7 * D <= 10 * (GAMMA - U)
    for j in (2, 3, 4):
        h = min(j, 3) * U
        r = 2 * h
        level = r * (r - 1 + j + 32)
        assert level - j * r >= eta * level and 2 * r + 32 + j < K and level < tq.BUDGET
        assert level <= (r - h) * (12 * U + 70)
    for odd in range(1, 53, 2):
        for drop in range(3):
            beta = F(odd, 2) - drop
            assert beta < 32
            for z in (32 - beta, 1 + beta, -beta):
                assert (
                    z.denominator == 2
                    and 2 * (abs(z) + 32 + 12 * U) < 32 * U + 200 < tq.BUDGET
                )
    factor = (12 * U + 70) * L**3
    assert full * factor > tq.BUDGET
    hankel = adjusted_degree * factor
    a, h = d - 2, w - 7
    e = a + (4 * d - 6) // 5 + F(1, L)
    vol = qt.volume
    trace = L**4 * max(
        2 * vol(3 * d - 4 + F(1, L), h),
        vol(e, h) + vol(e + a, h + w - 8),
        2 * vol(e + F(a, 2), h + F(w - 8, 2)),
    )
    assert trace < hankel and st.split(d, w, 2) < hankel
    print("adjusted ladder, Hankel, trace", adjusted_degree, ceil(hankel), ceil(trace))
    W = 974800
    st.uniform((M, W, HEIGHT, 165000, 4822000), (d, w, 2), A, U, slope=(7, 10))
    return gr.charge(d, w, HEIGHT, W) + hankel


def schedule():
    assert (N, K, D, L) == (2**30, 2**28, 2**28 - 1, K + 4)
    assert 20 * A <= 9 * N and 2 * D - A - 8 - 7500000 == 55226702
    cells, report = tq.initial_stages(
        A, STAGES, test=ordinary, final_cells=prior.SPECIAL, ell=ELL, primary=st.PRIMARY
    )
    limits = report["limits"][:3]
    assert limits == [(142, 79, 14), (67, 23, 5), (47, 16, 4)]
    assert (
        len(cells) == 646 and len(prior.SPECIAL) == 47 and prior.SPECIAL <= set(cells)
    )
    _, W, v, _, _ = st.PRIMARY
    print("primary margin", report["primary"]["margin"])
    print("weakest tests", *[test["weakest"] for test in report["auxiliary"]])
    dm, wm, qm = map(max, zip(*cells, strict=True))
    assert (dm, wm, qm) == (47, 15, 3) and tq.pc.guards(
        v, W, ELL, dm, range(wm + 1)
    ) == 87388
    assert st.lead.A <= A
    st.lead.verify()
    prior.moment_checks()
    m = tq.EARLY[0]
    assert tq.EARLY[3] <= m
    z, p, u, r = tq.counts(tq.EARLY)
    assert m * A * z - D * p + u - N * r > 4 * m * z
    st.uniform(
        (M, 974800, HEIGHT, 139000, LATE[4]), (18, 12, 3), A, 7500000, slope=(5, 7)
    )
    return cells, limits


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for certificate verification")
    cells, limits = schedule()
    totals = []
    with patch.multiple(
        prior, A=A, GAMMA=GAMMA, HEIGHT=HEIGHT, V=V, LATE=LATE, GROUPS=GROUPS
    ):
        for w, q in GROUPS:
            prior.weighted(w, q)
        for cell in cells:
            d, w, q = cell
            outside = qt.prior(
                d, w, limits, STAGES[:3], A, last=q, ell=ELL, primary=st.PRIMARY
            )
            if cell not in prior.SPECIAL:
                cost = tq.partition(*cell)
            elif cell in prior.LINEAR:
                cost = prior.linear(d, w)
            else:
                if cell in prior.TRACE:
                    single = adjusted() if (d, w) == (17, 12) else prior.quadratic(d, w)
                elif cell in prior.LEADING:
                    single = st.lead.charge(d)
                else:
                    assert cell in prior.STOPPED
                    single = prior.stopped(*cell)
                cost = max(single, st.split(*cell))
            price = ceil(outside + cost)
            if cell == (17, 12, 2):
                assert price == 131525278342386613401909140433530708895
            totals.append((price, cell))
    price, worst = max(totals)
    assert (
        worst == (22, 12, 2)
        and price == 153922807023161775188950632587101838071 < tq.BUDGET
    )
    print(
        "agreements, safe, first failure floor, slack",
        A,
        N - A,
        N - A + 1,
        tq.BUDGET - price,
    )


if __name__ == "__main__":
    verify()
