"""Simultaneous orders and grade comparisons for priced-quarter.md. Run with assertions."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: priced_quarter.py")


from fractions import Fraction as F
from functools import cache
from math import ceil, prod
from types import SimpleNamespace
from unittest.mock import patch

if __package__:
    from . import base_point_quarter as bp
else:
    import base_point_quarter as bp
prior, st, tq, qt, gr = bp.prior, bp.st, bp.tq, bp.qt, bp.gr
N, K, D, L, M, ELL = bp.N, bp.K, bp.D, bp.L, bp.M, bp.ELL

PRIMARY = (2360, 2310, 4143, 410, 11422)
a = 474096500
gam = a - D + 4
v = 1766149
m = 12 * M
vv = 21193791
assert N == 2**30 and K == 2**28 and D == K - 1 and L == K + 4 and ELL == 29
assert m == 12000000 and 20 * a <= 9 * N
config = {
    (11, 2): (28, 29, 11600000, 1950000, 275000),
    (12, 1): (25, 26, 11700000, 2160000, 300000),
    (12, 2): (24, 25, 12000000, 2050000, 150000),
    (12, 3): (18, 23, 11500000, 1550000, 225000),
    (13, 1): (20, 21, 11700000, 2160000, 300000),
    (13, 2): (12, 20, 11600000, 1950000, 275000),
    (13, 3): (9, 18, 11500000, 1550000, 225000),
    (14, 1): (14, 15, 11700000, 2160000, 300000),
    (14, 2): (10, 14, 11600000, 1950000, 275000),
    (14, 3): (8, 13, 11500000, 1550000, 225000),
}
orders = {
    (11, 2): [(7721853789, 8392942424, 54611, 0, 928128)],
    (12, 1): [(6916547424, 7319200605, 48729, 0, 731595)],
    (12, 2): [
        (6648111969, 6748775264, 107492, 0, 1518738),
        (6748775264, 6849438559, 107634, 0, 1543598),
        (6849438559, 7050765150, 107347, 0, 1573671),
        (7050765150, 7453418331, 107930, 0, 1650966),
    ],
    (12, 3): [
        (5037499239, 5909914464, 74445, 23880, 856346),
        (5909914464, 6782329690, 69019, 8960, 922681),
    ],
    (13, 1): [
        (5574370149, 5675033444, 51865, 0, 615328),
        (5675033444, 5775696739, 50418, 0, 608866),
        (5775696739, 5977023330, 48485, 0, 600964),
    ],
    (13, 2): [
        (3426886509, 4064420712, 69702, 0, 550688),
        (4064420712, 4701954915, 65914, 0, 609397),
        (4701954915, 5020722016, 62245, 0, 638253),
        (5020722016, 5339489118, 60252, 0, 658329),
        (5339489118, 5658256220, 58683, 0, 680642),
        (5658256220, 5977023322, 56524, 0, 693605),
    ],
    (13, 3): [
        (2621580144, 4097975141, 78711, 0, 557800),
        (4097975141, 4836172639, 72219, 0, 680467),
        (4836172639, 5574370138, 68044, 0, 747078),
    ],
    (14, 1): [(3963757419, 4366410600, 50093, 0, 440082)],
    (14, 2): [(2890015599, 4366410596, 59495, 0, 455309)],
    (14, 3): [(2353144689, 4097975140, 70595, 0, 480299)],
}
limits = [(142, 79, 14), (67, 23, 5), (47, 16, 4)]
stages = [
    ((600, 585, 1060, 98, 2893), ((68, 4, 1), (6, 24, 1))),
    ((5000, 4874, 8831, 820, 24110), ((48, 4, 1), (5, 17, 1))),
    (
        (1000000, 980500, 1766149, 181000, 4822000),
        (
            (4, 16, 1),
            (31, 11, 1),
            (27, 12, 1),
            (22, 13, 1),
            (16, 14, 1),
            (12, 15, 1),
            (34, 10, 2),
            (30, 11, 2),
            (26, 12, 2),
            (21, 13, 2),
            (15, 14, 2),
            (9, 15, 2),
            (24, 12, 3),
            (19, 13, 3),
            (14, 14, 3),
            (8, 15, 3),
        ),
    ),
]


def full_loss(board, w, q, X):
    """Full chain, split where the positive-tuple length overtakes the width bound."""
    # X=dD+gamma+e; L_j+W_j+gamma-1 = m*a + W+gamma-1 - jX
    _, W, _V, c, _ = board
    end = min(W // w, c // q)
    Y = m * a + W + gam - 1
    k = min(end, (Y - D * W) // (X - D * w)) if X > D * w else end

    def block(r, dr, lo, hi, y, x):
        if lo > hi:
            return 0
        slope = -w - 4 * dr

        def summand(i, height):
            j = lo + i
            return (y + D * (1 - r) - (x + D * dr) * j) * prior.ev(
                height
            ) - D * prior.ev(height, 2)

        return tq.sum_positive(hi - lo, W + 1 - 4 * r + lo * slope, slope, summand)

    def run(lo, hi, y, x):
        return block(0, 0, lo, hi, y, x) - block(c + 1, -q, lo, hi, y, x)

    return F(gam * (run(1, k, Y, X) + run(k + 1, end, D * W, D * w)), D)


@cache
def dims(W, v, c):
    return prior.dimensions(SimpleNamespace(W=W, v=v, c=c))


def pos(W, c):
    return prior.ev(W + 1) - prior.ev(W + 1 - 4 * (c + 1))


@cache
def rank(t, W, V, c):
    return gr.tc.rank(t, W, V, c)[2] if t > 0 else 0


def check_job(key):
    """Upper bound the initial rank by a quadratic and the terminal rank from below by lines."""
    w, q = key
    lo, hi, W, c, J = config[key]
    board = m, W, vv, c, W
    assert lo <= hi and 0 < J <= min(vv // hi, W // w, c // q)
    z, p, u = dims(W, vv, c)
    T = m * z
    r = rank(m, W, vv, c)
    initial = m * a * z - D * p + u - N * r
    slope = rank(m + 1, W, vv, c) - r
    count = pos(W, c)
    assert 0 < c * 4 <= W <= 12200000 and c <= 2160000
    capW, capV, capC = W - J * w, vv - J * hi, c - J * q
    assert min(capC, capV, capW) > 0
    grid = list(range(56 * lo // 100 - 2, 57 * hi // 100 + 6))
    if key == (12, 2):
        grid += [0, 4, 8, 22, 25, 28, 31, 34, 37, 40]
    lines = []
    for g in grid:
        t = m - J * g
        v0 = rank(t, capW, capV, capC)
        lines.append((t, v0, rank(t + 1, capW, capV, capC) - v0))
    start = lo * D + gam
    margins = []
    for left, right, b, r3, I in orders[key]:
        assert (
            left == start
            and right > left
            and 0 <= r3 <= b
            and (r3 == 0 or key == (12, 3))
        )
        start = right

        def global_bound(x, I=I, b=b, r3=r3):
            extra = x - lo * D - gam
            cut = (m + I) * a - b * (x - w) + r3 * (2 * D - a - 8)
            top = cut + capW - J * (x - w)
            assert 0 <= extra and D * capW <= top and 0 < cut + W + gam < tq.BUDGET
            loss = prior.loss(board, (lo, w, q), cut, extra, J)
            z1, p1, _ = dims(capW, top // D, capC)
            return initial + (cut - m * a) * z - loss - top * z1 + D * p1

        free = min(global_bound(left), global_bound(right))

        def local(g, I=I, b=b, r3=r3):
            delta = I - b * g + r3 * (g >= 15)
            assert 0 < m + delta < tq.BUDGET
            tail = max([0] + [y + (m + delta - J * g - x) * s for x, y, s in lines])
            return tail - slope * delta - count * delta * (delta - 1) // 2

        worst, g = min((local(g), g) for g in range(hi + w + 1))
        floor = (free + N * worst) // T
        print("stopped", key, left, right, b, r3, m + I, g, floor, flush=True)
        assert floor > 0
        margins.append(floor)
    full = (initial - full_loss(board, w, q, start)) // T
    print("joint group", key, "full", full, "min stopped", min(margins), flush=True)
    assert full > 0


FRESH = {(d, w, q) for (w, q), (l, h, *_) in config.items() for d in range(l, h + 1)}
trace = prior.TRACE - FRESH
special = prior.LEADING | prior.LINEAR | trace | FRESH
assert len(trace) == 12 and sum(map(len, orders.values())) == 23
Us = {
    (17, 12): 20300000,
    (18, 12): 18800000,
    (19, 12): 17500000,
    (20, 12): 16000000,
    (23, 11): 18500000,
}


def ordinary(board, cells, a):
    if board != stages[2][0]:
        return tq.ordinary(board, cells, a)
    margins = []
    for cell in cells:
        _d, w, q = cell
        W, c = (
            (980000 if w == 11 else (0, 977000, 977000, 964000)[q]),
            (0, 180000, 164000, 137000)[q],
        )
        s = M, W, v, c, 4822000
        margin = st.uniform(s, cell, a)
        margins.append((margin // (M * qt.sq.data(s)[0]), cell))
    return {"weakest": min(margins)}


def start():
    """Check ordinary deletion tests and enumerate all residual caps."""
    final = (m, 12200000, vv, 2160000, 5 * vv)
    cells, rep = tq.initial_stages(
        a,
        [*stages, (final, tuple(special))],
        test=ordinary,
        final_cells=special,
        primary=PRIMARY,
        ell=ELL,
    )
    print(
        "limits",
        rep["limits"],
        "primary",
        rep["primary"]["margin"],
        "weakest",
        [r["weakest"] for r in rep["auxiliary"]],
    )
    assert rep["limits"][:3] == limits
    assert special <= set(cells)
    dm, wm, qm = map(max, zip(*cells))
    guards = tq.pc.guards(PRIMARY[2], PRIMARY[1], ELL, dm, range(wm + 1))
    assert guards == 87388
    print(
        "cells",
        len(cells),
        "special",
        len(special),
        "new",
        len(FRESH),
        "caps",
        dm,
        wm,
        qm,
        "guards",
        guards,
    )
    assert st.lead.A <= a
    st.lead.verify()
    prior.moment_checks()
    me = stages[0][0][0]
    z, p, u, r = tq.counts(stages[0][0])
    assert stages[0][0][3] <= me and me * a * z - D * p + u - N * r > 4 * me * z
    return cells


def adjusted(d, w):
    """Apply the quadratic base-point subtraction at the indicated saving."""
    U = Us[d, w]
    assert d > w
    directions = (
        (d, w),
        (d - 1, w - 4),
        (d, w + 1),
        (d - 1, w - 3),
        (2 * d - 2, 2 * w - 6),
    )
    base = (
        prod(y for _, y in directions)
        * (sum(F(x, y) for x, y in directions) - F(25, 12))
        / 24
    )
    assert base == tq.finite.base(d, w)
    full = tq.old.ladder.ladder(d, w, 2)
    eta = F(999, 1000)
    assert K - 4 >= eta * L and U < a - D
    for j in (2, 3, 4):
        h = min(j, 3) * U
        r = 2 * h
        lev = r * (r - 1 + j + 32)
        assert (
            lev - j * r >= eta * lev
            and 2 * r + 32 + j < K
            and lev < tq.BUDGET
            and lev <= (r - h) * (12 * U + 70)
        )
    for odd in range(1, 53, 2):
        for drop in range(3):
            beta = F(odd, 2) - drop
            for t in (32 - beta, 1 + beta, -beta):
                assert (
                    t.denominator == 2
                    and 2 * (abs(t) + 32 + 12 * U) < 32 * U + 200 < tq.BUDGET
                )
    hankel = (full - base * eta**4 / 6) * (12 * U + 70) * L**3
    h = w - 7
    e = d - 2 + (4 * d - 6) // 5 + F(1, L)
    vol = qt.volume
    tr = L**4 * max(
        2 * vol(3 * d - 4 + F(1, L), h),
        vol(e, h) + vol(e + d - 2, h + w - 8),
        2 * vol(e + F(d - 2, 2), h + F(w - 8, 2)),
    )
    W, c = (977300, 163150) if w == 11 else (974800, 165000)
    board = M, W, v, c, 4822000
    slope = (7, 10) if 7 * D <= 10 * (gam - U) else (2, 3)
    val = st.uniform(board, (d, w, 2), a, U, slope=slope)
    print(
        "adjusted",
        d,
        w,
        U,
        base,
        slope,
        val // (M * qt.sq.data(board)[0]),
        ceil(hankel),
        ceil(tr),
    )
    return gr.charge(d, w, v, W) + max(tr, hankel)


def population(cells):
    """Price every terminal triple including populations removed along the way."""
    rows = []
    for cell in cells:
        d, w, q = cell
        outside = qt.prior(d, w, limits, stages, a, last=q, ell=ELL, primary=PRIMARY)
        label = "ordinary"
        if cell not in special:
            cost = tq.partition(d, w, q)
        elif cell in prior.LINEAR:
            cost = (
                prior.linear(d, w)
                - gr.charge(d, w, tq.EARLY[2], tq.EARLY[1])
                + gr.charge(d, w, stages[0][0][2], stages[0][0][1])
            )
            label = "linear"
        else:
            if cell in FRESH:
                _, _, W, _c, _J = config[w, q]
                cost = gr.charge(d, w, vv, W) + (d - 3 if (w, q) == (12, 3) else 0)
                label = "joint"
            elif cell in trace:
                cost = adjusted(d, w) if (d, w) in Us else prior.quadratic(d, w)
                label = "trace"
            else:
                assert cell in prior.LEADING
                cost = st.lead.charge(d)
                label = "leading"
            if q >= 2:
                cost = max(cost, st.split(d, w, q))
        rows.append((ceil(outside + cost), cell, label))
    for label in sorted({r[2] for r in rows}):
        print("max", max(r for r in rows if r[2] == label))
    assert max(rows)[0] < tq.BUDGET
    print(
        "max",
        max(rows),
        "reserve",
        tq.BUDGET - max(rows)[0],
        "A",
        a,
        "safe",
        N - a,
        "first",
        N - a + 1,
    )


def cubic_bonus_check():
    """Remove the cubic increment at the same left endpoint with exact local ranks."""
    lo, hi, W, c, J = config[12, 3]
    x, _, b, bonus, intercept = orders[12, 3][0]
    assert x == lo * D + gam and lo == 18
    z, P, U = dims(W, vv, c)
    g = 11
    y = m + intercept - b * g
    local = rank(y - J * g, W - 12 * J, vv - hi * J, c - 3 * J) - rank(y, W, vv, c)
    for r, expected in [(0, -89693), (bonus, 2660)]:
        cut = (m + intercept) * a - b * (x - 12) + r * (2 * D - a - 8)
        cap = cut + W - J * x
        z1, p1, _ = dims(W - 12 * J, cap // D, c - 3 * J)
        loss = prior.loss((m, W, vv, c, W), (lo, 12, 3), cut, 0, J)
        floor = (cut * z - D * P + U - loss - cap * z1 + D * p1 + N * local) // (m * z)
        print("first cubic interval, contact, bonus, floor", g, r, floor)
        assert floor == expected


def certificate():
    cubic_bonus_check()
    for key in config:
        check_job(key)
    cells = start()
    assert len(cells) == 667 and len(special) == 68 and len(FRESH) == 46
    z, p, u, r = tq.counts(PRIMARY)
    m0 = PRIMARY[0]
    previous = (m0 * (a - 1) - (ELL - 1) * (gam - 1)) * (z - 1) - D * p + u - N * r
    print("primary at one less", previous)
    assert previous > 0
    population(cells)


def replay():
    if not __debug__:
        raise RuntimeError("Enable assertions for priced-quarter.md")
    with (
        patch.multiple(prior, A=a, GAMMA=gam, HEIGHT=v, V=vv),
        patch.object(st, "PRIMARY", PRIMARY),
    ):
        certificate()


if __name__ == "__main__":
    replay()
