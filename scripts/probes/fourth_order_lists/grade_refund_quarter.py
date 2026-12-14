"""Quarter-rate stopped comparisons. See grade-refund-quarter.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: grade_refund_quarter.py")


from fractions import Fraction as F
from functools import cache
from math import ceil, prod
from types import SimpleNamespace

if __package__:
    from . import brion_bands
    from . import priced_quarter as bp
else:
    import brion_bands
    import priced_quarter as bp
prior, st, tq, qt, gr = bp.prior, bp.st, bp.tq, bp.qt, bp.gr
N, K, D, L, M, ELL = bp.N, bp.K, bp.D, bp.L, bp.M, bp.ELL

PRIMARY = (2365, 2325, 4146, 401, 11306)
a = 474080854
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
    (13, 1): (20, 21, 11550000, 2050000, 180000),
    (13, 2): (12, 21, 11550000, 1950000, 225000),
    (13, 3): (9, 19, 11500000, 1550000, 225000),
    (14, 1): (14, 15, 11700000, 2160000, 300000),
    (14, 2): (10, 15, 11600000, 1950000, 275000),
    (14, 3): (8, 13, 11500000, 1550000, 225000),
}
orders = {
    (11, 2): [(7721838143, 8460035636, 54622, 0, 932207)],
    (12, 1): [(6916531778, 7386293819, 48738, 0, 735200)],
    (12, 2): [
        (6703096323, 6907450127, 107622, 0, 1544873),
        (6907450127, 7111803932, 107401, 0, 1587996),
        (7111803932, 7520511542, 103032, 0, 1590015),
    ],
    (12, 3): [
        (5037483593, 5524022849, 75679, 25126, 839652),
        (5524022849, 6010562106, 73823, 23880, 894906),
        (6010562106, 6497101363, 69547, 10078, 916090),
        (6497101363, 6983640620, 66273, 0, 942251),
    ],
    (13, 1): [
        (5574354503, 5649851973, 92931, 0, 1100100),
        (5649851973, 5725349444, 92931, 0, 1114900),
        (5725349444, 5876344386, 90584, 0, 1108381),
        (5876344386, 6178334270, 90346, 0, 1148631),
    ],
    (13, 2): [
        (3426870863, 4097959493, 88105, 0, 699219),
        (4097959493, 4769048123, 82337, 0, 769996),
        (4769048123, 5104592438, 79748, 0, 830449),
        (5104592438, 5272364595, 77340, 0, 846429),
        (5272364595, 5440136753, 75836, 0, 856806),
        (5440136753, 5607908910, 75802, 0, 883247),
        (5607908910, 5691794989, 74368, 0, 886277),
        (5691794989, 5775681068, 72038, 0, 871256),
        (5775681068, 6111225383, 72017, 0, 902859),
    ],
    (13, 3): [
        (2621564498, 3393316422, 80831, 0, 512768),
        (3393316422, 4165068347, 76861, 0, 612705),
        (4165068347, 4936820271, 71734, 0, 688609),
        (4936820271, 5708572196, 67386, 0, 756567),
    ],
    (14, 1): [(3963741773, 4500612677, 50094, 0, 447194)],
    (14, 2): [(2889999953, 4433503802, 59319, 0, 458172)],
    (14, 3): [(2353129043, 4299286070, 70073, 0, 491639)],
}
limits = [(142, 80, 13), (67, 23, 5), (47, 16, 4)]
stages = [
    ((600, 585, 1060, 98, 2893), ((68, 4, 1), (6, 24, 1))),
    ((5150, 5020, 9096, 844, 24833), ((48, 4, 1), (5, 17, 1))),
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
            (22, 13, 2),
            (16, 14, 2),
            (9, 15, 2),
            (24, 12, 3),
            (20, 13, 3),
            (14, 14, 3),
            (8, 15, 3),
        ),
    ),
]
EXTRA = 55000000
QW = 12060000
pos = bp.pos


def width_loss(board, w, q, X, gamma, cutoff, stop=None):
    """For the full chain, split where the positive-tuple length overtakes the width bound."""
    # X=dD+gamma+e; L_j+W_j+gamma-1 = cutoff + W+gamma-1 - jX
    _, W, _V, c, _ = board
    end = min(W // w, c // q)
    Y = cutoff + W + gamma - 1
    assert Y >= D * W
    k = min(end, (Y - D * W) // (X - D * w)) if X > D * w else end

    if stop is not None:
        assert 0 < stop <= k
        assert all(Y - j * X >= D * (W - j * w) for j in (1, stop))
        end = k = stop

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

    return F(gamma * (run(1, k, Y, X) + run(k + 1, end, D * W, D * w)), D)


def check_job(key, spec, intervals, *, m=m, vv=vv, gam=gam, extra=0):
    """Use rank bounds except at contact twelve on selected weight-thirteen intervals."""
    w, q = key
    lo, hi, W, c, J = spec
    board = m, W, vv, c, W
    assert lo <= hi and 0 < J <= min(vv // hi, W // w, c // q)
    z, p, u = Z(W, vv, c, 0)
    T = m * z
    r = R(m, W, vv, c, 0)
    initial = m * a * z - D * p + u - N * r
    slope = R(m + 1, W, vv, c, 0) - r
    count = pos(W, c)
    assert 0 < c * 4 <= W <= 12200000 and c <= 2160000
    capW, capV, capC = W - J * w, vv - J * hi, c - J * q
    assert min(capC, capV, capW) > 0
    grid = list(range(56 * lo // 100 - 2, 57 * hi // 100 + 6))
    if key in ((12, 2), (13, 1)):
        grid += [0, 4, 8, 22, 25, 28, 31, 34, 37, 40]
    lines = []
    for g in grid:
        t = m - J * g
        v0 = R(t, capW, capV, capC, 0)
        lines.append((t, v0, R(t + 1, capW, capV, capC, 0) - v0))
    start = lo * D + gam + extra
    margins = []
    for left, right, b, r3, I in intervals:
        assert (
            left == start
            and right > left
            and 0 <= r3 <= b
            and (r3 == 0 or key == (12, 3))
        )
        start = right

        def global_bound(x, I=I, b=b, r3=r3):
            excess = x - lo * D - gam
            cut = (m + I) * a - b * (x - w) + r3 * (2 * D - a - 8)
            top = cut + capW - J * (x - w)
            assert 0 <= excess and D * capW <= top and 0 < cut + W + gam < tq.BUDGET
            loss = width_loss(board, w, q, x, gam, cut, J)
            z1, p1, _ = Z(capW, top // D, capC, 0)
            return initial + (cut - m * a) * z - loss - top * z1 + D * p1

        free = min(global_bound(left), global_bound(right))

        def local(g, I=I, b=b, r3=r3, right=right, free=free):
            delta = I - b * g + r3 * (g >= 15)
            assert 0 < m + delta < tq.BUDGET
            tail = max([0] + [y + (m + delta - J * g - x) * s for x, y, s in lines])
            bound = tail - slope * delta - count * delta * (delta - 1) // 2
            if key in ((13, 1), (13, 2)) and right < 21 * D + gam and g == 12:
                # X >= d*D + gam forces d <= 20 throughout this interval.
                # The global term already includes -N*R(m), so add R(m) back.
                y = m + delta
                source = R(y, W, vv, c, 0)
                terminal = R(y - J * g, capW, vv - 20 * J, capC, 0)
                value = terminal - source + r
                assert value >= bound
                print(
                    "contact twelve",
                    y,
                    y - J * g,
                    source,
                    terminal,
                    "old floor",
                    (free + N * bound) // T,
                )
                return value
            return bound

        worst, g = min((local(g), g) for g in range(hi + w + 1))
        floor = (free + N * worst) // T
        print("stopped", key, left, right, b, r3, m + I, g, floor, flush=True)
        assert floor > 0
        margins.append(floor)
    full = (initial - width_loss(board, w, q, start, gam, m * a)) // T
    print("joint group", key, "full", full, "min stopped", min(margins), flush=True)
    assert full > 0
    if key in ((13, 1), (13, 2)):
        assert min(margins) == (11 if q == 1 else 79)


FRESH = {(d, w, q) for (w, q), (l, h, *_) in config.items() for d in range(l, h + 1)}
trace = prior.TRACE - FRESH
special = prior.LEADING | prior.LINEAR | trace | FRESH
assert len(trace) == 12 and sum(map(len, orders.values())) == 29
Us = {
    (17, 12): 20100000,
    (18, 12): 18900000,
    (19, 12): 17500000,
    (20, 12): 16000000,
    (24, 11): 16600000,
    (23, 11): 19000000,
}


def start():
    """Check ordinary deletion tests and enumerate all residual caps."""
    final = (m, 12200000, vv, 2160000, 5 * vv)
    cells, rep = tq.initial_stages(
        a,
        [*stages, (final, tuple(special))],
        test=bp.ordinary,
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
    assert [row["weakest"][0] for row in rep["auxiliary"]] == [
        8843228686076100215,
        33474881937757145195364,
        1044,
    ]
    assert rep["primary"]["margin"] == 517617764507930301221
    assert special <= set(cells)
    dm, wm, qm = map(max, zip(*cells))
    guards = tq.pc.guards(PRIMARY[2], PRIMARY[1], ELL, dm, range(wm + 1))
    assert guards == 88008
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
    full = tq.old.ladder.ladder(d, w, 2)
    U = Us.get(
        (d, w), min(16600000, 10000 * int(F(152 * 10**36, 120000 * L**3) / full))
    )
    assert 8 * M < U <= 20100000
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
    hankel = (full - (base * eta**4 / 6 if (d, w) in Us else 0)) * (12 * U + 70) * L**3
    h = w - 7
    e = d - 2 + (4 * d - 6) // 5 + F(1, L)
    vol = qt.volume
    split = vol(e, h) + vol(e + d - 2, h + w - 8)
    if (d, w) == (23, 12):
        assert (e + d - 2, h + w - 8) == (59 + F(1, L), 9)
        split -= 24 * 50 * F(3**3, 6 * 2 * 2 * 3)
    tr = L**4 * max(
        2 * vol(3 * d - 4 + F(1, L), h),
        split,
        2 * vol(e + F(d - 2, 2), h + F(w - 8, 2)),
    )
    W, c = (977300, 163150) if w == 11 else (974800, 165000)
    board = M, W, v, c, 4822000
    slope = (7, 10) if 7 * D <= 10 * (gam - U) else (2, 3)
    if (d, w) == (17, 12):
        assert U == 20100000
        check_job(
            (12, 2),
            (17, 17, 975000, 165000, 20000),
            [(4748948138, 4950274727, 7131, 0, 72946)],
            m=M,
            vv=v,
            gam=gam - U,
        )
        return gr.charge(d, w, v, 975000) + max(tr, hankel)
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
                if cell == (24, 12, 2):
                    W = max(W, QW)
                cost = gr.charge(d, w, vv, W) + (d - 3 if (w, q) == (12, 3) else 0)
                label = "joint"
            elif cell in trace:
                cost = adjusted(d, w)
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
    assert max(rows)[0] == 154014021916025103658385825335619508633 < tq.BUDGET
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


@cache
def R(t, W, V, c, H):
    if t <= 0:
        return 0
    return gr.tc.rank(t, W, V, c, [(1, 4, H)] if H else [])[2]


@cache
def Z(W, V, c, H):
    return prior.dimensions(SimpleNamespace(W=W, v=V, c=c), [(1, 4, H)] if H else [])


def gain(W, c, H, J, mu, en=55000000, b=132000, o=6000, *, order=m, cap=vv):
    """Refund only the lost ordinate powers excluded by the actual grade of the product."""
    d, w, q = 24, 12, 2
    x = d * D + gam
    cut = (order + 14 * b + o) * a - b * (x + en - w)
    start = (cut + W + gam - 1) // D
    assert gam + en < D
    j, i, k, t, r, y = (gr.tc.LinearForm(e + (0,)) for e in gr.tc.I)
    f = start - 25 * j
    dx = i + k + t + r
    wt = dx + k + 2 * t + 3 * r
    box = [(1, J), (0, W), (0, W), (0, W), (0, c), (1, cap)]
    cuts = [wt + w * j - W, r + q * j - c, y - f + H - mu * j - 4 * dx, y - f + dx - 1]
    return gam * gr.tc.count(box, cuts, k=100003)


def graded(
    W=QW,
    c=2050000,
    J=100000,
    H=57864000,
    en=EXTRA,
    b=132000,
    o=6000,
):
    d, w, q = 24, 12, 2
    V = vv
    x = d * D + gam
    I = b * 14 + o
    assert 0 < en < D and W <= 12200000 and c <= 2160000 and 0 < 4 * c <= W
    capW, capV, capC = W - J * w, V - J * d, c - J * q
    assert min(capW, capC, capV) > 0 and H - 72 * J >= capV
    z, p, u = Z(W, V, c, H)
    board = m, W, V, c, H

    def globals_at(ex, mu):
        cut = (m + I) * a - b * (x + ex - w)
        top = cut + W - J * (x + ex)
        assert top // D >= capW and 0 < cut + W + gam < tq.BUDGET
        loss = width_loss(board, w, q, x + ex, gam, cut, J)
        z1, p1, _ = Z(capW, top // D, capC, H - J * mu)
        return cut * z - D * p + u - loss - top * z1 + D * p1

    def local(g, mu):
        y = m + I - b * g
        assert 0 < y - J * g <= y < tq.BUDGET
        return R(y - J * g, capW, capV, capC, H - J * mu) - R(y, W, V, c, H)

    def sweep(mu):
        free = min(globals_at(0, mu), globals_at(en, mu))
        free += gain(W, c, H, J, mu, en, b, o)
        scores = []
        for g in sorted(range(37), key=lambda g: abs(g - 14)):
            # A smaller terminal support gives a lower bound. Recompute with actual grade if needed.
            for up in [72, mu] if mu < 72 else [72]:
                sc = (free + N * local(g, up)) // (m * z)
                if sc > 0:
                    break
            scores.append((sc, g, up))
        print("tilted", mu, min(scores), flush=True)
        assert min(scores)[0] > 0
        return min(scores) + (mu,)

    return min(sweep(mu) for mu in (range(72, 23, -1)))


def band(h, W, V, c, H):
    assert V <= h + W and H >= V
    b, i, j, k, r, y = (gr.tc.LinearForm(e + (0,)) for e in gr.tc.I)
    t = b + i + j + k + r
    p = i + 2 * j + 3 * k + 4 * r
    box = [(0, V), (0, W), (0, W), (0, W), (0, c), (1, h + W)]
    cuts = [t - V, p - W, t + 4 * (t - b) - H]

    def s(v):
        return gr.tc.count(box, cuts + [y - v], k=100003)

    base = s(h + W - t - p) - s(W - p) + s(t - h - p)
    r0 = base + brion_bands.H(h, W, V, c, tilts=((1, 4, H),))
    assert r0 == R(h, W, V, c, H)
    print("band", h, W, V, c, H, r0)
    return r0


def control():
    W, c, H, J = QW, 2050000, 57864000, 100000
    d, w, q, g, mu = 24, 12, 2, 14, 65
    x = d * D + gam
    C, b = 13854000, 132000
    y = C - b * g
    X, V, l, B = W - J * w, vv - J * d, c - J * q, H - J * mu
    z, p, u = Z(W, vv, c, H)
    rank0 = band(y, W, vv, c, H)
    rank1 = band(y - J * g, X, V, l, B)
    mark = gain(W, c, H, J, mu)
    for e in [0, EXTRA]:
        cut = C * a - b * (x + e - w)
        top = cut + W - J * (x + e)
        z1, p1, _ = Z(X, top // D, l, B)
        free = (
            cut * z
            - D * p
            + u
            - top * z1
            + D * p1
            - width_loss((m, W, vv, c, H), w, q, x + e, gam, cut, J)
        )
        val = free + N * (rank1 - rank0)
        print(
            "endpoint",
            e,
            "grade",
            mu,
            "contact",
            g,
            "without refund",
            val // (m * z),
            "with refund",
            (val + mark) // (m * z),
        )
        assert (val // (m * z), (val + mark) // (m * z)) == (
            (-2134, 608) if e == 0 else (8801, 11543)
        )
    assert mark == 19279465964607119786794180746323621974991822
    print("refund", mark, "normalized", mark // (m * z))
    print("A gamma cutoff", a, gam, PRIMARY[0] * a - 28 * gam)
    print("stops", sum(map(len, orders.values())))


def direct():
    """Enumerate tiny refunds directly, including the case H-j*mu<5x."""
    for W, c, H, J in [(38, 8, 115, 2), (43, 9, 160, 3), (45, 10, 165, 2)]:
        for mu in [24, 48, 60, 65, 72]:
            f0 = (50 * a + W + gam - 1) // D
            expected = 0
            for j in range(1, J + 1):
                for r in range(c - 2 * j + 1):
                    for k in range((W - 12 * j - 4 * r) // 3 + 1):
                        for h in range((W - 12 * j - 4 * r - 3 * k) // 2 + 1):
                            for i in range(W - 12 * j - 4 * r - 3 * k - 2 * h + 1):
                                x = i + h + k + r
                                f = f0 - 25 * j
                                assert f >= x
                                expected += sum(
                                    t + 4 * x > H - j * mu for t in range(x, f + 1)
                                )
            actual = gain(W, c, H, J, mu, EXTRA, 0, 0, order=50, cap=90)
            assert actual == gam * expected
    print("15 direct refund checks passed")


def certificate():
    direct()
    control()
    assert stages[2][0] == bp.stages[2][0]
    cells = start()
    assert len(cells) == 670 and len(special) == 71 and len(FRESH) == 49
    z, p, u, r = tq.counts(PRIMARY)
    previous = (
        (PRIMARY[0] * (a - 1) - (ELL - 1) * (gam - 1)) * (z - 1) - D * p + u - N * r
    )
    assert previous == 517241815302176253935
    population(cells)
    for key, spec in config.items():
        check_job(key, spec, orders[key], extra=EXTRA if key == (12, 2) else 0)
    worst = graded()
    assert worst == (608, 14, 65, 65)
    print("minimum graded, agreements, safe, first failure", worst, a, N - a, N + 1 - a)


def replay():
    if not __debug__:
        raise RuntimeError("Enable assertions for grade-refund-quarter.md")
    try:
        certificate()
    finally:
        R.cache_clear()
        Z.cache_clear()


if __name__ == "__main__":
    replay()
