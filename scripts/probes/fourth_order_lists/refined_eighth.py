"""Eighth-rate proper cuts and population. See refined-eighth.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: refined_eighth.py")


from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil
from types import SimpleNamespace

if __package__:
    from . import stopped_eighth as st
else:
    import stopped_eighth as st


dc, pc, graph = st.dc, st.pc, st.graph
N, K, D, ELL = st.N, st.K, st.D, st.ELL
A = 310672580
G = A - D + 4
PRIMARY = (2420, 2905, 5568, 460)
EARLY = st.EARLY
MIDDLE = tuple(10 * x for x in st.MIDDLE)
M, V = st.M, st.V

SPECS = {
    (35, 17, 3): ((9600000, 1490000, None, 160000), 34200, 110),
    (29, 18, 3): ((9500000, 1479000, None, 131000), 44463, 215),
    (30, 18, 3): ((9600000, 1490000, None, 125000), 47536, 80),
    (24, 19, 3): ((9600000, 1490000, None, 125000), 50326, 80),
    (27, 18, 4): ((9600000, 1490000, None, 125000), 48023, 90),
    (13, 20, 4): ((9640000, 1504000, None, 136000), 49027, 255),
    (14, 20, 4): ((9600000, 1490000, None, 125000), 53199, 125),
}
PROFILES = set(SPECS) | {(28, 18, 3), (34, 17, 3)}


def stages():
    minimum, first = pc.primary(PRIMARY, ELL, D)
    assert minimum <= A and first["previous"] < 0
    assert dc.old.inputs(PRIMARY) == tuple(
        first[key] for key in ("jets", "moment", "weight_moment", "rank")
    )
    m, W, v, c = PRIMARY
    assert (v // ELL, W // ELL, c // ELL) == (214, 111, 17)
    margin = m * A - first["cutoff"] - (ELL - 1) * (A - D + 4)
    assert margin > 0 and ELL**3 <= 54 * (ELL - 3) ** 2
    print("primary", minimum, first["cutoff"], margin)
    dc.do_tests(EARLY, [(85, 4, 1), (7, 25, 1)], A)
    tests = [(6, 22, 1), (9, 20, 5)]
    for q, (start, row) in enumerate(dc.BOUNDARIES, 1):
        for w, d in enumerate(row, start):
            d += {
                (34, 17, 3): 2,
                (13, 20, 4): 2,
                (27, 18, 4): 1,
                (30, 18, 3): 1,
                (24, 19, 3): 1,
            }.get((d, w, q), 0)
            tests.append((d, w, q))
    cutoff = MIDDLE[0] * A
    free = st.surplus(MIDDLE, cutoff)
    weakest = min(
        (free - st.loss(MIDDLE, t, (t[1] + 3) // 4, cutoff, A - D + 4), t)
        for t in tests
    )
    print("middle", len(tests), weakest, flush=True)
    assert len(tests) == 27 and weakest[0] > 0

    def dominates(cell, test):
        return all(i >= b for i, b in zip(cell, test, strict=True))

    cells = [(0, 0, 0)] + [
        (d, w, q)
        for q in range(1, 7)
        for w in range(4 * q, 25)
        for d in range((w + 3) // 4, 85)
        if not any(dominates((d, w, q), test) for test in tests)
    ]
    assert {t for t in cells if any(dominates(t, p) for p in PROFILES)} == set(PROFILES)
    dm, wm, qm = map(max, zip(*cells, strict=True))
    assert len(cells) == 2573 and (dm, wm, qm) == (84, 21, 5)
    guards = pc.guards(v, W, ELL, dm, range(wm + 1))
    print("cells, guards", len(cells), guards, flush=True)
    assert guards == 161088
    return cells


def population(cells):
    _, W, v, _ = PRIMARY
    d0, w0 = v // ELL, W // ELL
    b = F(K * N, A)
    k2 = 1 + 2 * b + 4 * b * b
    factor = 4 * dc.L3**3

    @cache
    def top(d, w):
        assert 24 * d >= 25 * (w + 1)
        phi = F(pc.phi288(d, w + 1, d, w, d, w), 288)
        return (pc.vol(3, d, w + 1) + phi) * (factor + k2) + pc.vol(2, d, w + 1) * k2

    @cache
    def deletion(d, w, board):
        if w < 4:
            return 0
        return factor * pc.ci.second(
            4, max(d, w + 1), w + 1, max(d, w + 1), w, board[2], board[1]
        )

    fixed = pc.vol(4, v, W) * k2 + top(d0, w0)

    def prior(d, w):
        return (
            fixed
            + top(2 * v // ELL - 2 * d, 2 * W // ELL - 2 * w)
            + deletion(d0 - d, w0 - w, EARLY)
            + deletion(84 - d, 24 - w, MIDDLE)
        )

    totals = []
    for d, w, q in cells:
        cell = d, w, q
        if cell in PROFILES:
            terminal = st.split(*cell)
            aux = factor * pc.ci.second(4, max(d, w + 1), w + 1, d, w, V, 9900000)
            totals.append((ceil(prior(0, 0) + aux), (0, 0, 0)))
            print("split, deleted", cell, ceil(prior(d, w) + terminal), totals[-1][0])
        elif q == 5:
            terminal = 5 * d**5 * dc.old.L4**4
            assert d <= 8 and st.split(*cell) <= terminal
        else:
            terminal = graph.partition(*cell) if q else 0
        totals.append((ceil(prior(d, w) + terminal), cell))
    for q in range(6):
        print("maximum", q, max(pair for pair in totals if pair[1][2] == q))
    price, worst = max(totals)
    assert price < dc.budget and worst == (33, 17, 3)
    return dc.budget - price


def full(cell, E):
    board = (M, 9644160, (M - 1) * A // D, 1506960, 8318240)
    w = cell[1]
    margin = (
        st.surplus(board, M * A) - st.loss(board, cell, (w + 3) // 4, M * A, G, E)
    ) / (M * st.inputs(board)[0])
    assert board[2] <= V
    print("complete", cell, E, margin // 1, flush=True)
    assert margin > 0


def stopped(cell, mu, params, b, lo, hi, offset=0):
    d, w, q = cell
    W, c, x, J = params
    B = d * D - w + G
    C = M + round(F((B + offset) * b, A))
    board = (M, W, V, c, x or W)
    w1, v1, c1, x1 = W - J * w, V - J * d, c - J * q, board[4] - J * mu
    assert min(w1, v1, c1, x1, b) > 0 and W <= 9900000 and C < 2 * M
    assert (x and (w + 3) // 4 <= mu <= w) or (not x and mu == 0)
    z = st.inputs(board)[0]
    scale = M * z
    # Sum signed widths over a fixed prefix, discarding all later terms.
    z, p, u = st.dimensions(
        SimpleNamespace(v=min(V, (M * A + W) // D), W=W, c=c), st.tilt(W, board[4])
    )

    def base(e):
        L = C * A - b * (B + e)
        cap = L + W - J * (d * D + G + e)
        assert 0 < cap and D * W <= L + W < dc.budget
        z1, p1, _ = st.dimensions(
            SimpleNamespace(v=min(v1, cap // D), W=w1, c=c1), st.tilt(w1, x1)
        )
        return (
            L * z
            - D * p
            + u
            - (cap * z1 - D * p1)
            - st.loss(board, cell, mu, L, G, e, J)
        )

    F0, F1 = base(lo), base(hi)
    low = min(F0, F1)

    @cache
    def src(g):
        return st.rank(C - b * g, *board[1:])

    @cache
    def end(g):
        return st.rank(C - (b + J) * g, w1, v1, c1, x1)

    if mu and lo == 0 and hi == 20000000:
        for g in (15, 16):
            assert src(g) == st.tc.rank(C - b * g, W, V, c, st.tilt(W, x), k=100003)[2]
            assert (
                end(g)
                == st.tc.rank(C - (b + J) * g, w1, v1, c1, st.tilt(w1, x1), k=100003)[2]
            )
    h = (B + offset) // A

    def score(g):
        return low + N * (end(g) - src(g))

    # upper chords of the initial rank, lower integer secants of the terminal rank
    last = ceil(F(C, b))
    assert low > 0 and src(last) == end(last) == 0
    assert 0 < h < last
    points = {0, h - 1, h, h + 1, last}
    lines = {h - 1, h}
    while True:
        vals = [0] * (last + 1)
        for a in lines:
            rt = end(a)
            delta = end(a + 1) - rt
            vals = [max(v, rt + (g - a) * delta) for g, v in enumerate(vals)]
        margins = []
        for a, k in pairwise(sorted(points)):
            for g in range(a, k):
                ub = F(src(a) * (k - g) + src(k) * (g - a), k - a)
                margins.append(low + N * (vals[g] - ub))
        g = margins.index(min(margins))
        if min(margins) > 0:
            break
        assert g not in points or g not in lines
        assert score(g) > 0, (cell, mu, g, score(g) / scale)
        points.add(g)
        lines.add(g)
    print(
        "PASS",
        cell,
        mu,
        b,
        "all",
        last + 1,
        "minimum lower",
        min(min(margins), low) // scale,
        flush=True,
    )
    return min(min(margins), low) / scale


def others():
    assert len(PROFILES) == 9
    for cell, (params, b, E) in SPECS.items():
        full(cell, E * 10**6)
        stopped(cell, 0, params, b, 0, E * 10**6)


def c28():
    cell = (28, 18, 3)
    offset = 13 * A - (28 * D - 18 + G)
    full(cell, 350000000)
    starts = [0, 110000000, 175000000, 350000000]
    for (a, z), b, o in zip(
        pairwise(starts),
        [50400, 49100, 48945],
        [offset, offset, 250000000],
        strict=True,
    ):
        stopped(cell, 0, (9520000, 1480000, None, 120000), b, a, z, o)


def c34():
    cell = (34, 17, 3)
    full(cell, 245000000)
    for mu, b in sorted(
        zip(
            range(5, 18),
            [
                74113,
                74111,
                74105,
                74099,
                74090,
                74080,
                74065,
                74048,
                74027,
                74004,
                73978,
                73947,
                73910,
            ],
            strict=True,
        ),
        key=lambda t: abs(t[0] - 15),
    ):
        lo = 0
        if 13 <= mu <= 16:
            lo = 20000000
            params = (
                (9830000, 1485000, 8370000, 15000)
                if mu < 15
                else (9840000, 1485000, 8370000, 8000)
            )
            stopped(
                cell,
                mu,
                params,
                {13: 101728, 14: 101702, 15: 105822, 16: 105794}[mu],
                0,
                lo,
            )
        stopped(cell, mu, (9790000, 1484000, 8330000, 66000), b, lo, 245000000)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for certificate verification")
    assert (N, K, D, ELL) == (2**30, 2**27, 2**27 - 1, 26)
    assert 10000 < K < A <= N <= 6 * A and 7 * (A - K) >= N and 0 < A - D < N // 4
    assert 7**3 + 7**2 + 7 - 3 <= 400 and (graph.M - graph.h) * 7 >= 7**4
    assert max(2 * PRIMARY[2], 2 * PRIMARY[1], 9900000, V) < K - 2600
    assert (
        max(2 * M * A + 9900000, 10 * K * V, ELL * (10 * V + 51 * 9900000)) < dc.budget
    )
    assert 7**4 * 10**44 < 2**250
    cells = stages()
    c34()
    others()
    c28()
    slack = population(cells)
    print("agreements, safe, first failure floor, slack", A, N - A, N - A + 1, slack)
    return slack


if __name__ == "__main__":
    verify()
