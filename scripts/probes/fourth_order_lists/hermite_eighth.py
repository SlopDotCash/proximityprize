"""Hermite eighth-rate certificate. See hermite-eighth.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: hermite_eighth.py")


from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil
from types import SimpleNamespace

if __package__:
    from . import refined_eighth as ref
else:
    import refined_eighth as ref


st, dc, pc, graph = ref.st, ref.dc, ref.pc, ref.graph
N, K, D, M, V = ref.N, ref.K, ref.D, ref.M, ref.V
EARLY, MIDDLE, PROFILES = ref.EARLY, ref.MIDDLE, ref.PROFILES
A = 310672158
G = A - D + 4
ELL = 31
PRIMARY = (2406, 2902, 5533, 454)


def stages():
    m, W, v, c = PRIMARY
    x = 2490
    assert c < x < W <= 2 * x and m + W <= v and 4 * c <= W
    assert (v // ELL, W // ELL, c // ELL) == (178, 93, 14)
    z, p, u, rho = dc.count_clip(PRIMARY, x)
    tilt = st.tilt(W, x)
    assert (z, p, u) == st.dimensions(SimpleNamespace(v=v, W=W, c=c), tilt)
    assert rho == st.tc.rank(m, W, v, c, tilt, k=100003)[2]
    total = D * p - u + N * rho
    cutoff = total // (z - 1) + 1
    assert z > 1 and D * v < cutoff == 743062429967 < 2**50
    assert ELL**3 <= 54 * (ELL - 3) ** 2 and 5 * (ELL - 1) == 6 * 25
    limit = m * A - 25 * G
    assert limit - cutoff - 4 * v == 3399174 and limit - cutoff - 4 * v < G
    assert z - total // limit == 2415812284
    print("primary", z, p, u, rho, total, cutoff, flush=True)
    dc.do_tests(EARLY, [(85, 4, 1), (7, 25, 1)], A)
    tests = [(6, 22, 1), (9, 20, 5)]
    rows = (
        (16, (73, 57, 46, 38, 32, 28)),
        (15, (65, 50, 39, 32, 27, 23, 13)),
        (14, (75, 55, 42, 36, 31, 25, 21)),
        (16, (41, 33, 28, 23, 15)),
    )
    for q, (w0, row) in enumerate(rows, 1):
        tests.extend((d, w, q) for w, d in enumerate(row, w0))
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
    assert len(PROFILES) == 9
    assert (
        pc.guards(v, W, ELL, dm, range(4, wm + 1)) + pc.guards(v, W, ELL, 0, [0]) // 2
        == 122592
    )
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

    def conditioned(d, w):
        # t and u are the actual initial and post-Early weights.
        checks = pc.guards(v, W, ELL, d, range(w, 90))
        prices = []
        for t in range(w, w0 + 1):
            x, y = v - ELL * d, W - ELL * min(t, 89)
            assert x >= y >= 4 * ELL
            outside = (
                pc.vol(4, x, y) * k2 + top(2 * x // ELL, 2 * y // ELL) + top(d0, t)
            )
            for u in range(w, min(t, 24) + 1):
                if 0 < t - u < 4 or 0 < u - w < 4:
                    continue
                prices.append(
                    outside
                    + deletion(d0 - d, t - u, EARLY)
                    + deletion(84 - d, u - w, MIDDLE)
                )
        assert (len(prices), checks) == ((348, 233548) if w == 17 else (207, 221200))
        assert max(prices) == prices[0] < prior(d, w)
        return max(prices)

    totals = []
    conservative = []
    for d, w, q in cells:
        cell = d, w, q
        if cell in PROFILES:
            terminal = st.split(*cell)
            aux = factor * pc.ci.second(4, max(d, w + 1), w + 1, d, w, V, 9900000)
            totals.append((ceil(prior(0, 0) + aux), (0, 0, 0)))
            conservative.append(totals[-1])
            print("split, deleted", cell, ceil(prior(d, w) + terminal), totals[-1][0])
        elif q == 5:
            terminal = 5 * d**5 * dc.old.L4**4
            assert d <= 8 and st.split(*cell) <= terminal
        else:
            terminal = graph.partition(*cell) if q else 0
        conservative.append((ceil(prior(d, w) + terminal), cell))
        cost = conditioned(d, w) if cell in {(33, 17, 3), (23, 19, 3)} else prior(d, w)
        totals.append((ceil(cost + terminal), cell))
    assert max(conservative) == (151900366529088705030743621170275108677, (33, 17, 3))
    for q in range(6):
        print("maximum", q, max(pair for pair in totals if pair[1][2] == q))
    price, worst = max(totals)
    assert price == 151619384321865149402462770534465543340 < dc.budget and worst == (
        23,
        19,
        3,
    )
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
    critical = mu == 15 and lo == 0
    C = 9659632 if critical else M + round(F((B + offset) * b, A))
    assert C > b + J
    prefix = (C * A - b * B) // D if critical else (M * A + W) // D
    if critical:
        assert prefix == 18513264
    board = (M, W, V, c, x or W)
    w1, v1, c1, x1 = W - J * w, V - J * d, c - J * q, board[4] - J * mu
    assert min(w1, v1, c1, x1, b) > 0 and W <= 9900000 and C < 2 * M
    assert (x and (w + 3) // 4 <= mu <= w) or (not x and mu == 0)
    z = st.inputs(board)[0]
    scale = M * z
    # Sum signed widths over a fixed prefix, discarding all later terms.
    z, p, u = st.dimensions(
        SimpleNamespace(v=min(V, prefix), W=W, c=c), st.tilt(W, board[4])
    )

    def base(e, delta=0):
        L = C * (A + delta) - b * (B + delta + e)
        cap = L + W - J * (d * D + G + delta + e)
        assert 0 < cap and D * W <= L + W < dc.budget
        z1, p1, _ = st.dimensions(
            SimpleNamespace(v=min(v1, cap // D), W=w1, c=c1), st.tilt(w1, x1)
        )
        # Layers where even weight zero has nonnegative width.
        assert cap >= w1
        z2, _, u2 = st.dimensions(
            SimpleNamespace(v=min(v1, (cap - w1) // D), W=w1, c=c1), st.tilt(w1, x1)
        )
        return (
            L * z
            - D * p
            + u
            - (cap * z1 - D * p1)
            + (w1 * z2 - u2)
            - st.loss(board, cell, mu, L, G + delta, e, J)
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
    if mu == 15 and lo == 0:
        assert C == 9659632 and J == 3000 and b == 108900
        adjacent = min(base(lo, -1), base(hi, -1))
        for g in (15, 16):
            assert adjacent + N * (end(g) - src(g)) < 0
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


def comparisons():
    margins = []
    slopes = (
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
    )
    short = {
        12: (8550000, 102466),
        13: (8500000, 102450),
        14: (8430000, 102428),
        15: (8308800, 108900),
        16: (8090000, 102312),
        17: (8050000, 102246),
    }
    cell = (34, 17, 3)
    full(cell, 251000000)
    for mu in sorted(range(5, 18), key=lambda i: abs(i - 15)):
        lo = 0
        if mu in short:
            lo = 20000000
            x, b = short[mu]
            params = (
                (9864024, 1479200, x, 3000)
                if mu == 15
                else (9856000, 1479000, x, 14000)
            )
            margins.append(stopped(cell, mu, params, b, 0, lo))
        margins.append(
            stopped(
                cell,
                mu,
                (9790000, 1484000, 8330000, 66000),
                slopes[mu - 5],
                lo,
                251000000,
            )
        )
    for cell, (params, b, E) in ref.SPECS.items():
        end = (E + 6) * 10**6
        full(cell, end)
        margins.append(stopped(cell, 0, params, b, 0, end))
    cell = (28, 18, 3)
    full(cell, 356000000)
    offset = 13 * A - (28 * D - 18 + G)
    for l, h, b, o in (
        (0, 110, 50400, offset),
        (110, 175, 49100, offset),
        (175, 356, 48945, 250000000),
    ):
        margins.append(
            stopped(
                cell, 0, (9520000, 1480000, None, 120000), b, l * 10**6, h * 10**6, o
            )
        )
    assert len(margins) == 29 and min(margins) == margins[0] > 0
    assert min(margins) == F(
        6641167731015161753933663245610388506849908257,
        247594157353580477716016445500500028416960000000,
    )
    print("minimum", min(margins), flush=True)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for certificate verification")
    assert (N, K, D, ELL) == (2**30, 2**27, 2**27 - 1, 31)
    assert 10000 < K < A <= N <= 6 * A and 7 * (A - K) >= N and 0 < A - D < N // 4
    assert 7**3 + 7**2 + 7 - 3 <= 400 and (graph.M - graph.h) * 7 >= 7**4
    assert max(2 * PRIMARY[2], 2 * PRIMARY[1], 9900000, V) < K - 2600
    assert (
        max(2 * M * A + 9900000, 10 * K * V, ELL * (10 * V + 51 * 9900000)) < dc.budget
    )
    assert 7**4 * 10**44 < 2**250
    cells = stages()
    slack = population(cells)
    comparisons()
    print("agreements, safe, first failure floor, slack", A, N - A, N - A + 1, slack)
    return slack


if __name__ == "__main__":
    verify()
