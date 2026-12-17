"""Eighth-rate proper cuts and population. See stopped-eighth.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: stopped_eighth.py")


from fractions import Fraction as F
from functools import cache
from math import ceil
from types import SimpleNamespace

if __package__:
    from . import strict_graph as sg
    from . import triangular_count as tc
    from .triangular_profiles import dimensions
else:
    import strict_graph as sg
    import triangular_count as tc
    from triangular_profiles import dimensions

dc, pc, graph = sg.dc, sg.pc, sg.graph
N, K, D, ELL = dc.N, dc.k, dc.D, dc.ell
A = 310688799
PRIMARY = (2420, 2904, 5568, 460)
EARLY = (1500, 1800, 3480, 285)
MIDDLE = (140000, 168773, 324800, 26372, 145569)
M, V = 8000000, 18560000
# W, c, optional positive cap, stopping index, excess limit, variance * 10^7, penalty / 10^6
PROFILES = {
    (34, 17, 3): (9750000, 1484000, 8320000, 121000, 115000000, 140, 330),
    (28, 18, 3): (9520000, 1480000, None, 152000, 206000000, 239, 345),
    (29, 18, 3): (9500000, 1479000, None, 131000, 78000000, 90, 310),
    (13, 20, 4): (9640000, 1504000, None, 136000, 80000000, 85, 510),
}
step, i, j, a, r, u = (tc.LinearForm(e + (0,)) for e in tc.I)
length = i + j + a + r
weight = length + j + 2 * a + 3 * r


def tilt(w, x):
    return ((0, 1, x),) if x < w else ()


@cache
def rank(m, w, v, c, x):
    if m <= 0:
        return 0
    # Larger total degrees have at least m ordinate factors already.
    if v >= m + min(x, w):
        board = (m, w, m + w, c)
        if x >= w:
            return dc.old.inputs(board)[3]
        if c <= x and w <= 2 * x:
            return dc.count_clip(board, x)[3]
    return tc.rank(m, w, v, c, tilt(w, x))[2]


@cache
def inputs(board):
    m, w, v, c, x = board
    jets, moment, weights = dimensions(SimpleNamespace(v=v, W=w, c=c), tilt(w, x))
    tuples = tc.count(
        [(0, 0), (0, w), (0, w), (0, w), (0, c), (0, 0)], [weight - w, length - x]
    )
    rho = rank(m, w, v, c, x)
    assert rho == tc.rank(m, w, v, c, tilt(w, x))[2]
    return jets, moment, weights, rho, tuples


def surplus(board, cutoff):
    _, w, v, _, _ = board
    jets, moment, weights, rho, tuples = inputs(board)
    first = (cutoff + w) // D + 1
    assert first > w
    refund = tuples * max(0, v - first + 1) * (D * (first + v) - 2 * (cutoff + w)) // 2
    return cutoff * jets - D * moment + weights - N * rho + refund


def loss(board, cell, mu, cutoff, gamma, excess=0, stop=None):
    """Sum the integral bound directly by two six-dimensional cone counts per moment."""
    _, W, v, c, x = board
    d, w, q = cell
    end = min(v // d, W // w, c // q)
    if mu:
        end = min(end, x // mu)
    if stop is not None:
        assert 0 < stop <= end
        end = stop
    cuts = [weight + w * step - W, r + q * step - c, length + mu * step - x]
    slope = d * D + gamma + excess
    assert cutoff + W >= D * W
    split = min(end, (cutoff + W - D * W) // (slope - D * w)) if slope > D * w else end
    numerator = 0
    for lo, hi, b, s in ((1, split, cutoff + W, slope), (split + 1, end, D * W, D * w)):
        if lo > hi:
            continue
        box = [(lo, hi), (0, W), (0, W), (0, W), (0, c), (1, max(end, W))]
        z, y, h = (
            tc.count(box, cuts + [u - term], k=100003) for term in (1, step, length)
        )
        numerator += (2 * (D + b) + gamma) * z - 2 * s * y - 2 * D * h
    return F(gamma * numerator, 2 * D)


def complete(cell, agreements=A):
    """Weighted and large-excess alternatives on a shared clipped support."""
    excess, variance_units, _ = PROFILES[cell][-3:]
    variance = F(variance_units, 10**7)
    board = (M, 9644160, (M - 1) * agreements // D, 1506960, 8318240)
    jets, _, _, _, tuples = inputs(board)
    scale = round(F(jets, tuples))
    gamma = agreements - D + 4
    assert 0 < scale * agreements < M * N and board[2] <= V
    cutoff = (M - 1) * agreements + int(N * scale * variance)
    assert D * board[2] <= min(cutoff, M * agreements) and cutoff + board[1] < dc.budget
    penalty = tuples * (F(N, 8) + N * scale**2 * variance / 2)
    mu = (cell[1] + 3) // 4
    weighted = surplus(board, cutoff) - penalty - loss(board, cell, mu, cutoff, gamma)
    large = surplus(board, M * agreements) - loss(
        board, cell, mu, M * agreements, gamma, excess
    )
    print(
        "full",
        agreements,
        cell,
        scale,
        weighted // (M * jets),
        large // (M * jets),
        flush=True,
    )
    if cell == (34, 17, 3):
        print("weighted normalized", weighted / (M * jets), flush=True)
    return weighted, large


def stopped(cell, mu):
    W, c, x, stop, excess, variance_units, penalty_units = PROFILES[cell]
    d, w, q = cell
    board = (M, W, V, c, x or W)
    gamma = A - D + 4
    s, H = F(A, N), F(d * D - w + gamma, A)
    variance, penalty = F(variance_units, 10**7), penalty_units * 10**6
    scale = M * inputs(board)[0]
    initial = surplus(board, M * A)
    w1, v1, c1, x1 = W - stop * w, V - stop * d, c - stop * q, board[4] - stop * mu
    assert W <= 9750000 and min(w1, v1, c1, x1) > 0

    def balance(e):
        cap = M * A + W - stop * (d * D + gamma + e)
        assert cap > 0
        board1 = SimpleNamespace(v=min(v1, cap // D), W=w1, c=c1)
        z, p, _ = dimensions(board1, tilt(w1, x1))
        terminal = cap * z - D * p
        return (
            initial - terminal - loss(board, cell, mu, M * A, gamma, e, stop)
        ) / scale

    @cache
    def local(g):
        value = rank(M - stop * g, w1, v1, c1, x1)
        if mu == 15 and g in (15, 16):
            assert value == tc.rank(M - stop * g, w1, v1, c1, tilt(w1, x1))[2]
        return F(N * value, scale)

    start = H // 1
    free = balance(0)
    chord = N * (balance(excess) - free) / excess
    # Balance the penalties at the two integers bracketing H, then check every order.
    ideal = (local(start) - local(start + 1)) / s
    lam = round(ideal)
    for _ in range(6):
        lam = round(ideal + lam**2 * (2 * start + 1 - 2 * H) / (4 * penalty * s))
    lam = min(lam, chord // 1)
    assert 0 <= lam <= chord

    def cost(g):
        b = lam * (g - H)
        hit = min(1, max(0, s - b / (2 * penalty)))
        return free + b * hit + penalty * ((hit - s) ** 2 - variance)

    # Each adjacent secant is a lower bound at every *integer* order.
    tail = (M + stop - 1) // stop
    corrections = [cost(g) for g in range(tail + 1)]
    lower = corrections.copy()
    g = start
    while min(lower) <= 0:
        assert g < tail
        base = g if g <= start else g - 1
        left = local(base)
        slope = local(base + 1) - left
        for h, price in enumerate(corrections):
            lower[h] = max(lower[h], price + left + (h - base) * slope)
        assert lower[g] > 0, (cell, mu, g, lower[g])
        g = lower.index(min(lower))
    print("stopped", cell, mu, lam, min(lower) // 1, flush=True)
    return min(lower)


def special():
    for cell, profile in PROFILES.items():
        weighted, large = complete(cell)
        assert min(weighted, large) > 0
        w = cell[1]
        for mu in range((w + 3) // 4, w + 1) if profile[2] else (0,):
            margin = stopped(cell, mu)
            assert margin > 0
    previous, _ = complete((34, 17, 3), A - 1)
    assert previous < 0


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
    tests = [(6, 22, 1), (8, 20, 5)]
    replacements = {(34, 17, 3): (35, 17, 3), (13, 20, 4): (14, 20, 4)}
    for q, (start, row) in enumerate(dc.BOUNDARIES, 1):
        for w, d in enumerate(row, start):
            cell = d, w, q
            tests.append(replacements.get(cell, cell))
    cutoff = MIDDLE[0] * A
    free = surplus(MIDDLE, cutoff)
    weakest = min(
        (free - loss(MIDDLE, t, (t[1] + 3) // 4, cutoff, A - D + 4), t) for t in tests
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
    assert len(cells) == 2566 and (dm, wm, qm) == (84, 21, 5)
    guards = pc.guards(v, W, ELL, dm, range(wm + 1))
    print("cells, guards", len(cells), guards, flush=True)
    assert guards == 161060
    return cells


def split(d, w, q):
    return max(
        graph.partition(i, b, h) + graph.partition(d - i, w - b, q - h)
        for h in range(1, q)
        for b in range(4 * h, w - 4 * (q - h) + 1)
        for i in range((b + 3) // 4, d - (w - b + 3) // 4 + 1)
    )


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
            terminal = split(*cell)
            aux = factor * pc.ci.second(4, max(d, w + 1), w + 1, d, w, V, 9750000)
            totals.append((ceil(prior(0, 0) + aux), (0, 0, 0)))
            print("split, deleted", cell, ceil(prior(d, w) + terminal), totals[-1][0])
        elif q == 5:
            terminal = 5 * d**5 * dc.old.L4**4
            assert d <= 7 and split(*cell) <= terminal
        else:
            terminal = graph.partition(*cell) if q else 0
        totals.append((ceil(prior(d, w) + terminal), cell))
    for q in range(6):
        print("maximum", q, max(pair for pair in totals if pair[1][2] == q))
    price, worst = max(totals)
    assert price < dc.budget and worst == (23, 19, 3)
    return dc.budget - price


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for certificate verification")
    assert (N, K, D, ELL) == (2**30, 2**27, 2**27 - 1, 26)
    assert 10000 < K < A <= N <= 6 * A and 7 * (A - K) >= N and 0 < A - D < N // 4
    assert 7**3 + 7**2 + 7 - 3 <= 400 and (graph.M - graph.h) * 7 >= 7**4
    assert max(2 * PRIMARY[2], 2 * PRIMARY[1], 9750000, V) < K - 2600
    assert max(M * A + 9750000, 10 * K * V, ELL * (10 * V + 51 * 9750000)) < dc.budget
    assert 7**4 * 10**44 < 2**250
    cells = stages()
    special()
    slack = population(cells)
    print("agreements, safe, first failure floor, slack", A, N - A, N - A + 1, slack)
    return slack


if __name__ == "__main__":
    verify()
