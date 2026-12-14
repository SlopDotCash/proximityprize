"""Multiplicity 29 at quarter rate. See twenty-nine-quarter.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: twenty_nine_quarter.py")


from fractions import Fraction as F
from functools import cache
from math import ceil, factorial, prod
from types import SimpleNamespace

if __package__:
    from . import second_trace as st
    from .eighth_cuts import ev
    from .stopped_eighth import inputs, rank
    from .triangular_profiles import dimensions
else:
    import second_trace as st
    from eighth_cuts import ev
    from stopped_eighth import inputs, rank
    from triangular_profiles import dimensions

gr, tq, qt = st.gr, st.tq, st.qt
N, K, D, L = st.N, st.K, st.D, st.L
A, ELL, M = 474151500, 29, 10**6
GAMMA, HEIGHT = A - D + 4, M * A // D
V = 12 * M * A // D
LATE = (M, 974800, HEIGHT, 181000, 4822000)
TESTS = (
    (4, 16, 1),
    (31, 11, 1),
    (25, 12, 1),
    (20, 13, 1),
    (14, 14, 1),
    (12, 15, 1),
    (34, 10, 2),
    (28, 11, 2),
    (24, 12, 2),
    (19, 13, 2),
    (13, 14, 2),
    (9, 15, 2),
    (22, 12, 3),
    (17, 13, 3),
    (11, 14, 3),
    (8, 15, 3),
)
LINEAR = {
    (d, w, 1) for w, start in ((12, 22), (13, 17)) for d in range(start, start + 3)
}
TRACE = {
    (d, w, 2)
    for w, start, end in ((11, 23, 27), (12, 17, 23), (13, 12, 14))
    for d in range(start, end + 1)
}
LEADING = {(d, 12, 3) for d in range(14, 18)}
# First and last degree, variance in millionths, quadratic penalty in millions.
GROUPS = {
    (12, 3): (18, 21, 130, 150),
    (13, 2): (15, 18, 210, 200),
    (13, 3): (9, 16, 330, 200),
    (14, 2): (10, 12, 180, 200),
    (14, 3): (8, 10, 180, 200),
}
STOPPED = {
    (d, w, q) for (w, q), (lo, hi, _, _) in GROUPS.items() for d in range(lo, hi + 1)
}
# Slopes in thousands, one per consecutive quarter of the excess range.
SLOPES = {
    (18, 12, 3): (3726, 3649, 3511, 3401),
    (19, 12, 3): (3659, 3533, 3434, 3394),
    (20, 12, 3): (3529, 3443, 3415, 3388),
    (21, 12, 3): (3427, 3412, 3397, 3382),
    (15, 13, 2): (4330, 4165, 4094, 3967),
    (16, 13, 2): (4277, 4117, 4074, 3955),
    (17, 13, 2): (4111, 4082, 4054, 3942),
    (18, 13, 2): (4064, 4049, 3957, 3896),
    (9, 13, 3): (4645, 4435, 4143, 3968),
    (10, 13, 3): (4516, 4318, 4121, 3958),
    (11, 13, 3): (4457, 4279, 4100, 3947),
    (12, 13, 3): (4401, 4242, 4079, 3937),
    (13, 13, 3): (4269, 4119, 4059, 3927),
    (14, 13, 3): (4218, 4084, 4039, 3916),
    (15, 13, 3): (4082, 4050, 4020, 3906),
    (16, 13, 3): (4035, 4018, 3923, 3889),
    (8, 14, 3): (4321, 4203, 4149, 4028),
    (9, 14, 3): (4268, 4167, 4128, 4021),
    (10, 14, 3): (4156, 4131, 4108, 4014),
    (10, 14, 2): (4336, 4293, 4167, 4127),
    (11, 14, 2): (4283, 4172, 4146, 4120),
    (12, 14, 2): (4149, 4137, 4125, 4113),
}
SPECIAL = LINEAR | TRACE | LEADING | STOPPED
STAGES = (
    (tq.EARLY, ((68, 4, 1), (6, 24, 1))),
    (tq.MIDDLE, ((48, 4, 1), (5, 17, 1))),
    (LATE, TESTS),
    ((12 * M, 11600000, V, 1950000, 5 * V), tuple(sorted(SPECIAL))),
)


def ordinary(board, tests, a):
    if board != LATE:
        return tq.ordinary(board, tests, a)
    margins = []
    for cell in tests:
        support = (*board[:3], (0, 181000, 165000, 139000)[cell[2]], board[4])
        margins.append((st.uniform(support, cell, a), cell))
    return {"weakest": min(margins)}


def linear(d, w):
    e, g = d - 1, w - 3
    assert d >= w + 1
    mixed = tq.old.ladder.mixed
    base = mixed(e, g, [(d, w), (e, g - 1), (e, g), (d, w + 1), (e, g)])
    assert 2 * base == tq.finite.base(d, w)
    return (
        mixed(e, g, [(d, w)]) * K**4
        - base * (K - 3) ** 4 / 6
        + gr.charge(d, w, tq.EARLY[2], tq.EARLY[1])
    )


def quadratic(d, w):
    degree = tq.old.ladder.ladder(max(d, w), w, 2)
    saving = min(16600000, 10000 * int(F(152 * 10**36, 120000 * L**3) / degree))
    assert 8 * M < saving <= 16600000 < A - D and 12 * saving + 32 < K
    for j in (2, 3, 4):
        h = min(j, 3) * saving
        r = 2 * h
        assert r * (r - 1 + j + 32) <= (r - h) * (12 * saving + 70)
    hankel = degree * (12 * saving + 70) * L**3
    a, h = d - 2, w - 7
    e = a + (4 * d - 6) // 5 + F(1, L)
    vol = qt.volume
    split = vol(e, h) + vol(e + a, h + w - 8)
    if (d, w) == (23, 12):
        assert (e + a, h + w - 8) == (59 + F(1, L), 9)
        split -= 24 * 50 * F(3**3, 6 * 2 * 2 * 3)
    trace = L**4 * max(
        2 * vol(3 * d - 4 + F(1, L), h), split, 2 * vol(e + F(a, 2), h + F(w - 8, 2))
    )
    W, c = (
        (977300, 163150)
        if w == 11
        else (974800, 165000)
        if w == 12
        else (972830, 166310)
    )
    st.uniform((M, W, HEIGHT, c, 4822000), (d, w, 2), A, saving, slope=(7, 10))
    return gr.charge(d, w, HEIGHT, W) + max(trace, hankel)


def loss(board, cell, cutoff, excess=0, stop=None):
    """Affine upper bound on width loss by positive-tuple moments."""
    _, W, v, c, _ = board
    d, w, q = cell
    end = min(v // d, W // w, c // q)
    J = end if stop is None else stop
    assert 0 < J <= end

    def top(j):
        return cutoff + W + GAMMA - 1 - j * (D * d + GAMMA + excess)

    assert all(top(j) >= D * (W - j * w) for j in (1, J))

    def block(r, dr):
        def summand(i, height):
            j = i + 1
            return (top(j) + D * (1 - r - dr * j)) * ev(height) - D * ev(height, 2)

        slope = -w - 4 * dr
        return tq.sum_positive(J - 1, W + 1 - 4 * r + slope, slope, summand)

    return F(GAMMA * (block(0, 0) - block(c + 1, -q)), D)


def weighted(w, q):
    first, _, variance, _ = GROUPS[w, q]
    board = (M, 970830, HEIGHT, 138000 if q == 3 else 163000, 970830)
    z, p, u, r, count = inputs(board)
    scale = round(F(99 * z, 100 * count))
    assert 0 < scale * A < M * N
    var = F(variance, M)
    cutoff = (M - 1) * A + int(N * scale * var)
    penalty = count * N * (F(1, 8) + scale**2 * var / 2)
    margin = (
        cutoff * z - D * p + u - N * r - penalty - loss(board, (first, w, q), cutoff)
    )
    print("weighted", w, q, scale, margin // (M * z), flush=True)
    assert margin > 0


def stopped(d, w, q):
    _, _, variance, penalty = GROUPS[w, q]
    W, c, J = (
        (11500000, 1550000, 300000 if w == 12 else 275000)
        if q == 3
        else (11600000, 1950000, 300000)
    )
    m = 12 * M
    board = (m, W, V, c, W)
    z, p, u, r, _ = inputs(board)
    scale = m * z
    surplus = A * scale - D * p + u - N * r
    B = d * D - w + GAMMA
    v1, w1, c1 = V - d * J, W - w * J, c - q * J
    assert min(v1, w1, c1) > 0
    cell = d, w, q
    zero = loss(board, cell, m * A)
    slope = zero - loss(board, cell, m * A, 1)
    assert slope > 0
    E = (zero - surplus) // slope + 1
    assert E > 0 and surplus > loss(board, cell, m * A, E)

    @cache
    def balance(e):
        cap = m * A - J * (B + e) + w1
        assert cap > 0
        size, moment, _ = dimensions(SimpleNamespace(v=min(v1, cap // D), W=w1, c=c1))
        return (
            surplus - loss(board, cell, m * A, e, J) - cap * size + D * moment
        ) / scale

    s, H, k = F(A, N), F(B, A), penalty * M
    orders = range(d + w + 1)
    lower = [F(0)] * len(orders)

    def add_secant(g):
        left, right = (
            F(N * rank(m - J * i, w1, v1, c1, w1), scale) for i in (g, g + 1)
        )
        for i in orders:
            lower[i] = max(lower[i], left + (i - g) * (right - left))

    add_secant(H // 1)

    def interval(index):
        lo, hi = index * E // 4, (index + 1) * E // 4
        mid = H + F(lo + hi, 2 * A)

        def test(lam, mu):
            constant = min(balance(e) - F(lam * e, N) for e in (lo, hi)) + F(
                mu * (2 * D - A - 8 - 7500000), N
            )

            def cost(g):
                b = lam * (g - mid) - (mu if g >= 15 else 0)
                hit = min(1, max(0, s - b / (2 * k)))
                return (
                    lower[g]
                    + constant
                    + lam * s * (mid - H)
                    + b * hit
                    + k * ((hit - s) ** 2 - F(variance, M))
                )

            return min((cost(g), g) for g in orders)

        lam = SLOPES[cell][index] * 1000
        mu = M if w == 12 and d + index <= 19 else 500000 if w == 12 else 0
        for _ in orders:
            score, g = test(lam, mu)
            if score > 0:
                return score
            before = lower[g]
            add_secant(g)
            assert lower[g] > before, (cell, g, score)
        raise AssertionError(cell)

    print("stopped", cell, E, min(map(interval, range(4))) // 1, flush=True)
    charge = gr.charge(d, w, V, W)
    if w == 12:
        charge += gr.charge(d, w, HEIGHT, LATE[1]) + d - 3
    return charge


def moment_checks():
    """Include the undropped half order in the complementary invariant test."""
    ah = qt.ah
    ah.symbols(16600000, 27)
    assert ah.SHIFT == 32
    for odd in range(1, 53, 2):
        beta = F(odd, 2)
        x, y = 32 - beta, 33
        assert x > 0
        for z in (x, y - x, -beta):
            assert z.denominator == 2 and 2 * (abs(z) + 32 + 12 * 16600000) < tq.BUDGET
        for r in range(1, 8):
            seq = [ah.rising(x, i) / ah.rising(y, i) for i in range(2 * r - 1)]
            assert ah.determinant([seq[i : i + r] for i in range(r)]) == prod(
                factorial(i)
                * ah.rising(x, i)
                * ah.rising(y - x, i)
                / ah.rising(y, r + i - 1)
                for i in range(r)
            )
    print("182 additional moment checks passed")


def schedule():
    assert (N, K, D, L) == (2**30, 2**28, 2**28 - 1, K + 4)
    cells, report = tq.initial_stages(
        A, STAGES, test=ordinary, final_cells=SPECIAL, ell=ELL, primary=st.PRIMARY
    )
    limits = report["limits"][:3]
    assert limits == [(142, 79, 14), (67, 23, 5), (47, 16, 4)]
    assert len(cells) == 646 and len(SPECIAL) == 47 and SPECIAL <= set(cells)
    m, W, v, _, _ = st.PRIMARY
    primary = report["primary"]
    first = A - (primary["margin"] - 1) // ((m - ELL + 1) * (primary["jets"] - 1))
    assert first == 474097092 and m * first - (ELL - 1) * (first - D + 4) > D * v
    print("primary cutoff, margin, first", primary["cutoff"], primary["margin"], first)
    print("weakest tests", *[t["weakest"] for t in report["auxiliary"]])
    dm, wm, qm = map(max, zip(*cells, strict=True))
    assert (dm, wm, qm) == (47, 15, 3)
    assert tq.pc.guards(v, W, ELL, dm, range(wm + 1)) == 87388
    assert st.lead.A <= A
    st.lead.verify()
    moment_checks()
    m = tq.EARLY[0]
    assert tq.EARLY[3] <= m
    z, p, u, r = tq.counts(tq.EARLY)
    assert m * A * z - D * p + u - N * r > 4 * m * z
    st.uniform((*LATE[:3], 139000, LATE[4]), (18, 12, 3), A, 7500000, slope=(5, 7))
    return cells, limits


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for certificate verification")
    cells, limits = schedule()
    for w, q in GROUPS:
        weighted(w, q)
    totals = []
    for cell in cells:
        d, w, q = cell
        prior = qt.prior(
            d, w, limits, STAGES[:3], A, last=q, ell=ELL, primary=st.PRIMARY
        )
        if cell not in SPECIAL:
            cost = tq.partition(*cell)
        elif cell in LINEAR:
            cost = linear(d, w)
        else:
            if cell in TRACE:
                single = quadratic(d, w)
            elif cell in LEADING:
                single = st.lead.charge(d)
            else:
                assert cell in STOPPED
                single = stopped(*cell)
            cost = max(single, st.split(*cell))
        totals.append((ceil(prior + cost), cell, q + 3 * (cell in SPECIAL)))
    for label in range(7):
        print("maximum", label, max(row for row in totals if row[2] == label))
    price, worst, _ = max(totals)
    assert worst == (22, 12, 2) and price < tq.BUDGET
    print(
        "agreements, safe, first failure floor, slack",
        A,
        N - A,
        N - A + 1,
        tq.BUDGET - price,
    )


if __name__ == "__main__":
    verify()
