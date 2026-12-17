"""Sixteenth-rate graph certificate in graph-sixteenth.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: graph_sixteenth.py")


from fractions import Fraction as F
from functools import cache
from itertools import pairwise, product
from math import ceil, factorial
from types import SimpleNamespace

if __package__:
    from . import decreasing_cap as dc
    from . import finite_sixteenth as f
    from . import strict_graph as sg
    from .triangular_count import I, LinearForm, count
else:
    import decreasing_cap as dc
    import finite_sixteenth as f
    import strict_graph as sg
    from triangular_count import I, LinearForm, count

pc, cr = f.pc, f.cr
N, K, D, L3, ELL = f.N, f.K, f.D, f.L3, f.ELL
PRIMARY, EARLY, MIDDLE, LATE, CLIP = f.PRIMARY, f.EARLY, f.MIDDLE, f.LATE, f.CLIP
budget = pc.tc.BUDGET
A = 204309249
S = (700000000, 1023538971, 2131500000, 150120313, 870325554)
T = (52, 28, 4)
U = (58, 27, 4)


@cache
def surplus(s, a):
    m, W, v, c, x = s
    z, p, u, r = dc.count_clip(s[:4], x)
    i = (m * a + W) // D + 1
    assert i > W
    co = (
        dc.old.ev(W + 1)
        - dc.old.ev(W + 1 - 4 * (c + 1))
        - dc.countomit(W + 1, c + 1, x)[0]
    )
    refund = co * (v - i + 1) * (D * (i + v) - 2 * (m * a + W)) // 2 if v >= i else 0
    return m * a * z - D * p + u - N * r + refund


def early_phase(a):
    board, data = pc.low.auxiliary(EARLY, a, D)
    m, W, v, c = EARLY
    i = (m * a + W) // D + 1
    assert W < i <= v
    layer = board.count(v, W, c) - board.count(v - 1, W, c)
    free = data["surplus"] + layer * (v - i + 1) * (D * (i + v) - 2 * (m * a + W)) // 2
    tests = [
        pc.low.tangent.test(board, a, D, free, cut, "ordinary", a - D + 4)["margin"]
        for cut in ((169, 4, 1), (11, 44, 1))
    ]
    assert f.EARLY_CAPS == (168, 43) and min(tests) > 0
    print("early", data["rank"], min(tests))


def costs(a):
    _, W, v, _ = PRIMARY
    d0, w0 = v // ELL, W // ELL
    B = F(K * N, a)
    K2 = 4 * B**2 + 2 * B + 1
    fac = 4 * L3**3 + K2
    small = pc.vol(4, v, W) * K2

    @cache
    def top(V, T):
        assert 24 * V >= 25 * (T + 1)
        return (
            pc.vol(3, V, T + 1) + F(pc.phi288(V, T + 1, V, T, V, T), 288)
        ) * fac + pc.vol(2, V, T + 1) * K2

    @cache
    def delp(s, t, sup):
        assert min(s, t) >= 0
        if t < 4:
            return 0
        s = max(s, t + 1)
        return 4 * L3**3 * pc.ci.second(4, s, t + 1, s, t, sup[2], sup[1])

    stages = [(d0, w0, EARLY), (168, 43, MIDDLE), (139, 35, LATE)]

    @cache
    def outside(d, w):
        return (
            small,
            top(2 * v // ELL - 2 * d, 2 * W // ELL - 2 * w),
            top(d0, w0),
            *(delp(i - d, j - w, sup) for i, j, sup in stages),
        )

    return outside


def cone_check(s, a, t, mu, end):
    """Sum the integral numerator using quotient index as a lattice variable."""
    m, W, _, c, cap = s
    d, w, q = t
    g = a - D + 4
    j, i, b, y, r, u = (LinearForm(e + (0,)) for e in I)
    x = i + b + y + r
    cuts = [x + b + 2 * y + 3 * r + w * j - W, r + q * j - c, x + mu * j - cap]
    # The unclamped part has L_j >= D(W-wj).
    split = min(end, (m * a + W - D * W) // ((d - w) * D + g))
    assert 0 < split <= end
    numerator = 0
    for lo, hi, intercept, slope in (
        (1, split, m * a + W, d * D + g),
        (split + 1, end, D * W, D * w),
    ):
        if lo > hi:
            continue
        box = [(lo, hi), (0, W), (0, W), (0, W), (0, c), (1, W)]
        Z, J, X = (count(box, cuts + [u - y0], k=741) for y0 in (1, j, x))
        numerator += (2 * (D + intercept) + g) * Z - 2 * slope * J - 2 * D * X
    return numerator


def integral(s, a, t, mu, show=False):
    """Upper-bound loss by integration. Only T also gives a lower bound."""
    m, W, v, c, x = s
    d, w, q = t
    g = a - D + 4
    free = surplus(s, a)
    J = min(v // d, W // w, c // q, x // mu)

    def L(j):
        return m * a + W - j * (d * D + g)

    def tests(j):
        h, r, b = (W + 1 - w * j, c + 1 - q * j, x - mu * j)
        return [h - 4 * r, h - b - 1, h - b - 1 - 3 * r, L(j) - D * (h - 1)]

    cuts = {1, J + 1}
    for i, y in enumerate(tests(0)):
        l = tests(1)[i] - y
        if l:
            crossing = -y // l + 1 if l > 0 else (y - 1) // -l + 1
            if 1 < crossing <= J:
                cuts.add(crossing)

    def line(j):
        h, r, b = (W + 1 - w * j, c + 1 - q * j, x - mu * j)
        assert h > 0 and r > 0 and (2 * b >= h - 1)
        u = max(L(j), D * (h - 1))
        omit, moment = dc.countomit(h, r, b)
        Z = dc.old.ev(h) - dc.old.ev(h - 4 * r) - omit
        X = (
            dc.old.ev(h, 2)
            - dc.old.ev(h - 4 * r, 2)
            - r * dc.old.ev(h - 4 * r)
            - moment
        )
        return ((2 * (D + u) + g) * Z - 2 * D * X, Z)

    loss = zz = 0
    for x0, y in pairwise(sorted(cuts)):
        assert [h > 0 for h in tests(x0)] == [h > 0 for h in tests(y - 1)]
        line(x0)
        line(y - 1)
        for j in range(x0, min(x0 + 12, y)):
            n = (y - j - 1) // 12 + 1
            row = zip(*(line(j + 12 * i) for i in range(min(n, 7))), strict=True)
            num, count = (dc.series(list(u), n) if n >= 7 else sum(u) for u in row)
            loss += num
            zz += count
    low = free - F(g * loss, 2 * D)
    high = low + g * zz if t == T else None
    if s == S:
        assert loss == cone_check(s, a, t, mu, J)
    if t == T:
        for j in (1, J):
            assert D * (W - w * j) <= L(j) <= L(j) + g <= D * (v - d * j)
    if show:
        print(
            t,
            mu,
            s,
            a,
            "knots",
            sorted(cuts),
            "lower margin",
            low,
            "lower plus rounding allowance",
            high,
        )
    return low, high


def quartic_charge(d, w, q, x=18):
    """Check the three-cap graph and bound all proper splits."""
    assert q == 4 and (1300 - 600) * (d - 1) >= 4096
    E = (d - 1, w - 3, x)
    P = [(d - i, w - 4 * i, x - i) for i in range(q + 1)]
    R = (d, w + 1, x + 1)
    Z = (d, w + 2, x + 2)
    assert E[0] > E[1] > x and E[1] < 2 * x
    assert all((t >= z and 1 <= b <= z <= 2 * b for t, z, b in [*P[:q], R, Z, E]))
    assert x >= q and P[4][1] >= 0
    assert tuple((a + b for a, b in zip(P[2], Z, strict=True))) == tuple(
        2 * a for a in E
    )
    rows = [P[: i + 1] + [E] * (4 - i) for i in range(q)] + [
        [P[0], P[1], R, E, tuple(2 * a for a in E)]
    ]
    limit = 12 * 19 * E[1]

    def table(steps, marks):
        z = [1] + [0] * limit
        h = [0] * (limit + 1)
        for step, a in zip(steps, marks, strict=True):
            for i in range(step, limit + 1):
                z[i] += z[i - step]
                h[i] += h[i - step] + a * z[i - step]
        return (z, h)

    z, h = table((1, 2, 3, 4, 1), (1, 1, 1, 1, 0))
    y, u = table((1, 1, 2, 3, 1), (1, 0, 0, 0, 0))

    def ambient(d, w, x):
        assert d > w > x and w < 2 * x
        b = w - x - 1
        return (d + 1) * z[w] - h[w] - (d - x) * y[b] + u[b]

    for row in rows:
        for k in [13, 19]:
            delta = 0
            for flags in product(range(2), repeat=5):
                dirs = zip(*row, strict=True)
                v = [
                    12
                    * (k * a - sum((i * b for i, b in zip(flags, coord, strict=True))))
                    for a, coord in zip(E, dirs, strict=True)
                ]
                delta += (-1) ** sum(flags) * ambient(*v)
            assert delta == 12**5 * sg.mixed(row)
    T4 = sum((sg.mixed(r) / factorial(i) for i, r in enumerate(rows[:-1])))
    J = sg.mixed(rows[-1])
    bound = T4 * (K + 1300) ** 4 - J * (K + 600) ** 4 / 6

    split = max(
        F(f.scaled(i, j, b) + f.partitions(d - i, w - j, q - b), f.SCALE)
        for b in (1, 2)
        for j in range(4 * b, w - 4 * (q - b) + 1)
        for i in range((j + 3) // 4, d - (w - j + 3) // 4 + 1)
    )
    assert 0 < split < bound < 10**44
    print(
        "special",
        d,
        w,
        "mixed",
        *[str(sg.mixed(r)) for r in rows],
        "ladder",
        T4,
        "J",
        J,
        "graph",
        ceil(bound),
        "split",
        ceil(split),
    )
    return bound


def verify():
    a, final = A, S
    assert __debug__ and (N, K, D) == (2**30, 2**26, K - 1)

    assert (
        K > 10000
        and K < a < N
        and (6 * a >= N)
        and (10 * (a - K) >= N)
        and (8 * (a - K) >= N)
    )
    assert (
        0 < a - D < N // 4 and 8**3 + 8**2 + 8 - 3 <= 600 and (4096 * 10**44 < 2**250)
    )
    assert ELL**3 <= 54 * (ELL - 3) ** 2 and K + 1300 < budget
    m0, W0, v0, c0 = PRIMARY
    d0, w0, q0 = (v0 // ELL, W0 // ELL, c0 // ELL)
    assert (d0, w0, q0) == (396, 187, 27)
    minimum, first = pc.primary(PRIMARY, ELL, D)
    assert (
        minimum <= a and m0 * a - first["cutoff"] - (ELL - 1) * (a - D + 4) == 72000575
    )
    print(
        "primary",
        first,
        "minimum",
        minimum,
        "margin",
        m0 * a - first["cutoff"] - (ELL - 1) * (a - D + 4),
    )
    for m, W, v, c in (PRIMARY, EARLY, MIDDLE, LATE, final[:4]):
        if m == final[0]:
            assert 0 < m < W < v and max(v, W) < budget
        else:
            assert max(2 * v0, 2 * W0, v, W) < K - 2600
        assert (
            max(
                m * a + W,
                v + 2 * W + 1,
                ELL * (10 * v + 58 * W),
                10 * K * v,
                c,
                first["cutoff"] + 4,
            )
            < budget
        )
    early_phase(a)
    cells, middle = pc.auxiliary(MIDDLE, a, D, f.CAPS)
    dmax, wmax, qmax = map(max, zip(*cells, strict=True))
    assert (dmax, wmax, qmax) == (139, 35, 7)
    assert (
        dmax <= f.EARLY_CAPS[0] <= d0 and wmax <= f.EARLY_CAPS[1] <= w0 and (qmax <= q0)
    )
    print("middle", middle["rank"], middle["tests"], middle["weakest"])
    checks = pc.guards(v0, W0, ELL, dmax, range(wmax + 1))
    print("guards", checks)
    m, W, v, c = LATE
    assert D * v <= m * a and 0 < c <= W // 4 and (0 < CLIP < W)
    b = f.PositiveCap()
    z, p, u, r = f.clipped(b, (b.tilt,))
    assert (z, p, u, r) == dc.count_clip(LATE, CLIP)
    assert 0 <= r <= m * z and z == b.clipped_count(v, W, c, 0)
    free = m * a * z - D * p + u - N * r
    late = [(d + int((d, w, q) in [T, U]), w, q) for d, w, q in f.CUTS] + [(58, 27, 5)]
    tests = [
        (pc.low.tangent.test(b, a, D, free, t, "ordinary", a - D + 4)["margin"], t)
        for t in late
    ]
    assert min(tests)[0] > 0
    print("late", r, len(tests), min(tests))

    def above(t, k):
        return all((i >= j for i, j in zip(t, k, strict=True)))

    cells = [t for t in cells if not any(above(t, k) for k in late)]
    assert {t for t in cells if above(t, T) or above(t, U)} == {T, U}
    print("remaining", len(cells))
    m, W, v, c, x = final
    assert m + W <= v and c <= x < W <= 2 * x and (0 < 4 * c <= W)
    z, p, u, r = dc.count_clip(final[:4], x)
    assert 0 <= r <= m * z and 0 < p <= v * z and (0 < u <= W * z)
    assert (z, p, u, r) == f.clipped(SimpleNamespace(m=m, W=W, v=v, c=c), ((0, 1, x),))
    print("final counts", z, p, u, r, "surplus", surplus(final, a))
    for t in (T, U):
        lo, _ = integral(final, a, t, 19, True)
        assert lo > 0
        if t == T:
            assert integral(final, a - 1, t, 19, True)[1] < 0
            assert integral(final, a, t, 18, True)[1] < 0
    special = {t: quartic_charge(*t) for t in (T, U)}
    out = costs(a)
    results = []
    for t in (T, U):
        d, w, q = t
        lev = max((v + d - 2) // (d - 1), (W + w - 4) // (w - 3))
        assert v <= lev * (d - 1) and W <= lev * (w - 3) and (2 <= lev < K - 2600)
        degree = f.ladder.ladder(d, w, q)
        cut = degree * lev * L3**3
        assert 0 < cut < budget
        total = sum(out(0, 0)) + cut
        print(
            "irreducible high x", t, "level", lev, "degree", degree, "cost", ceil(total)
        )
        results.append((total, (0, 0, 0)))
    for t in cells:
        d, w, q = t

        term = (
            special[t]
            if t in special
            else F(f.partitions(d, w, q), f.SCALE)
            if q
            else 0
        )
        parts = (*out(d, w), term)
        assert min(parts) >= 0 and max(parts) < 10**44
        results.append((sum(parts), t))
        if t in special:
            print("special cost", t, ceil(sum(parts)))
    for j in range(qmax + 1):
        costmax, t = max(pair for pair in results if pair[1][2] == j)
        print("worst q", j, t, ceil(costmax))
    worst, t = max(results)
    assert (
        checks == 238396
        and len(cells) == 9496
        and len(late) == 26
        and middle["tests"] == 145
    )
    assert t == T and ceil(worst) == 153850762746693280867799171531362648418 <= budget
    print(
        "CERTIFIED",
        a,
        "first failure >=",
        N - a + 1,
        "gain",
        f.A - a,
        "max",
        t,
        ceil(worst),
        "slack",
        budget - ceil(worst),
    )


def direct_controls():
    """Sum the actual quotient widths by direct clipped counts at smaller m."""
    a = A
    checks = 0
    for m in (1000, 3500, 10000):
        s = tuple(round(F(z * m, S[0])) for z in S)
        _, W, v, c, x = s
        board = cr.Capped(m, W, v, c, (0, 1, x))
        assert dc.count_clip(s[:4], x) == cr.counts(board, (board.tilt,))
        g = a - D + 4
        for t in (T, U):
            d, w, q = t
            for mu in (18, 19):
                LHS = surplus(s, a)
                for j in range(1, min(v // d, W // w, c // q, x // mu) + 1):
                    board.tilt = (0, 1, x - mu * j)
                    L = m * a + W - j * (d * D + g)
                    if L + g <= 0:
                        break
                    lo = min(v - d * j, max(-1, L // D))
                    hi = min(v - d * j, (L + g - 1) // D)
                    z = board.clipped_count(lo, W - w * j, c - q * j, 0)
                    LHS -= g * z
                    for i in range(lo + 1, hi + 1):
                        nxt = board.clipped_count(i, W - w * j, c - q * j, 0)
                        LHS -= (L + g - D * i) * (nxt - z)
                        z = nxt
                low, high = integral(s, a, t, mu)
                assert low <= LHS and (t != T or LHS <= high)
                checks += 1
    print("direct checks", checks)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    direct_controls()
    verify()
