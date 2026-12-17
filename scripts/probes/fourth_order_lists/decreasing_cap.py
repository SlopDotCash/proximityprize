"""Eighth-rate certificate with a decreasing cap on positive derivative slots."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: decreasing_cap.py")


from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil, comb, factorial, prod

if __package__:
    from . import clipped_rank as cr
    from . import eighth_cuts as old
    from . import finite_taylor_graph as graph
else:
    import clipped_rank as cr
    import eighth_cuts as old
    import finite_taylor_graph as graph

pc, k, N, D, budget = old.pc, old.k, old.N, old.D, old.budget
L3 = old.L3
ell = 26
PRIMARY = (2400, 2880, 5522, 456)
EARLY = (1200, 1440, 2784, 228)
MIDDLE = (120000, 144360, 278400, 22200)
LAST = (57800000, 69671831, 134096000, 10887613, 60298405)
A = 310710852
CUT = (28, 18, 3)
# First excluded total degrees at successive weights, starting at 16,15,14,16.
BOUNDARIES = (
    (16, (73, 57, 46, 38, 32, 28)),
    (15, (65, 50, 39, 32, 27, 23, 13)),
    (14, (75, 55, 42, 34, 30, 24, 21)),
    (16, (41, 33, 27, 23, 13)),
)


@cache
def count_clip(s, x):
    """Sum clipped Gaussian numerators, moments, signed base and Brion bands."""
    m, W, v, c = s
    assert c <= x and m + W <= v and W <= 2 * x and x < W

    def capa(lo, hi, inter, slope, code):
        # Only constant thresholds require the degree moment.
        assert slope in (-1, 0, 1) and (not slope or code == 1)
        R, M = old.sumcap(c, lo, min(hi, x), inter, slope, code)
        l = max(lo, x)
        if l >= hi:
            return R, M
        for shift, sign in ((0, 1), (c + 1, -1)):
            for off, ss, j in old.tq.shifts:
                u = inter - 4 * shift - off - j * (x - shift)
                if slope == 0:
                    a = (hi - l) * old.ev(u, code)
                    b = a * (l + hi - 1) // 2
                elif slope > 0:
                    a = old.prog(1, code, u - l)[0] - old.prog(1, code, u - hi)[0]
                    b = 0
                else:
                    a = (
                        old.prog(1, code, u + hi - 1)[0]
                        - old.prog(1, code, u + l - 1)[0]
                    )
                    b = 0
                R += a * sign * ss
                M += b * sign * ss
        return R, M

    z, p = capa(0, v + 1, W + 1, 0, 0)
    u = W * z - capa(0, v + 1, W + 1, 0, 1)[0]
    a, b = capa(0, m, W + 1, 0, 0)
    base = (
        m * a
        - b
        + capa(m, m + W, m + W + 1, 1, 1)[0]
        - capa(m, m + W, W + 1, 0, 1)[0]
        + capa(m, m + W, 1 - m, -1, 1)[0]
    )
    return z, p, u, base + old.br.H(*s, tilts=((0, 1, x),))


def countomit(h, r, x):
    # Parts > x: t=x+1+l, excess weight l+j+2a+3r' < h-x-1.
    def table(h):
        if h <= 0:
            return 0, 0
        return tuple(eval6(h, co) for co in TAB)

    h -= x + 1
    z, y = table(h)
    z2, y2 = table(h - 3 * r)
    return z - z2, (x + 1) * (z - z2) + y - y2


def eval6(h, co):
    t, j = divmod(h - 1, 6)
    return sum(a * comb(t, i) for i, a in enumerate(co[j]))


def make():
    a = old.tq.table(51, [1, 1, 2, 3], [])[0]
    b = [0] + old.increment(a, 1)[:-1]

    def dif(seq):
        for _ in range(6):
            yield seq[0]
            seq = [y - x for x, y in pairwise(seq)]
        assert not any(seq)

    return [[list(dif(seq[1 + i :: 6])) for i in range(6)] for seq in (a, b)]


TAB = make()


def testclip(s, a, mu):
    """Bracket surplus minus loss for the cubic with a cap drop of mu."""
    m, W, v, c, x = s
    d, w, q = CUT
    # h-x-1=W-x-(w-mu)j and h-x-1-3r=W-x-3*(c+1)-(w-3q-mu)j
    assert 0 <= mu <= 8 and 2 * x >= W and w >= 2 * mu and x - c >= (mu - q) * (c // q)
    knots = (
        (W - x - 1) // (w - mu) + 1,
        (W - x - 3 * (c + 1) - 1) // (w - 3 * q - mu) + 1,
    )

    def omit(h, r):
        return countomit(h, r, x - mu * ((W + 1 - h) // w))

    z, p, u, rho = count_clip(s[:4], x)
    i = (m * a + W) // D + 1
    assert W < i <= v
    co = old.ev(W + 1) - old.ev(W + 1 - 4 * (c + 1)) - omit(W + 1, c + 1)[0]
    refund = co * (v - i + 1) * (D * (i + v) - 2 * (m * a + W)) // 2
    surplus = m * a * z - D * p + u - N * rho + refund

    g = a - D + 4
    J = c // q

    def line(j):
        h = W + 1 - w * j
        r = c + 1 - q * j
        L = m * a + W - j * (d * D + g)
        assert h > 4 * r > 0 and D * (h - 1) <= L <= L + g <= D * (v - d * j)
        za, xa = omit(h, r)
        Z = old.ev(h) - old.ev(h - 4 * r) - za
        X = old.ev(h, 2) - old.ev(h - 4 * r, 2) - r * old.ev(h - 4 * r) - xa
        return g * ((2 * L + g + 2 * D) * Z - 2 * D * X), g * Z

    line(1)
    line(J)
    loss = err = 0
    split = [1] + sorted({x for x in knots if 1 < x <= J}) + [J + 1]
    for u, b in pairwise(split):
        for j in range(u, min(u + 12, b)):
            n = (b - j - 1) // 12 + 1
            rows = zip(*(line(j + 12 * i) for i in range(min(n, 7))))
            X, Y = (series(list(row), n) if n >= 7 else sum(row) for row in rows)
            loss += X
            err += Y
    lo = surplus - F(loss, 2 * D)
    return lo, lo + err


def series(vals, n):
    """Sum n terms of a polynomial sequence of degree at most five."""
    ans = 0
    for i in range(6):
        ans += vals[0] * comb(n, i + 1)
        vals = [y - x for x, y in pairwise(vals)]
    assert vals == [0]
    return ans


def direct(s, a):
    """Compare accelerated bounds with every quotient prefix at small orders."""
    m, W, v, c, x = s
    b = cr.Capped(m, W, v, c, (0, 1, x))
    z, p, u, r = cr.counts(b, (b.tilt,))
    assert count_clip(s[:4], x) == (z, p, u, r)
    i = (m * a + W) // D + 1
    co = b.clipped_count(v, W, c, 0) - b.clipped_count(v - 1, W, c, 0)
    surplus = (
        m * a * z
        - D * p
        + u
        - N * r
        + co * (v - i + 1) * (D * (i + v) - 2 * (m * a + W)) // 2
    )
    d, w, q = CUT
    g = a - D + 4
    for mu in (0, 5, 7):
        loss = 0
        for j in range(1, c // q + 1):
            b.tilt = (0, 1, x - mu * j)

            def count(t, j=j):
                return b.clipped_count(t, W - j * w, c - j * q, 0)

            L = m * a + W - j * (d * D + g)
            lo = L // D
            full = count(lo)
            loss += g * full
            for t in range(lo + 1, (L + g - 1) // D + 1):
                more = count(t)
                loss += (L + g - D * t) * (more - full)
                full = more
        l, h = testclip(s, a, mu)
        assert l <= surplus - loss <= h


def controls():
    a = A
    for m in [1100, 2200, 4100]:
        for x in (m * 85 // 100, m * 107 // 100):
            direct((m, 1204 * m // 1000, 232 * m // 100, 188 * m // 1000, x), a)
    print("18 direct controls passed", flush=True)
    assert testclip(LAST, a, 7)[0] > 0 > testclip(LAST, a - 1, 7)[1]
    print(
        "clipped support, Z,P,U,rank", LAST, count_clip(LAST[:4], LAST[4]), flush=True
    )
    print("zero removal upper", testclip(LAST, a, 0)[1], flush=True)

    assert testclip(LAST, a, 0)[1] < 0


def do_tests(s, tests, a):
    m, W, v, c = s
    b = old.tq.Board(*s)
    z, p, u, rho = old.inputs(s)
    assert z == b.count(v, W, c)
    i = (m * a + W) // D + 1
    assert W < i <= v
    co = z - b.count(v - 1, W, c)
    refund = co * (v - i + 1) * (D * (i + v) - 2 * (m * a + W)) // 2
    surplus = m * a * z - D * p + u - N * rho + refund

    def check(t):
        return pc.low.tangent.test(b, a, D, surplus, t, "ordinary", a - D + 4)["margin"]

    weakest = min((check(t), t) for t in tests)
    print("tests", s, len(tests), weakest)
    assert weakest[0] > 0


def analyze():
    a = A
    assert (
        __debug__
        and k > 10000
        and 6 * a >= N
        and 7 * (a - k) >= N
        and 0 < a - D < N // 4
    )
    assert (
        ell**3 <= 54 * (ell - 3) ** 2
        and 7**3 - 1 + 7**2 - 1 + 7 - 1 <= 400
        and (graph.M - graph.h) * 7 >= 7**4
    )
    m, W, v, c = PRIMARY
    d0, w0, q0 = v // ell, W // ell, c // ell
    minimum, first = pc.primary(PRIMARY, ell, D)
    assert minimum <= a and old.inputs(PRIMARY) == tuple(
        first[key] for key in ("jets", "moment", "weight_moment", "rank")
    )
    print(
        "primary",
        first,
        minimum,
        "margin",
        m * a - first["cutoff"] - (ell - 1) * (a - D + 4),
        flush=True,
    )
    for s in [PRIMARY, EARLY, MIDDLE, LAST]:
        assert max(2 * v, 2 * W, s[2], s[1]) < k - 2600
        assert (
            max(
                s[0] * a + s[1],
                s[2] + 2 * s[1] + 1,
                ell * (10 * s[2] + 51 * s[1]),
                10 * k * s[2],
                s[3],
                first["cutoff"] + 4,
            )
            < budget
        )
    de, we = 84, 24
    assert (d0, w0, q0) == (212, 110, 17)
    do_tests(EARLY, [(85, 4, 1), (7, 25, 1)], a)

    assert (
        minimum == 310689521
        and m * a - first["cutoff"] - (ell - 1) * (a - D + 4) == 50663404
    )
    tests = [(6, 22, 1), (5, 20, 5)]
    for q, (start, row) in enumerate(BOUNDARIES, 1):
        tests.extend((d, w, q) for w, d in enumerate(row, start))
    do_tests(MIDDLE, tests, a)

    def above(t, b):
        return all(x >= y for x, y in zip(t, b, strict=True))

    cells = [(0, 0, 0)]
    before = []
    for q in range(1, we // 4 + 1):
        for w in range(4 * q, we + 1):
            for d in range((w + 3) // 4, de + 1):
                t = d, w, q
                if any(above(t, b) for b in tests):
                    continue
                (before if above(t, CUT) else cells).append(t)
    assert before == [(28, 18, 3), (29, 18, 3)]
    low, high = testclip(LAST, a, 7)
    print("last", LAST, low, "previous upper", testclip(LAST, a - 1, 7)[1])
    assert 0 < low <= high
    dm, wm, qm = map(max, zip(*cells, strict=True))
    assert dm <= d0 and wm <= w0 - 4 and qm <= q0
    guards = pc.guards(v, W, ell, dm, range(wm + 1))
    print("caps", dm, wm, qm, "cells", len(cells), "guards", guards, flush=True)
    B = F(k * N, a)
    K2 = 4 * B**2 + 2 * B + 1
    C = 4 * L3**3 + K2

    @cache
    def top(x, y):
        assert 24 * x >= 25 * (y + 1)
        phi = pc.ci.second(4, x, y + 1, x, y, x, y)
        assert phi == F(pc.phi288(x, y + 1, x, y, x, y), 288)
        return (pc.vol(3, x, y + 1) + phi) * C + pc.vol(2, x, y + 1) * K2

    @cache
    def deletion(s, t, support):
        if t < 4:
            return 0
        s = max(s, t + 1)
        return 4 * L3**3 * pc.ci.second(4, s, t + 1, s, t, support[2], support[1])

    singular = top(d0, w0)
    surface = pc.vol(4, v, W) * K2

    def cost(d, w, q):
        off = top(2 * v // ell - 2 * d, 2 * W // ell - 2 * w)
        early = deletion(d0 - d, w0 - w, EARLY)
        mid = deletion(de - d, we - w, MIDDLE)
        late = deletion(29 - d, 18 - w, LAST) if d <= 28 and w <= 14 and q <= 2 else 0
        fin = graph.partition(d, w, q) if q else 0
        parts = (surface, off, singular, early, mid, late, fin)
        return sum(parts), (d, w, q), parts

    results = [cost(*t) for t in cells]

    # Separate degree in Y0 and ordinary total degree in Y1,...,Y4.
    # Mixed degree with arguments (d,b_i), padding with (d,6).
    def mix(d, bs):
        bs = bs + [6] * (5 - len(bs))
        return d * sum(prod(bs[:i] + bs[i + 1 :]) for i in range(5))

    for d, w, q in before:
        pay = sum(
            F(mix(d, [6 - i for i in range(j + 1)]), factorial(j)) for j in range(q)
        )
        assert pay == 14148 * d
        parts = (
            surface,
            top(2 * v // ell - 2 * d, 2 * W // ell - 2 * w),
            singular,
            deletion(d0 - d, w0 - w, EARLY),
            deletion(de - d, we - w, MIDDLE),
            0,
            pay * graph.M**4,
        )
        print("low x", d, w, q, pay, ceil(sum(parts)), flush=True)
        results.append((sum(parts), (d, w, q), parts))
    assert (
        max(ceil(z) for _, _, parts in results for z in parts) < 10**44
        and 7**4 * 10**44 < 2**250
    )
    for j in range(qm + 1):
        total, t, parts = max(r for r in results if r[1][2] == j)
        print(j, t, ceil(total), [ceil(z) for z in parts])
    worst, t, parts = max(results)
    print(
        "agreement,first,gain,worst,ceiling,slack",
        a,
        N + 1 - a,
        310731422 - a,
        t,
        ceil(worst),
        budget - ceil(worst),
    )

    assert len(cells) == 2557 and guards == 159548 and (dm, wm, qm) == (84, 21, 4)
    assert ceil(worst) == 152486489526409081045222835030309918675 <= budget and t == (
        23,
        19,
        3,
    )
    assert budget - ceil(worst) == 1608698095549575383599319496591605810


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    controls()
    analyze()
