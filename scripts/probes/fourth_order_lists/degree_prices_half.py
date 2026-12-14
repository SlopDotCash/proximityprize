"""Half-rate comparison with contact prices chosen by degree and excess."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: degree_prices_half.py")


from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import lcm
from unittest.mock import patch

if __package__:
    from . import simultaneous_half as s
else:
    import simultaneous_half as s

A = 723173039
D, N, h, p = s.D, s.N, s.h, s.p
MILL = 10**6
L = h.specs["linear"]
T = s.ten.SUPPORT
U = (5120000, 3714000, 6897106, 696800, 24188730)
V = (5120000, 3660000, 6897106, 680000, 24250000)
R = (5038710, 3748800, 6787142, 655032, 23782711)
R5 = (5036819, 3748800, 6777809, 662649, 23723253)
R7 = (5096320, 3748800, 6860368, 687466, 24043482)
# For weights eight and nine use every exact grade. Each row gives the
# upper excess in millions, price, intercept I and support.
PRICES = {
    (8, 16): ((1500, 28000, 5512000, L),),
    (8, 17): (
        (200, 29500, 5414835, R),
        (600, 29000, 5489750, L),
        (1000, 28000, 5512000, L),
    ),
    (8, 18): ((500, 27500, 5505000, L),),
    (9, 10): (
        (500, 30500, 5386875, V),
        (1000, 29500, 5385500, V),
        (1500, 28500, 5390750, V),
        (2000, 27500, 5395000, V),
    ),
    (9, 11): (
        (500, 29500, 5400250, V),
        (1000, 28500, 5397875, V),
        (1500, 27500, 5401875, V),
    ),
    (9, 12): ((500, 28500, 5412125, V), (1000, 27500, 5415625, V)),
    (9, 13): ((500, 27000, 5383250, V),),
}


def cached_counter():
    """Reuse cone data for the many local orders at the same normals.

    The clipping rule and the residue tables are those of triangular_count.
    Only the right sides vary across a family. Cache the clipping coefficients
    and clear the common denominator once per set of surviving vertices.
    """
    tc = h.tc
    box = frozenset(product(*(range(i, i + 2) for i in range(0, 12, 2))))

    @cache
    def tests(A, vs, j):
        rows = []
        for v in vs:
            det, inv = tc.inverse(tuple(A[i] for i in v))
            a = tuple(tc.dot(A[j], col) for col in zip(*inv))
            # In an exact tie the first nonzero coefficient must be negative.
            strict = next((x for x in a if x), -1) > 0
            rows.append((v, det, strict, *a))
        return rows

    @cache
    def clip(vs, keep, j):
        if not keep or keep == vs:
            return keep

        def ridges(vertices):
            return {v[:i] + v[i + 1 :] for v in vertices for i in range(6)}

        return keep | frozenset(v + (j,) for v in ridges(keep) & ridges(vs - keep))

    @cache
    def cones(A, vs, k):
        data = []
        den = 1
        for v in vs:
            rows = tuple(A[i] for i in v)
            det, inv = tc.inverse(rows)
            coeff, terms, d = tc.table(rows, k)
            den = lcm(den, d)
            data.append((v, det, inv, coeff, terms, d))
        return den, [(*rest, den // d) for *rest, d in data]

    def count(bounds, eqs, k=101):
        constraints = []
        for e, (lo, hi) in zip(tc.I, bounds, strict=True):
            if hi < lo:
                return 0
            constraints.extend(((tuple(-x for x in e), -lo), (e, hi)))
        constraints.extend((a[:6], -a[6]) for a in eqs)
        A, b = zip(*constraints)
        vs = box
        for j in range(12, len(A)):
            keep = frozenset(
                v
                for v, det, strict, x0, x1, x2, x3, x4, x5 in tests(A, vs, j)
                if det * b[j]
                >= strict
                + x0 * b[v[0]]
                + x1 * b[v[1]]
                + x2 * b[v[2]]
                + x3 * b[v[3]]
                + x4 * b[v[4]]
                + x5 * b[v[5]]
            )
            vs = clip(vs, keep, j)
            if not vs:
                return 0
        den, data = cones(A, vs, k)
        total = 0
        for v, det, inv, coeff, terms, mul in data:
            rhs = tuple(b[i] for i in v)
            rem = tuple(tc.dot(row, rhs) % det for row in inv) if det > 1 else (0,) * 6
            total += tc.shift(terms[rem], tc.dot(coeff, rhs))[6] * mul
        assert total >= 0 and total % den == 0
        return total // den

    return count


def band(sp, d, w, low, high, u, v, b, I, steps=125000):
    """Use a zero centre with baseline I to encode the actual site orders."""
    assert 3 * d <= low <= high <= 5 * d and steps > 0 and I > b + steps
    board = (I, *sp[1:])
    s.b.alternate(board, "linear")
    slope = Q(6 * (u * MILL + h.gamma) // D, 6)
    return s.joint(
        board, (d, w, 1, low), d, high, steps, b, 0, 0, u * MILL, v * MILL, slope
    )


def priced(steps=lambda w, d, u, g: 125000):
    """Check exact grades with step count indexed by weight, degree, start and grade."""
    checks = 0
    for (w, d), rows in PRICES.items():
        lo = 1000 if d == 16 else 0
        for hi, b, I, sp in rows:
            print("interval", w, d, lo, hi, b, I, flush=True)
            grades = range(3 * d, 3 * d + 2 * w + 1)
            results = [
                band(sp, d, w, g, g, lo, hi, b, I, steps(w, d, lo, g)) for g in grades
            ]
            checks += len(grades)
            print(
                "floor (original m)",
                min(results) // (sp[0] * s.dimensions(*sp[1:])[0]),
                flush=True,
            )
            lo = hi
        assert lo == ((19 if w == 8 else 14) - d) * 500
        h.compare(L if w == 8 else T, (d, w, 1, 3 * d), lo * MILL)
    assert checks == 275


def linear():
    assert p.h.caps == (28, 26, 23, 20, 16, 10, 3)
    assert h.A <= 2 * D
    for sp in (R, U, T, V, L, R5, R7):
        s.b.alternate(sp, "linear")
    # w,d,ordinary support,upper excess,price,intercept,final grade of each band
    for w, d, sp, hi, b, I, ends in (
        (4, 29, R, 500, 24500, 5659000, (95,)),
        (5, 27, R5, 500, 25000, 5626250, (91,)),
        (6, 24, L, 800, 26000, 5588000, (84,)),
        (7, 22, R7, 500, 26500, 5570500, (73, 80)),
        (7, 21, L, 800, 27000, 5552000, (70, 77)),
    ):
        if d != 21:
            h.compare(sp, (d + 1, w, 1, 3 * (d + 1)))
        h.compare(sp, (d, w, 1, 3 * d), hi * MILL)
        low = 3 * d
        for high in ends:
            band(L, d, w, low, high, 0, hi, b, I)
            low = high + 1
        assert low == 3 * d + 2 * w + 1
    h.compare(U, (4, 11, 1, 15))
    h.compare(U, (7, 10, 1, 21))
    for d, lo, hi in [(4, 1070, 1700), (5, 535, 1200), (6, 0, 700)]:
        if d < 6:
            cut = (6 - d) * D - 11
            assert lo * MILL <= cut and (d - 3) * 2 * D + 2 * cut == d * D - 11 + cut
        cell = (d, 10, 1, max(3 * d, 15))
        h.compare(U, cell, hi * MILL)
        band(U, d, 10, cell[-1], 5 * d, lo, hi, 30000, 5270000)
    h.compare(L, (19, 8, 1, 57))
    h.compare(T, (14, 9, 1, 42))
    priced()


def middle():
    gap = 20000000
    sp = h.specs["middle"]
    extra = D - 4 + 4 * (h.A - gap) - 3 * D
    assert 0 < gap < h.gamma and 0 < 2 * (3 * h.A - 4 * D + 8) <= h.eta < h.gamma < D
    h.compare(sp, (2, 8, 2, 6), allowance=h.eta)
    h.compare(sp, (40, 4, 1, 120))
    h.compare(sp, (3, 10, 2, 15), allowance=h.gamma - gap)
    h.compare(sp, (3, 10, 2, 15), extra + 10)
    cell = (3, 9, 2, 15)
    h.compare(sp, cell, allowance=h.gamma - gap)
    assert 85 * MILL < D
    h.compare(sp, (12, 9, 2, 36), 85 * MILL)
    s.joint(sp, (12, 9, 2, 36), 12, 54, 1450, 395, 60, 9, 0, 85 * MILL, Q(1, 3))
    assert 4300 * MILL <= extra + 5 * (D - 4 - gap) + 9 and 3 * 11 + 2 * 9 == 51
    h.compare(sp, (3, 9, 2, 20), 5050 * MILL, Q(39, 4))
    h.compare(sp, cell, 5200 * MILL, Q(10))
    assert 3 * 7 > 19
    for lo, hi, dmax, grade, b, r, slope in (
        (4300, 4800, 11, 51, 417, 120, Q(25, 3)),
        (4800, 5050, 11, 51, 380, 20, Q(37, 4)),
        (5050, 5200, 6, 19, 380, 20, Q(39, 4)),
    ):
        s.joint(sp, cell, dmax, grade, 1450, b, r, 9, lo * MILL, hi * MILL, slope)


def retained(gap=8700000):
    """The dual threshold is 1000 million. The priced comparison starts there."""
    moment = Q(45410, 100000)
    bands = ((48, 1000 * MILL, Q(2)),)
    assert gap > 0 and h.gamma > gap + 4 and h.alpha**2 < moment
    with (
        patch.multiple(h, GAP=gap, MOMENT=moment, BANDS=bands),
        patch.multiple(s.cubic.cubic, GAP=gap, MOMENT=moment, BANDS=bands),
    ):
        s.cubic.duals(h.A)
    cell = (16, 8, 1, 48)
    ordinary = tuple(x // 4 for x in L)
    s.b.alternate(ordinary, "linear")
    h.compare(ordinary, cell, allowance=h.gamma - gap)
    h.compare(ordinary, cell, variance=moment - h.alpha**2)
    h.compare(h.specs["light"], cell, allowance=4)
    high, other = (p.lm.tail(sp[2], sp[1]) for sp in (L, ordinary))
    assert 2 * other + 13 < high
    return high


def light_margin(t):
    sp = s.b.LIGHT
    with patch.multiple(h, A=t, gamma=t - D + 4), patch.object(p, "A", t):
        return p.source(sp)[2] - h.loss(sp, (3, 12, 2, 15), slope=Q(1, 3))


def replay(t=A):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    g = t - D + 4
    eta = p.gb.ci.fi.gamma(t, D) + 8
    print("agreements, gamma, eta", t, g, eta)
    with (
        patch.multiple(h, A=t, gamma=g, eta=eta, alpha=Q(t, N)),
        patch.multiple(p, A=t, gamma=g, delta=t - D, eta=eta),
    ):
        s.b.alternate(s.b.LIGHT, "light")
        h.compare(s.b.LIGHT, (3, 12, 2, 15))
        h.compare(s.b.LIGHT, (4, 12, 1, 12))
        h.compare(h.specs["light"], (1, 4, 1, 3), allowance=4)
        middle()
        charge = p.population(retained())
        s.cov.adaptive()
        # Limit the cache lifetime and restore the original function on exit.
        sample = (
            5414835 - 154500 * 13,
            3748800 - 8 * 125000,
            6787142 - 17 * 125000,
            655032 - 125000,
            ((3, 2, 23782711 - 59 * 125000),),
        )
        ordinary = h.tc.rank(*sample)
        with patch.object(h.tc, "count", cached_counter()):
            assert h.tc.rank(*sample) == ordinary
            linear()
    assert charge < h.B
    print(
        "safe errors, failure floor, maximum charge, reserve",
        N - t,
        N - t + 1,
        charge,
        h.B - charge,
    )


if __name__ == "__main__":
    margins = light_margin(A), light_margin(A - 1)
    assert margins == (172343527709397, -706640919168261)
    print("Light margins", margins)
    replay()
