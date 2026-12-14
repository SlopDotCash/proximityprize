"""Reproduce the eighth-rate differential cuts in eighth-cuts.md.

The last support uses Newton sums by residue for moments and quotient loss.
Run with assertions enabled. The direct small controls are included.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: eighth_cuts.py")


import itertools
from fractions import Fraction as F
from functools import cache
from math import ceil, comb
from random import Random

if __package__:
    from . import brion_bands as br
    from . import eighth_ladder as el
    from . import telescoping_quotient as tq
else:
    import brion_bands as br
    import eighth_ladder as el
    import telescoping_quotient as tq

pc = el.pc
N, k, D = el.N, el.K, el.D
L3, L4 = k + 80, k + 260
budget = pc.tc.BUDGET
ell = 26
A = 310788615
m, W, v, c = el.PRIMARY
d0, w0, q0 = v // ell, W // ell, c // ell
CAPS = (
    (69, 67, 65, 63, 61, 59, 57, 54, 52, 49, 45, 42, 38, 33, 27, 20, 13),
    (60, 58, 56, 53, 51, 48, 45, 41, 37, 32, 26, 20, 12),
    (50, 47, 43, 40, 36, 31, 25, 18, 11),
    (32, 27, 21, 15, 7),
)
CUTS = ((10, 20, 3), (24, 18, 3), (36, 16, 3))
SMALL = el.SMALL
LARGE = (60000, 72180, 139200, 11100)
CUBIC = (57800000, 69586808, 134096000, 10811432)


def increment(a, i):
    z = a.copy()
    for j in range(i, len(z)):
        z[j] += z[j - i]
    return z


def make():
    """Newton tables for F, its prefix, and the number of parts."""
    f = tq.table(130, [1, 2, 3, 4], [])[0]
    p = [0] + increment(f, 1)[:-1]
    x = [0] * len(f)
    for i in range(1, 5):
        y = increment(f, i)
        for j in range(i, len(y)):
            x[j] += y[j - i]

    def dif(row):
        while row:
            yield row[0]
            row = [b - a for a, b in itertools.pairwise(row)]

    return [
        [list(dif(arr[1 + i : 1 + i + 12 * 6 : 12])) for i in range(12)]
        for arr in [f, p, x]
    ]


tables = make()


def ev(h, code=0):
    if h <= 0:
        return 0
    t, i = divmod(h - 1, 12)
    a, b, c, d, e, f = tables[code][i]
    return (
        a
        + t
        * (
            120 * b
            + (t - 1) * (60 * c + (t - 2) * (20 * d + (t - 3) * (5 * e + (t - 4) * f)))
        )
        // 120
    )


@cache
def prog(step, code, h):
    """Sum along h-step*i > 0 and return the sum and its first moment."""
    if h <= 0:
        return 0, 0
    if not step:
        raise ValueError
    ans = mom = 0
    for j in range(12):
        a = h - j * step
        if a <= 0:
            break
        n = (a - 1) // (12 * step) + 1
        row = [ev(a - i * step * 12, code) for i in range(min(6, n))]
        i = 0
        while row:
            ans += row[0] * comb(n, i + 1)
            mom += row[0] * (
                (12 * i + j) * comb(n, i + 1) + 12 * (i + 1) * comb(n, i + 2)
            )
            row = [y - x for x, y in itertools.pairwise(row)]
            i += 1
    return ans, mom


def sumcap(c, lo, hi, inter, slope, code):
    """Gaussian numerator and last-slot subtraction on a range of degrees."""
    r = mom = 0
    for shift, sign in [(0, 1), (c + 1, -1)]:
        start = max(shift, lo)
        if start >= hi:
            continue
        for off, s, j in tq.shifts:
            u = inter - 4 * shift - off + j * shift
            a = slope + j
            if a == 0:
                x = (hi - start) * ev(u, code)
                y = x * (start + hi - 1) // 2
            elif a > 0:
                x0, y0 = prog(a, code, u - a * start)
                x1, y1 = prog(a, code, u - a * hi)
                x = x0 - x1
                y = y0 - y1 + x0 * start - x1 * hi
            else:
                x0, y0 = prog(-a, code, u - a * (hi - 1))
                x1, y1 = prog(-a, code, u - a * (start - 1))
                x = x0 - x1
                y = x0 * (hi - 1) - x1 * (start - 1) - y0 + y1
            r += s * sign * x
            mom += s * sign * y
    return r, mom


def inputs(s):
    m, W, v, c = s
    assert v >= m + W
    z, p = sumcap(c, 0, v + 1, W + 1, 0, 0)
    u = W * z - sumcap(c, 0, v + 1, W + 1, 0, 1)[0]
    a, b = sumcap(c, 0, m, W + 1, 0, 0)
    base = (
        m * a
        - b
        + sumcap(c, m, m + W, m + W + 1, 1, 1)[0]
        - sumcap(c, m, m + W, W + 1, 0, 1)[0]
        + sumcap(c, m, m + W, 1 - m, -1, 1)[0]
    )
    return z, p, u, base + br.H(*s)


def cubic_margins(a, s, verbose=False):
    m, W, v, c = s
    z, p, u, r = inputs(s)
    i = (m * a + W) // D + 1
    assert m + W <= v and W < i <= v and 4 * c <= W
    co = ev(W + 1) - ev(W + 1 - 4 * (c + 1))
    refund = co * (v - i + 1) * (D * (i + v) - 2 * (m * a + W)) // 2
    surplus = m * a * z - D * p + u - N * r + refund
    gap = a - D + 4
    J = c // 3

    def line(j):
        h = W + 1 - 17 * j
        last = c + 1 - 3 * j
        level = m * a + W - j * (29 * D + gap)
        assert (
            1 <= last
            and h - 4 * last > 0
            and D * (h - 1) <= level <= level + gap <= D * (v - 29 * j)
        )
        Z = ev(h) - ev(h - 4 * last)
        X = ev(h, 2) - ev(h - 4 * last, 2) - last * ev(h - 4 * last)
        return gap * ((2 * level + gap + 2 * D) * Z - 2 * D * X), gap * Z

    line(J)

    def series(vals, n):
        ans = 0
        for h in range(6):
            ans += vals[0] * comb(n, h + 1)
            vals = [y - x for x, y in itertools.pairwise(vals)]
        assert vals == [0]
        return ans

    hi = err = 0
    for j in range(1, 13):
        n = (J - j) // 12 + 1
        assert n >= 7
        first, second = zip(*(line(j + t * 12) for t in range(7)))
        hi += series(first, n)
        err += series(second, n)
    lo = surplus - F(hi, 2 * D)
    if verbose:
        print(
            "last",
            s,
            (z, p, u, r),
            i,
            refund,
            surplus,
            J,
            "margin interval",
            lo,
            lo + err,
            flush=True,
        )
    return lo, lo + err


@cache
def graph(d, w, q):
    assert 1 <= q <= 4 and 4 * q <= w <= 4 * d
    if q == 1:
        return pc.ci.fi.volume(4, d, w)
    return min(5 * d**5, el.ladder.ladder(d, w, q))


@cache
def partition(d, w, q):
    best = graph(d, w, q)
    for j in range(1, q // 2 + 1):
        for u in range(4 * j, w - 4 * (q - j) + 1):
            for i in range((u + 3) // 4, d - (w - u + 3) // 4 + 1):
                best = max(best, graph(i, u, j) + partition(d - i, w - u, q - j))
    return best


def refund(support, a):
    b, t = pc.low.auxiliary(support, a, D)
    m, W, v, c = support
    i = (m * a + W) // D + 1
    assert W < i <= v
    n = b.count(v, W, c) - b.count(v - 1, W, c)
    rec = n * (v - i + 1) * (D * (i + v) - 2 * (m * a + W)) // 2
    t.update(start=i, refund=rec, refunded=t["surplus"] + rec)
    return b, t


def controls():
    """Compare the accelerated calculations with direct rank and loss."""
    rng = Random(310788616)
    supports = []
    for _ in range(15):
        m = rng.randint(320, 890)
        W = rng.randint(m * 12 // 10, m * 121 // 100)
        supports.append((m, W, m * 232 // 100, m * 185 // 1000))
    for support in supports + [(2100, 2526, 4872, 387), SMALL]:
        board, data = refund(support, A)
        assert inputs(support) == tuple(
            data[key] for key in ("jets", "moment", "weight_moment", "rank")
        )
        exact = pc.low.tangent.test(
            board, A, D, data["refunded"], (29, 17, 3), "ordinary", A - D + 4
        )["margin"]
        if support[-1] >= 3 * 84:
            lo, hi = cubic_margins(A, support)
            assert lo <= exact <= hi
    assert inputs(el.LARGE) == (
        1220463153245252617986626,
        308563946471961566698013505695,
        208164366755288429874017553158,
        24585736888462788577456730522,
    )
    lo, hi = cubic_margins(310790936, el.LARGE)
    assert lo <= 204532819477746405505696911885 <= hi
    print("Direct controls passed")


def check():
    assert (
        __debug__
        and k > 10000
        and 6 * A >= N
        and 10 * (A - k) >= N
        and 0 < A - D < N // 4
    )
    controls()
    assert ell**3 <= 54 * (ell - 3) ** 2
    minimum, first = pc.primary(el.PRIMARY, ell, D)
    assert minimum <= A
    for order, weight, total, last_degree in (el.PRIMARY, SMALL, LARGE, CUBIC):
        assert (
            max(
                order * A + weight,
                total + 2 * weight + 1,
                ell * (10 * total + 51 * weight),
                3 * (k + 1) * (total + 1),
                last_degree,
            )
            < budget
        )
    assert (d0, w0, q0) == (208, 108, 17)
    assert m * A - first["cutoff"] - (ell - 1) * (A - D + 4) == 133090085
    print(
        "primary",
        first,
        "minimum",
        minimum,
        "margin at A",
        m * A - first["cutoff"] - (ell - 1) * (A - D + 4),
        flush=True,
    )
    assert max(2 * v, 2 * W, LARGE[2], SMALL[2], LARGE[1], SMALL[1]) < k - 2600
    assert max(10 * k * LARGE[2], first["cutoff"] + 4) < budget
    cells, small = pc.auxiliary(SMALL, A, D, CAPS)
    print("small", small, len(cells), flush=True)
    b, data = refund(LARGE, A)

    margins = {
        t: pc.low.tangent.test(b, A, D, data["refunded"], t, "ordinary", A - D + 4)[
            "margin"
        ]
        for t in CUTS
    }
    print("middle", data, margins, flush=True)
    assert min(margins.values()) > 0
    assert (
        CUBIC[2] < k - 2600
        and max(10 * k * CUBIC[2], 2 * CUBIC[1] + CUBIC[2] + 1) < budget
    )
    assert (
        cubic_margins(A, s=CUBIC, verbose=True)[0]
        > 0
        > cubic_margins(A - 1, s=CUBIC, verbose=True)[1]
    )
    cells = [
        (d, w, q)
        for d, w, q in cells
        if not any(d >= x and w >= y and q >= j for x, y, j in CUTS)
    ]
    last = [(d, w, q) for d, w, q in cells if d >= 29 and w >= 17 and q >= 3]
    print("last cells", last)
    assert last == [(d, 17, 3) for d in range(29, 32)]
    cells = [t for t in cells if t not in last]
    dm, wm, qm = map(max, zip(*cells, strict=True))
    assert (dm, wm, qm) == (69, 20, 4) and dm <= d0 and wm <= w0 - 4 and qm <= q0
    guards = pc.guards(v, W, ell, dm, range(wm + 1))
    print("caps", d0, w0, q0, "cells", len(cells), "guards", guards, flush=True)
    B = F(k * N, A)
    K2 = 4 * B**2 + 2 * B + 1
    C = 4 * L3**3 + K2

    def top(x, y):
        assert 24 * x >= 25 * (y + 1)
        phi = pc.ci.second(4, x, y + 1, x, y, x, y)
        assert phi == F(pc.phi288(x, y + 1, x, y, x, y), 288)
        return (pc.vol(3, x, y + 1) + phi) * C + pc.vol(2, x, y + 1) * K2

    def deletion(s, t, support):
        if t < 4:
            return 0
        s = max(s, t + 1)
        return 4 * L3**3 * pc.ci.second(4, s, t + 1, s, t, support[2], support[1])

    singular = top(d0, w0)
    surface = pc.vol(4, v, W) * K2

    def cost(d, w, q):
        off = top(2 * v // ell - 2 * d, 2 * W // ell - 2 * w)
        early = deletion(d0 - d, w0 - w, SMALL)
        late = deletion(dm - d, wm - w, LARGE)
        terminal = L4**4 * partition(d, w, q) if q else 0
        extra = deletion(31 - d, 17 - w, CUBIC) if q <= 2 and d <= 31 and w <= 13 else 0
        parts = (surface, off, singular, early, late, extra, terminal)
        return sum(parts), (d, w, q), parts

    results = [cost(*t) for t in cells]
    assert (
        max(ceil(z) for _, _, parts in results for z in parts) < 10**44
        and 6**4 * 10**44 < 2**250
    )
    for j in range(qm + 1):
        a, t, parts = max(r for r in results if r[1][2] == j)
        print(j, t, ceil(a), [ceil(z) for z in parts])
    worst, t, parts = max(results)
    print(
        "agreement,first,gain,worst,graph,ceiling,slack",
        A,
        N + 1 - A,
        310807316 - A,
        t,
        partition(*t),
        ceil(worst),
        budget - ceil(worst),
    )
    assert len(cells) == 1623 and guards == 149648
    assert t == (10, 20, 2)
    assert ceil(worst) == 153515703166830311720406659816843456217 <= budget


if __name__ == "__main__":
    check()
