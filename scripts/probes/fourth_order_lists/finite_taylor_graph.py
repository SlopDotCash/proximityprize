"""Check the eighth-rate finite Taylor graph certificate and weighted jets."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: finite_taylor_graph.py")


from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, comb, factorial, prod

if __package__:
    from . import eighth_cuts as old
    from .separant_ladder import ladder, mixed
else:
    import eighth_cuts as old
    from separant_ladder import ladder, mixed

pc, el = old.pc, old.el
k, N, D, budget = old.k, old.N, old.D, old.budget
SMALL, LARGE = old.SMALL, old.LARGE
M = k + 1000
h = k + 400 - 4


def base(d, w):
    E, G = d - 1, w - 3
    return mixed(E, G, [(d, w), (E, G - 1), (d, w + 1), (E, G), (2 * E, 2 * G)])


@cache
def graph(d, w, q):
    if q == 1:
        return old.graph(d, w, q) * old.L4**4
    e = max(d, w)
    return min(
        min(5 * d**5, ladder(e, w, q)) * old.L4**4,
        ladder(e, w, q) * M**4 - base(e, w) * h**4 / 6,
    )


A = 310731422
ell = 26
m, W, v, c = el.PRIMARY
d0, w0, q0 = v // ell, W // ell, c // ell
CAPS = (
    (71, 69, 67, 65, 63, 61, 59, 57, 54, 51, 48, 45, 41, 36, 31, 25, 18, 10),
    (63, 60, 58, 56, 53, 50, 47, 44, 40, 35, 30, 24, 17, 9),
    (52, 49, 46, 43, 39, 34, 29, 23, 16, 8),
    (36, 31, 25, 19, 12),
    (5,),
)
CUTS = ((33, 17, 3), (23, 19, 3), (10, 21, 2), (5, 20, 5), (11, 20, 4), (28, 18, 3))


def total(d, q):
    return sum(
        F(prod(d - j for j in range(i + 1)) * (d - 1) ** (4 - i), factorial(i))
        for i in range(q)
    )


@cache
def terminal(d, w, q):
    assert 1 <= q <= 4 and 4 * q <= w <= 4 * d
    if q == 1:
        return graph(d, w, q)
    L = old.L4
    bound = graph(d, w, q)
    bound = min(bound, total(d, q) * L**4)
    return bound


@cache
def partition(d, w, q):
    cost = terminal(d, w, q)
    for j in range(1, q // 2 + 1):
        for u in range(4 * j, w - 4 * (q - j) + 1):
            for i in range((u + 3) // 4, d - (w - u + 3) // 4 + 1):
                cost = max(cost, terminal(i, u, j) + partition(d - i, w - u, q - j))
    return cost


def analyze():
    assert (
        __debug__
        and k > 10000
        and 6 * A >= N
        and 7 * (A - k) >= N
        and 0 < A - D < N // 4
    )
    assert ell**3 <= 54 * (ell - 3) ** 2 and 7**3 - 1 + 7**2 - 1 + 7 - 1 <= 400
    assert M >= h + 1 and (M - h) * 7 >= 7**4
    minimum, first = pc.primary(el.PRIMARY, ell, D)
    assert minimum == A and first["margin"] == 1974 and first["previous"] == -353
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
    for a in [el.PRIMARY, SMALL, LARGE]:
        assert (
            max(
                a[0] * A + a[1],
                a[2] + 2 * a[1] + 1,
                ell * (10 * a[2] + 51 * a[1]),
                3 * (k + 1) * (a[2] + 1),
                a[3],
            )
            < budget
        )
    cells, small = pc.auxiliary(SMALL, A, D, CAPS)
    print("small", small, len(cells), flush=True)
    b, x = old.refund(LARGE, A)
    margins = {
        t: pc.low.tangent.test(b, A, D, x["refunded"], t, "ordinary", A - D + 4)[
            "margin"
        ]
        for t in CUTS
    }
    print("middle", x, margins, flush=True)
    assert min(margins.values()) > 0
    assert small["tests"] == 54 and small["weakest"][0] == 270446522145069733975049

    def above(t, b):
        return all(u >= v for u, v in zip(t, b, strict=True))

    cells = [t for t in cells if not any(above(t, k) for k in CUTS)]
    dm, wm, qm = map(max, zip(*cells, strict=True))
    assert (dm, wm, qm) == (71, 21, 4) and dm <= d0 and wm <= w0 - 4 and qm <= q0
    guards = pc.guards(v, W, ell, dm, range(wm + 1))
    print("caps", d0, w0, q0, "cells", len(cells), "guards", guards, flush=True)
    B = F(k * N, A)
    L3 = k + 80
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
        fin = partition(d, w, q) if q else 0
        parts = (surface, off, singular, early, late, fin)
        return sum(parts), (d, w, q), parts

    results = [cost(*t) for t in cells]
    assert (
        max(ceil(z) for _, _, parts in results for z in parts) < 10**44
        and 7**4 * 10**44 < 2**250
    )
    for j in range(qm + 1):
        a, t, parts = max(r for r in results if r[1][2] == j)
        print(j, t, ceil(a), [ceil(z) for z in parts])
    for t in [(29, 17, 3), (32, 17, 3), (10, 20, 3), (27, 18, 3), (10, 20, 4)]:
        d, w, q = t
        print(
            t,
            ladder(d, w, q),
            base(max(d, w), w),
            terminal(d, w, q) / k**4,
            ceil(terminal(d, w, q)),
            ceil(cost(*t)[0]),
        )
    worst, t, parts = max(results)
    print(
        "agreement,first,gain,worst,ceiling,slack",
        A,
        N + 1 - A,
        old.A - A,
        t,
        ceil(worst),
        budget - ceil(worst),
    )
    assert ceil(worst) == 153963164344566389214277021504499936902 and t == (27, 18, 3)
    assert len(cells) == 1772 and guards == 155952 and ceil(worst) <= budget


def check_jets():
    """Compute all fivefold differences independently on the cover."""

    limit = 12 * 22 * 18
    count = [1] + [0] * limit
    parts = [0] * (1 + limit)
    for weight in range(1, 5):
        for i in range(weight, limit + 1):
            count[i] += count[i - weight]
            parts[i] += parts[i - weight] + count[i - weight]
    for i in range(1, 1 + limit):
        count[i] += count[i - 1]
        parts[i] += parts[i - 1]

    def ambient(a, b):
        assert a > b >= 0
        return (a + 1) * count[b] - parts[b]

    def diff(d, w):
        E, G = d - 1, w - 3
        dirs = [(d, w), (E, G - 1), (d, w + 1), (E, G), (2 * E, 2 * G)]

        def sign(t):
            a = sum(i * p[0] for i, p in zip(t, dirs, strict=True))
            b = sum(i * p[1] for i, p in zip(t, dirs, strict=True))
            return (-1) ** sum(t) * ambient(12 * (s * E - a), 12 * (s * G - b))

        for s in [13, 17]:
            j = sum(sign(t) for t in product(range(2), repeat=5))
            assert j == 12**5 * base(d, w)
        return j

    for w in range(8, 22):
        for d in range(w, 72):
            diff(d, w)
    print(
        "All 805 base counts (d,w) recomputed from twelfth-power covered finite differences."
    )
    for d, w, q in [(29, 17, 3), (27, 18, 3), (33, 17, 3), (10, 20, 3)]:
        e = max(d, w)
        print(
            (d, w, q),
            "base points",
            diff(e, w),
            "old ladder",
            ladder(e, w, q),
            "corrected charge",
            ceil(graph(d, w, q)),
            "budget remaining",
            budget - ceil(graph(d, w, q)),
        )
        for i in range(q):
            assert e >= w and 0 <= w - 4 * i <= e - i
    jet = [1] + [0] * 150
    for w in (3, 1, 1, 2, 1):
        for i in range(w, len(jet)):
            jet[i] += jet[i - w]
    for i in range(30):
        assert (
            sum((-1) ** j * comb(4, j) * jet[i + 24 - 6 * j] for j in range(5))
            == 6**4 // 6
        )
    print("Weighted jet length fourth differences passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_jets()
    analyze()
