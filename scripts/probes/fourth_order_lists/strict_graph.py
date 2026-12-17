"""Check the strict three-cap Taylor graph and the eighth-rate list bound."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: strict_graph.py")


from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, prod

if __package__:
    from . import decreasing_cap as dc
else:
    import decreasing_cap as dc

pc, graph, old = dc.pc, dc.graph, dc.old
k, N, D, budget = dc.k, dc.N, dc.D, dc.budget
A = 310710571
LAST = (200000000, 241104600, 464000000, 37674800, 207956200)
E = (27, 15, 10)
P = [(28 - i, 18 - 4 * i, 10 - i) for i in range(3)]
R = (28, 19, 11)


def mixed(row):
    """Polarization of the chamber polynomial in strict-graph.md."""

    def polar(a, b, c):
        return sum(u * prod(b[:j] + b[j + 1 :]) for j, u in enumerate(a)) - c * prod(b)

    d, w, x = zip(*row, strict=True)
    return polar(d, w, F(25, 12)) / 24 - F(
        polar(
            [u - v for u, v in zip(d, x, strict=True)],
            [u - v for u, v in zip(w, x, strict=True)],
            1,
        ),
        6,
    )


def graph_bound():
    """Check all polarizations against exact covered differences."""
    limit = 12 * 19 * E[1]

    def table(steps, marks):
        z = [1] + [0] * limit
        h = [0] * (limit + 1)
        for w, a in zip(steps, marks, strict=True):
            for i in range(w, limit + 1):
                z[i] += z[i - w]
                h[i] += h[i - w] + a * z[i - w]
        return z, h

    z, h = table((1, 2, 3, 4, 1), (1, 1, 1, 1, 0))
    y, u = table((1, 1, 2, 3, 1), (1, 0, 0, 0, 0))

    def ambient(d, w, x):
        assert d > w > x and w < 2 * x
        b = w - x - 1
        return (d + 1) * z[w] - h[w] - (d - x) * y[b] + u[b]

    rows = [P[: i + 1] + [E] * (4 - i) for i in range(3)]
    rows.append([P[0], P[1], R, E, tuple(2 * a for a in E)])
    for d, w, x in [*P, E, R, (28, 20, 12)]:
        assert d >= w and 1 <= x <= w <= 2 * x
    for row in rows:
        for m in (13, 19):
            delta = 0
            for flags in product(range(2), repeat=5):
                t = [
                    12 * (m * a - sum(i * b for i, b in zip(flags, v, strict=True)))
                    for a, v in zip(E, zip(*row, strict=True), strict=True)
                ]
                delta += (-1) ** sum(flags) * ambient(*t)
            assert delta == 12**5 * mixed(row)
    first, second, third, J = map(mixed, rows)
    T = first + second + third / 2
    assert (T, J) == (F(26676725, 48), F(6534155, 12))
    bound = T * graph.M**4 - J * graph.h**4 / 6
    # A proper split of last degree three always has a linear constituent.
    split = max(
        graph.terminal(a, b, 1) + graph.partition(28 - a, 18 - b, 2)
        for b in range(4, 11)
        for a in range((b + 3) // 4, 29 - (21 - b) // 4)
    )
    print("ladder, base, graph, split", T, J, ceil(bound), ceil(split))
    assert 0 < split < bound < 10**44
    return bound


def margin(a, d, mu, support=LAST):
    """Only the first clipping threshold changes sign along the quotient."""
    m, W, v, c, x = support
    g = a - D + 4
    z, p, u, rho = dc.count_clip(support[:4], x)
    i = (m * a + W) // D + 1
    assert W < i <= v
    co = old.ev(W + 1) - old.ev(W + 1 - 4 * (c + 1)) - dc.countomit(W + 1, c + 1, x)[0]
    surplus = (
        m * a * z
        - D * p
        + u
        - N * rho
        + co * (v - i + 1) * (D * (i + v) - 2 * (m * a + W)) // 2
    )
    end = c // 3

    def line(j):
        h = W + 1 - 18 * j
        r = c + 1 - 3 * j
        cap = x - mu * j
        L = m * a + W - j * (d * D + g)
        assert h > 4 * r > 0 and D * (h - 1) <= L <= L + g <= D * (v - d * j)
        assert h - 1 <= 2 * cap and h - cap - 1 - 3 * r <= 0
        omitted, parts = dc.countomit(h, r, cap)
        Z = old.ev(h) - old.ev(h - 4 * r) - omitted
        X = old.ev(h, 2) - old.ev(h - 4 * r, 2) - r * old.ev(h - 4 * r) - parts
        return Z, j * Z, X

    # First j with h-cap-1 <= 0. Check every affine guard at both endpoints.
    stop = (W - x - 1) // (18 - mu) + 1
    assert 1 < stop < end
    line(1)
    line(end)
    sums = [0, 0, 0]
    for lo, hi in ((1, stop), (stop, end + 1)):
        for j in range(lo, lo + 12):
            n = (hi - j - 1) // 12 + 1
            assert n >= 7
            rows = zip(*(line(j + 12 * i) for i in range(7)), strict=True)
            for t, col in enumerate(rows):
                sums[t] += dc.series(list(col), n)
    Z, J, X = sums
    if support == LAST:
        assert (
            tuple(sums)
            == {
                11: (
                    15359343660479965101520171933576115419,
                    34203319223355788358868536665373733044588656,
                    1292625624187283011069655757754562717979843413,
                ),
                0: (
                    15364196575587067063566876234878476107,
                    34208638878967396618390587582337447509129297,
                    1293592686301861048308568805112981161372677965,
                ),
            }[mu]
        )
    loss = g * F((2 * (m * a + W + D) + g) * Z - 2 * (d * D + g) * J - 2 * D * X, 2 * D)
    return surplus - loss, surplus - loss + g * Z


def certify(a, last, splits=None):
    """If supplied, split bounds count reducible cubics before any Final cut."""
    if splits is not None:
        assert set(splits) == {28, 29} and min(splits.values()) > 0
    PRIMARY, EARLY, MIDDLE = dc.PRIMARY, dc.EARLY, dc.MIDDLE
    ell, L3 = dc.ell, dc.L3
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
    for s in [PRIMARY, EARLY, MIDDLE, last]:
        # A whole cubic has chart caps at least nineteen.
        scale = (19 if splits is not None else 5) if s == last else 1
        assert max(2 * v, 2 * W, (max(s[1:3]) + scale - 1) // scale) < k - 2600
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
    dc.do_tests(EARLY, [(85, 4, 1), (7, 25, 1)], a)

    assert (
        minimum == 310689521 and m * a - first["cutoff"] - (ell - 1) * (a - D + 4) > 0
    )
    tests = [(6, 22, 1), (5, 20, 5)]
    for q, (start, row) in enumerate(dc.BOUNDARIES, 1):
        tests.extend((d, w, q) for w, d in enumerate(row, start))
    dc.do_tests(MIDDLE, tests, a)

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
                (before if above(t, dc.CUT) else cells).append(t)
    assert before == [(28, 18, 3), (29, 18, 3)]
    for d, mu in ((28, 11), (29, 0)):
        low, high = margin(a, d, mu, last)
        prev = margin(a - 1, d, mu, last)[1]
        print("final", d, mu, low, "previous upper", prev)
        assert 0 < low <= high and (d == 29 or prev < 0)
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

    def cost(d, w, q, special=None):
        off = top(2 * v // ell - 2 * d, 2 * W // ell - 2 * w)
        early = deletion(d0 - d, w0 - w, EARLY)
        mid = deletion(de - d, we - w, MIDDLE)
        final_cut = q == 0 if splits is not None else d <= 28 and w <= 14 and q <= 2
        late = deletion(29 - d, 18 - w, last) if final_cut else 0
        fin = special if special is not None else (graph.partition(d, w, q) if q else 0)
        parts = (surface, off, singular, early, mid, late, fin)
        return sum(parts), (d, w, q), parts

    results = [cost(*t) for t in cells]

    special = cost(28, 18, 3, graph_bound())
    print("special", ceil(special[0]))
    if splits is not None:
        for d, split in splits.items():
            results.append(cost(d, 18, 3, split))
            print("split", d, ceil(split), ceil(results[-1][0]))
    results.append(special)
    assert (
        max(ceil(z) for _, _, parts in results for z in parts) < 10**44
        and 7**4 * 10**44 < 2**250
    )
    for j in range(qm + 1):
        total, t, _ = max(r for r in results if r[1][2] == j)
        print(j, t, ceil(total))
    worst, t, _ = max(results)
    print(
        "agreements, first, gain, worst, ceiling, slack",
        a,
        N + 1 - a,
        dc.A - a,
        t,
        ceil(worst),
        budget - ceil(worst),
    )
    assert len(cells) == 2557 and guards == 159548 and (dm, wm, qm) == (84, 21, 4)
    assert ceil(worst) <= budget
    return (
        m * a - first["cutoff"] - (ell - 1) * (a - D + 4),
        ceil(special[0]),
        ceil(worst),
        t,
    )


def analyze():
    primary, special, worst, t = certify(A, LAST)
    assert primary == 49996029
    assert special == 152060078987678874315401251806689323548
    assert worst == 152486489622827756032479485358342940539 <= budget and t == (
        23,
        19,
        3,
    )
    assert budget - worst == 1608697999130900396342669168558583946


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    analyze()
