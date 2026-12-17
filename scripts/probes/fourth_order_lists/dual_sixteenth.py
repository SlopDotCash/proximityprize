"""Contact shifts and retained graphs at rate one sixteenth. See dual-sixteenth.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: dual_sixteenth.py")


from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil, comb, factorial
from types import SimpleNamespace
from unittest.mock import patch

if __package__:
    from . import retained_sixteenth as retained
    from . import stopped_eighth as stopped
else:
    import retained_sixteenth as retained
    import stopped_eighth as stopped

old, f, pc, dc = retained.previous, retained.f, retained.pc, retained.dc
K, D, N, ELL = f.K, f.D, f.N, f.ELL
A = 204297571
GAMMA = A - D + 4
MIDDLE = tuple(3 * i // 2 for i in f.MIDDLE)
LATE = retained.LATE
M = 20000000
V = 62000000
J = 60000
ANCHOR = 19957000
# Starting total degree, weight, last cap, positive cap, contact and slope.
PROFILES = {
    28: (53, 28820000, 4250000, 25000000, 18, 174465),
    27: (59, 29740000, 4346000, 25400000, 20, 178500),
}
SHIFTS = {(d, w, 4) for w, (first, *_) in PROFILES.items() for d in (first, first + 1)}
REPLACE = {
    (61, 27, 3): 65,
    (54, 28, 3): 58,
    (48, 29, 3): 53,
    (58, 27, 4): 61,
    (52, 28, 4): 55,
    (46, 29, 4): 48,
    (51, 28, 5): 52,
}
CUTS = [(REPLACE.get(t, t[0]), *t[1:]) for t in f.CUTS] + [
    (58, 27, 5),
    (46, 29, 5),
    (51, 28, 6),
]


@cache
def moments(P):
    W, c, x = P
    assert 0 < c < x < W <= 2 * x and W < V

    def count(v):
        return stopped.dimensions(SimpleNamespace(v=v, W=W, c=c), ((0, 1, x),))

    z, p, u = count(V)
    z0, _, u0 = count(V - 1)
    return z, p, u, z - z0, u - u0


def source(P, cutoff, upper):
    W, _, _ = P
    assert D * W <= cutoff <= D * V
    z, p, u, n, weight = moments(P)
    offset = F(cutoff - D * V, D)
    base = D * (V * z - p + offset * (2 * z - n + offset * n) / 2)
    if upper:
        return base + F(D * n, 8) + u + (offset + F(W, D)) * weight
    return base + u + (offset - 1) * weight


def corner(m, P):
    """Rank removed by a positive cap on a support with nonbinding total degree."""
    W, c, x = P
    assert m > 0 and 0 <= W - x - 1 and 5 * (2 * x - W) >= 4 * m

    def term(r):
        h = W - x - 1 - 3 * r
        k = h // 2
        count = (
            (k + 1) * comb(h + 2, 2)
            - (2 * h + 3) * k * (k + 1) // 2
            + k * (k + 1) * (2 * k + 1) // 3
        )
        C = c - r
        e = min(C, m // 5)
        charge = (e + 1) * m - 5 * e * (e + 1) // 2
        if C < m // 5:
            last = (m - C) // 4
            charge += (last - C) * (m - C - 2 * (C + 1 + last))
        return count * charge

    end = min(c, (W - x - 1) // 3) + 1
    total = 0
    for lo, hi in pairwise(sorted({0, end, min(end, max(0, c - m // 5 + 1))})):
        for i in range(lo, min(hi, lo + 4)):
            n = (hi - 1 - i) // 4 + 1
            terms = [term(i + 4 * k) for k in range(min(n, 7))]
            total += dc.series(terms, n) if n >= 7 else sum(terms)
    return total


@cache
def local(m, P):
    W, c, _ = P
    return stopped.rank(m, W, V, c, W) - corner(m, P)


@cache
def contact_cost(w, mu):
    d, W, c, x, h, alpha = PROFILES[w]
    b = ANCHOR + h * alpha
    start = (W, c, x)
    end = (W - J * w, c - 4 * J, x - J * mu)
    v1 = V - (d + 1) * J
    assert b + W <= V and b + end[0] <= v1
    costs = []
    for g in range(d + 1 + w + 1):
        y = b - alpha * g
        z = y - J * g
        first = local(y, start)
        last = local(z, end)
        if mu in (8, 22, w) and g == h:
            assert first == stopped.tc.rank(y, W, V, c, ((0, 1, x),))[2]
            assert last == stopped.tc.rank(z, end[0], v1, end[1], ((0, 1, end[2]),))[2]
        costs.append((N * (first - last), g))
    return max(costs)


@cache
def loss_coefficients(w, mu):
    _, W, c, x, _, _ = PROFILES[w]

    def data(j):
        h, r, b = W + 1 - w * j, c + 1 - 4 * j, x - mu * j
        assert r > 0 and h > 4 * r and 0 < h - b - 1 < 3 * r and 2 * b >= h - 1
        omit, moment = dc.countomit(h, r, b)
        z = dc.old.ev(h) - dc.old.ev(h - 4 * r) - omit
        length = (
            dc.old.ev(h, 2)
            - dc.old.ev(h - 4 * r, 2)
            - r * dc.old.ev(h - 4 * r)
            - moment
        )
        return z, j * z, length

    data(0)
    data(J)
    total = [0, 0, 0]
    for i in range(1, 13):
        terms = [data(i + 12 * j) for j in range(7)]
        for t, row in enumerate(zip(*terms, strict=True)):
            total[t] += dc.series(list(row), 1 + (J - i) // 12)
    return total


def shifted(cell, mu, agreements=A):
    d, w, q = cell
    first, W, c, x, h, alpha = PROFILES[w]
    b = ANCHOR + h * alpha
    start = (W, c, x)
    end = (W - w * J, c - q * J, x - mu * J)
    gamma = agreements - D + 4
    assert alpha**2 * moments(start)[3] < (alpha + J) ** 2 * moments(end)[3]
    z, jz, length = loss_coefficients(w, mu)

    def net(e):
        B = d * D - w + gamma + e
        L = b * agreements - alpha * B
        L1 = L - J * B
        assert L + W + gamma <= D * V and L1 + end[0] + gamma <= D * (V - J * d)
        assert L >= D * W and L1 >= D * end[0]
        loss = F(
            gamma * ((2 * (D + L + W) + gamma) * z - 2 * (B + w) * jz - 2 * D * length),
            2 * D,
        )
        return source(start, L, False) - source(end, L1, True) - loss

    cost, g = contact_cost(w, mu)
    free, e = min((net(e), e) for e in (0, (first + 2 - d) * D))
    return (free - cost) / (M * moments(start)[0]), mu, g, e


def special():
    for cell in sorted(SHIFTS):
        d, w, _ = cell
        excess = (PROFILES[w][0] + 2 - d) * D
        mu = (w - 4 + 2) // 3
        with patch.object(stopped, "D", D):
            cost = stopped.loss(LATE, cell, mu, LATE[0] * A, GAMMA, excess)
        full = (old.surplus(LATE, A) - cost) / (
            LATE[0] * dc.count_clip(LATE[:4], LATE[4])[0]
        )
        best = min(shifted(cell, j) for j in range(mu, w + 1))
        print(
            "shifted",
            cell,
            "large excess floor",
            full // 1,
            "stopped minimum",
            best,
            flush=True,
        )
        assert full > 0 and best[0] > 0


def above(t, test):
    return all(i >= j for i, j in zip(t, test, strict=True))


def stages():
    minimum, data = pc.primary(f.PRIMARY, ELL, D)
    margin = f.PRIMARY[0] * A - data["cutoff"] - (ELL - 1) * GAMMA
    assert minimum <= A and margin > 0
    print("primary", minimum, data["cutoff"], margin, flush=True)
    old.early_phase(A)
    cells, mid = pc.auxiliary(MIDDLE, A, D, f.CAPS)
    assert len(cells) == 9798 and mid["tests"] == 145
    assert tuple(map(max, zip(*cells, strict=True))) == (139, 35, 7)
    assert pc.guards(f.PRIMARY[2], f.PRIMARY[1], ELL, 139, range(36)) == 238396
    print("middle", MIDDLE, mid["weakest"], flush=True)
    z = dc.count_clip(LATE[:4], LATE[4])[0]
    assert dc.count_clip(LATE[:4], LATE[4]) == stopped.inputs(LATE)[:4]
    assert len(CUTS) == 28
    margin, t = min((old.integral(LATE, A, t, (t[1] + 3) // 4)[0], t) for t in CUTS)
    assert margin > 0
    with patch.object(stopped, "D", D):
        assert (
            old.surplus(LATE, A)
            - stopped.loss(LATE, t, (t[1] + 3) // 4, LATE[0] * A, GAMMA)
            == margin
        )
    print("late", t, "margin floor", margin // (LATE[0] * z), flush=True)
    cells = [t for t in cells if not any(above(t, r) for r in CUTS)]
    assert len(cells) == 9516 and set(SHIFTS) <= set(cells)
    return cells


def retained_graph(d, w, q):
    assert q in (3, 4, 5) and 700 * (d - 1) >= 4096
    E = (d - 1, w - 3, q)
    P = [(d - i, w - 4 * i, q - i) for i in range(q + 1)]
    R = (d, w + 1, q + 1)
    Z = (d, w + 2, q + 2)
    assert all(t >= b >= 4 * r >= 0 for t, b, r in [*P, E, R, Z])
    assert E[0] > E[1] > 4 * E[2] > 0
    double = tuple(2 * a for a in E)
    assert double == tuple(a + b for a, b in zip(P[2], Z, strict=True))
    rows = [P[: j + 1] + [E] * (4 - j) for j in range(q)]
    base = [P[0], P[1], R, E, double]
    retained.cross_check(E, [*rows, base])
    ladder = sum(retained.mixed(row) / factorial(j) for j, row in enumerate(rows))
    points = retained.mixed(base)
    bound = ladder * (K + 1300) ** 4 - points * (K + 600) ** 4 / 6
    assert 0 < bound < 10**44 and points > 0
    return bound


def split(d, w, q):
    return max(
        F(f.scaled(i, j, b) + f.partitions(d - i, w - j, q - b), f.SCALE)
        for b in range(1, q // 2 + 1)
        for j in range(4 * b, w - 4 * (q - b) + 1)
        for i in range((j + 3) // 4, d - (w - j + 3) // 4 + 1)
    )


def population(cells):
    with patch.object(old, "MIDDLE", MIDDLE), patch.object(old, "LATE", LATE[:4]):
        outside = old.costs(A)
    extra = {t for t in cells if any(above(t, r) for r in f.CUTS)}
    assert len(extra) == 22 and set(SHIFTS) <= extra
    results = []
    for t in cells:
        d, w, q = t
        if t in extra:
            terminal = split(*t)
            if t in SHIFTS:
                assert d >= w >= 4 * q
                level = max(ceil(F(V, d - 1)), ceil(F(29740000, w - 3)))
                assert 2 <= level < K - 2600
                charge = level * f.ladder.ladder(d, w, q) * f.L3**3
                total = sum(outside(0, 0)) + charge
                results.append((total, (0, 0, 0)))
                print("proper intersection", t, level, ceil(total))
            else:
                terminal = max(terminal, retained_graph(*t))
        else:
            terminal = F(f.partitions(*t), f.SCALE) if q else 0
        parts = (*outside(d, w), terminal)
        assert min(parts) >= 0 and max(parts) < 10**44
        results.append((sum(parts), t))
    for j in range(8):
        price, t = max(pair for pair in results if pair[1][2] == j)
        print("maximum", j, t, ceil(price))
    price, worst = max(results)
    assert ceil(price) <= old.budget
    print("worst, slack", worst, old.budget - ceil(price), flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (
        K > 10000
        and K < A < N
        and 6 * A >= N
        and 8 * (A - K) >= N
        and 0 < A - D < N // 4
    )
    assert ELL**3 <= 54 * (ELL - 3) ** 2 and 8**3 + 8**2 + 8 - 3 <= 600
    assert max(2 * f.PRIMARY[2], 2 * f.PRIMARY[1], 29740000, V) < K - 2600
    assert (
        max(23527000 * A + 29740000, 10 * K * V, ELL * (10 * V + 58 * 29740000))
        < old.budget
    )
    assert 4096 * 10**44 < 2**250
    special()
    population(stages())
    print("agreements, safe errors, first failure floor", A, N - A, N - A + 1)


if __name__ == "__main__":
    main()
