"""Exact half-rate certificate for reduced-half.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: reduced_half.py")


from fractions import Fraction as F
from itertools import combinations
from math import ceil
from types import SimpleNamespace

if __package__:
    from . import stronger_half as h
    from . import triangular_count as tc
else:
    import stronger_half as h
    import triangular_count as tc

gb, pc, gv = h.gb, h.pc, h.gv
n, k, D, L3 = h.n, h.k, h.D, h.L3
A = 723288418
gamma = A - D + 4
eta = gb.ci.fi.gamma(A, D) + 8
E = 941100000
UPPER = 1030000000
specs = {name: spec for name, spec in h.specs.items() if name != "linear2"}
specs["quadratic"] = (6400000, 4596480, 8622269, 595200), (3, 2, 30188800)


def isolated():
    """Polarize the volumes on the common cover of graded_volume."""
    normals = tuple(tuple(-int(i == j) for i in range(5)) for j in range(5)) + (
        (1, 1, 1, 1, 1),
        (0, 1, 2, 3, 4),
        (0, 0, 1, 2, 3),
    )
    caps = [(16, 8, 5), (15, 4, 2), (15, 5, 3), (16, 9, 6), (15, 5, 3)]
    rows = [(0,) * 5 + tuple(gv.SCALE * t for t in cap) for cap in caps]
    assert gv.SCALE == 36
    assert all(max(a) <= b for row in rows for a, b in zip(normals, row, strict=True))
    solvers = list(gv.bases(normals))

    def mixed(family):
        return sum(
            (-1) ** (5 - i) * gv.volume(normals, solvers, sub)
            for i in range(1, 6)
            for sub in combinations(family, i)
        )

    V = mixed([rows[0]] + [rows[2]] * 4)
    M = mixed(rows)
    assert V == F(19143, 8) and M == 3315
    cost = V * k**4 - M * (k - 3) ** 4 / 6
    print("volume, base, isolated", V, M, ceil(cost))
    return cost


def quadratic():
    """Bound all positive quotient widths by a six-dimensional lattice count."""
    (m, W, v, c), tilt = specs["quadratic"]
    assert (
        0 < 4 * c <= W <= v == (m * A + W - 1) // D
        and tilt[:2] == (3, 2)
        and tilt[2] >= 3 * v
    )
    assert max(m * A + W + gamma, v + 2 * W + 1, tilt[2], m) < gb.ih.BUDGET
    z, p, u, R = gb.clipped(SimpleNamespace(m=m, W=W, v=v, c=c), (tilt,))
    assert 0 < R <= m * z and 0 < p <= v * z and 0 < u <= W * z
    signed = m * A * z - D * p + u - n * R
    y, j, a, b, r, i = (tc.LinearForm(e + (0,)) for e in tc.I)
    x = j + a + b + r
    t = x + y
    weight = j + 2 * a + 3 * b + 4 * r
    for d, mu, ex, N, M in ((12, 40, UPPER, 9, 4), (13, 43, E - D, 11, 10)):
        assert 0 < N * D <= M * (gamma + ex)
        box = [(0, v), (0, W), (0, W), (0, W), (0, c), (1, min(c // 2, W // 8, v // d))]
        cuts = [
            t + d * i - v,
            weight + 8 * i - W,
            r + 2 * i - c,
            3 * t + 2 * x + mu * i - tilt[2],
            M * t + (M * d + N) * i - M * (m * A + W + gamma - 1) // D,
        ]
        count = tc.count(box, cuts, k=100003)
        assert count > 0 and signed > gamma * count
        print("quadratic", d, count, signed - gamma * count)


def comparisons():
    h.lemma(A)
    assert 0 < 2 * (3 * A - 4 * D + 8) <= eta < gamma < D
    basic = {key: rows for key, _, rows in gb.tests(A)}
    assert (2, 8, 2, eta, 0, 6) in basic["middle"]
    basic["linear"] = [
        (d + 1, w, 1, gamma, 0, 3 * (d + 1)) for w, d in enumerate(h.caps, 4)
    ]
    basic["linear"].extend(
        [(10, 9, 1, gamma - 3000000, 0, 30), (10, 9, 1, gamma, 400000000, 30)]
    )
    for key in ("light", "middle", "linear"):
        b, free, _ = h.source(specs[key], A)
        worst = min((free - b.graded_loss(A, D, *cut), cut) for cut in basic[key])
        assert worst[0] > 0
        print(key, worst)
    quadratic()
    data = h.source(specs["adaptive"], A)
    lo = 0
    for hi, l in (
        (650000000, 160),
        (850000000, 100),
        (915000000, 80),
        (925000000, 80),
        (933000000, 70),
        (938000000, 70),
        (940000000, 70),
        (E, 70),
        (UPPER, 70),
    ):
        branches = [(3, 0, min(hi, 800000000))]
        if hi > 800000000:
            branches.append((2, 800000000, n))
        if hi <= E:
            branches.append((4, 3 * A - 4 * D + 8, hi - D))
        else:
            assert lo >= E
        h.adaptive(data, lo, hi, l, branches, A)
        lo = hi
    assert lo == UPPER < 2 * D


def charges():
    assert (
        k == 2**29
        and n == 2**30
        and D == k - 1
        and 6 * A >= n
        and 10 * (A - k) >= n
        and k > 10000
    )
    assert (
        n**2 - 11 >= n * (A - D)
        and 150 * A + 300 * k * n < n**2 * A
        and k + 1300 < gb.ih.BUDGET
    )
    prim = gb.ih.primary(A, 33)
    assert all(
        prim[key] == val for key, val in gb.recount(gb.Board(*gb.PRIMARY)).items()
    )
    _, W, v, _ = gb.PRIMARY[0]
    assert max(2 * W, 2 * v, *(max(s[0][1:3]) for s in specs.values())) <= k - 2600
    assert (v // 33, W // 33, 2 * v // 33, 2 * W // 33) == (93, 51, 187, 103)
    print("primary", prim["cutoff"], prim["margin"])
    B = F(k * n, A)
    K2 = 1 + 2 * B + 4 * B**2
    M = 4 * L3**3 + K2

    def three(s, t):
        return (
            pc.vol(3, s, t + 1) + pc.ci.second(4, s, t + 1, s, t, s, t)
        ) * M + pc.vol(2, s, t) * K2

    def delete(s, t, key):
        _, w, d, _ = specs[key][0]
        return 4 * L3**3 * pc.ci.second(4, s, t + 1, s, t, d, w)

    assert pc.guards(v, W, 33, 0, (0,)) == 4424
    iso = isolated()
    values = h.isolated_charges(iso)
    base = three(93, 51) + 52 * n**2
    common = base + pc.vol(4, v, W) * K2 + three(187, 103) + delete(93, 51, "light")
    high = common + max(cost for cost, d, w in values if w >= 8 and (d, w) != (16, 8))
    low = common + delete(93, 11, "middle") + delete(39, 11, "linear")
    assert all(specs["adaptive"][0][i] <= specs["quadratic"][0][i] for i in (1, 2))
    small = (
        low + delete(93, 8, "quadratic") + max(cost for cost, d, w in values if w <= 4)
    )
    medium = low + max(cost for cost, d, w in values if w <= 7)
    coupled = []
    checks = 0
    x = v - 33 * 16
    for weight in range(8, 52):
        y = max(132, W - 33 * weight)
        checks += pc.guards(x, y, 33, 0, (0,))
        outside = pc.vol(4, x, y) * K2 + three(2 * x // 33, 2 * y // 33)
        light = delete(16, 8, "light")
        if weight > 8:
            light += delete(77, weight - 8, "light")
        coupled.append((base + iso + outside + light, weight))
    special, where = max(coupled)
    assert checks == 79080 and where == 8
    totals = list(map(ceil, (small, medium, high, special)))
    print("branches", totals, "reserve", gb.ih.BUDGET - max(totals))
    assert max(totals) <= gb.ih.BUDGET


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    charges()
    comparisons()
    print("agreements", A, "safe", n - A, "first failure floor", n - A + 1)
