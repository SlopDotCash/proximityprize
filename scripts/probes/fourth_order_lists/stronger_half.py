"""Verify stronger-half.md, including all ten adaptive ranges."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: stronger_half.py")


from copy import copy
from fractions import Fraction
from itertools import product
from math import ceil

if __package__:
    from . import adaptive_order as ao
    from . import graded_cells
    from .triangular_contact import new
    from .triangular_count import rank
else:
    import adaptive_order as ao
    import graded_cells
    from triangular_contact import new
    from triangular_count import rank

gb, pc, gv = ao.gb, ao.pc, ao.gv
n, k, D, L3 = ao.n, ao.k, ao.D, ao.L3
A = 723291061
gamma = A - D + 4
eta = gb.ci.fi.gamma(A, D) + 8
caps = (28, 26, 23, 20, 16, 10, 3)
specs = {
    "light": ((1100, 796, 1483, 110), (3, 2, 5193)),
    "middle": ((48000, 34560, 64704, 4560), (3, 2, 226560)),
    "linear": ((64000, 46476, 86272, 8678), (3, 2, 302201)),
    "linear2": ((240000, 175440, 323520, 32400), (3, 2, 1132560)),
    "adaptive": ((96000, 68947, 129408, 8928), (3, 2, 452832)),
    "quadratic": ((400000, 287280, 539200, 37200), (3, 2, 1886800)),
}


def lemma(A=A):
    """Bound the triangular orders for the degree-ten homogeneous part."""
    gamma = A - D + 4
    for W, expected in ((8, 52), (9, 69)):
        orders = []
        for i, j, a, r in product(range(11), range(6), range(4), range(2)):
            weight = i + 2 * j + 3 * a + 4 * r
            if weight > W:
                continue
            zeros = 10 - i - j - a - r
            assert zeros >= 0
            # Acceptance forces promotion <= i+j+W-weight+a <= W.
            best = max(
                u for u in range(W + 1) if new(zeros, i, j, a, r, W - weight, 1 - r, u)
            )
            order = zeros + best
            assert order <= 7 + 2 * (W - weight)
            orders.append(order)
        assert len(orders) == expected and sum(orders) == 10 * expected
        print("weight, dimension, order sum", W, len(orders), sum(orders))
    assert 7 * A + 400000000 <= 10 * D - 9 + gamma - 3000000


def source(spec, A=A):
    board = gb.Board(*spec)
    m, W, v, c = spec[0]
    z, p, u, r = gb.clipped(board, (board.tilt,))
    assert 0 < 4 * c <= W and 0 < r <= m * z and m * A + W < v * D
    assert max(v * D, v + 2 * W + 1, spec[1][2], m + 320) < gb.ih.BUDGET
    assert z == board.clipped_count(v, W, c, 0)
    free = m * A * z - D * p + u - n * r + gb.tb.correction(board, A)
    return board, free, (z, p, u, r)


def adjacent(b, data):
    """Check the fixed second linear test at A-1 and its monotonicity."""
    z, p, u, r = data
    a = A - 1
    m, W, v, c = b.m, b.W, b.v, b.c
    previous = (
        m * a * z
        - D * p
        + u
        - n * r
        + gb.tb.correction(b, a)
        - b.graded_loss(a, D, 16, 8, 1, a - D + 4, 0, 52)
    )
    steps = min(c, W // 8, v // 16)
    slope = m * b.clipped_count(m - 1, W, c, 0) - steps * (z + m * b.F[W + 1])
    assert m <= v and 0 < steps < m and 0 < gamma < D and k < A and slope > 0
    print("previous margin, slope lower bound", previous, slope)
    assert previous == -21946843014164201639310526887


def adaptive(source_data, lo, hi, l, branches, A=A):
    """Compare both endpoints of h using the signed early width changes."""
    gamma = A - D + 4
    eta = gb.ci.fi.gamma(A, D) + 8
    orig, S, (z, _, _, r) = source_data
    b = copy(orig)
    m, W, v, c = b.m, b.W, b.v, b.c
    tilt = b.tilt
    r2 = rank(m + 2 * l, W, v, c, (tilt,))[2]
    r1 = rank(m + l, W, v, c, (tilt,))[2]
    assert 0 < r < r1 < r2 <= (m + 2 * l) * z and 0 < l <= 160
    b.degree, b.mu = 13, 55
    gain = sum(
        b.clipped_count(
            min(v - 13 * i, (m * A - i * (12 * D + hi - 8)) // D),
            W - 8 * i,
            c - 2 * i,
            13 * i,
        )
        for i in range(1, l + 1)
    )
    b.degree, b.mu = 12, 40

    assert (
        min(v - 13 * l, W - 8 * l, c - 2 * l, tilt[2] - 55 * l) > 0
        and 0 <= lo < hi < 2 * D
    )
    for J, hmin, hmax in branches:
        assert 0 <= hmin <= hmax <= n
        if J == 4:
            assert hmax == hi - D and hmin == 3 * A - 4 * D + 8 and 2 * hmin <= eta
        if J == 2:
            assert hmin == 800000000 and hmax == n
        if J == 3:
            assert hmin == 0 and hmax == min(hi, 800000000)
        const = (J - 1) * A - J * D + 8
        shift = l * (gamma - const + hmax)
        loss = gamma * sum(
            b.clipped_count(
                min(
                    v - 12 * i,
                    (m * A + shift + W - i * (12 * D + lo + gamma) + gamma - 1) // D,
                ),
                W - 8 * i,
                c - 2 * i,
                12 * i,
            )
            for i in range(l + 1, 1 + min(v // 12, W // 8, c // 2))
        )
        margins = [
            S
            - loss
            - h * (r2 - r)
            + (h - const) * gain
            - ((n - h) * (r1 - r) if J == 2 else 0)
            for h in (hmin, hmax)
        ]

        assert hmin >= const and min(margins) > 0, (lo, hi, J, margins)
        print("adaptive", lo, hi, l, J, min(margins))


def compare():
    assert 0 < eta < gamma < D
    data = source(specs["adaptive"])
    lo = 0
    for hi, l in (
        (650000000, 160),
        (850000000, 100),
        (915000000, 80),
        (1030000000, 70),
    ):
        branches = [(3, 0, min(hi, 800000000))]
        if hi > 800000000:
            branches.append((2, 800000000, n))
        if hi <= 915000000:
            branches.append((4, 3 * A - 4 * D + 8, hi - D))
        else:
            assert lo >= 915000000
        adaptive(data, lo, hi, l, branches)
        lo = hi
    assert lo == 1030000000 < 2 * D
    basic = {name: cuts for name, _, cuts in gb.tests(A)}
    linear = [(d + 1, w, 1, gamma, 0, 3 * (d + 1)) for w, d in enumerate(caps, 4)]
    linear.extend(
        [(10, 9, 1, gamma - 3000000, 0, 30), (10, 9, 1, gamma, 400000000, 30)]
    )
    for key, cuts in (
        ("light", basic["light"]),
        ("middle", basic["middle"]),
        ("linear", linear),
        ("linear2", [(16, 8, 1, gamma, 0, 52)]),
        (
            "quadratic",
            [(12, 8, 2, gamma, 1030000000, 40), (13, 8, 2, gamma, 915000000 - D, 43)],
        ),
    ):
        b, free, data = source(specs[key])
        assert all(
            0 <= gap < D and 0 < 4 * q <= w <= 4 * d and ex >= 0 and mu >= 3 * d
            for d, w, q, gap, ex, mu in cuts
        )
        margins = [(free - b.graded_loss(A, D, *cut), cut) for cut in cuts]
        print(key, len(margins), "weakest", min(margins))
        assert min(margins)[0] > 0
        if key == "middle":
            assert (2, 8, 2, eta, 0, 6) in cuts
        if key == "linear2":
            adjacent(b, data)


def isolated_charges(unrestricted=None):
    values = []
    for vol, d, w in gb.ih.volumes(caps):
        if (d, w) == (16, 8) and unrestricted is not None:
            cost = unrestricted
        elif (d, w) in ((16, 8), (10, 9)):
            cost = graded_cells.isolated(k, d, w)
        elif (d, w) == (15, 8):
            cost = gv.isolated(k, None)
        elif base := gb.base_data(d, w, vol):
            deg, points = base
            cost = deg * k**4 - Fraction(sum(points), 6) * (k - 3) ** 4
        else:
            cost = vol * (k + 4) ** 4
        values.append((cost, d, w))

    assert len(values) == 118 and min(values)[0] > 0
    return values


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
    B = Fraction(k * n, A)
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
    values = isolated_charges()
    parts = [
        pc.vol(4, v, W) * K2,
        three(187, 103),
        three(93, 51),
        52 * n**2,
        delete(93, 51, "light"),
    ]
    middle = delete(93, 11, "middle")
    linear = delete(39, 11, "linear2")
    quad = delete(93, 8, "quadratic")
    for i in (1, 2):
        assert specs["linear"][0][i] <= specs["linear2"][0][i]
        assert specs["adaptive"][0][i] <= specs["quadratic"][0][i]
    assert max(values)[1:] == (16, 8)
    totals = [
        sum(parts) + max(values)[0],
        sum(parts) + middle + quad + linear + max(t for t, d, w in values if w <= 7),
    ]
    print("isolated >=8 and remaining <=7", list(map(ceil, totals)))
    total = ceil(max(totals))
    print("charge", total, "reserve", gb.ih.BUDGET - total)
    assert total == 154013234571596865637221154376631958521 <= gb.ih.BUDGET


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    lemma()
    charges()
    compare()
    print("agreement", A, "safe", n - A, "floor", n - A + 1)
