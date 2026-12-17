"""Half-rate arithmetic for adaptive-order.md. Run with assertions enabled."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: adaptive_order.py")


from copy import copy
from fractions import Fraction
from itertools import product
from math import ceil, comb, prod

if __package__:
    from . import volume_half as vh
    from .triangular_count import rank
else:
    import volume_half as vh
    from triangular_count import rank

gb, pc, gv = vh.gb, vh.pc, vh.gv
n, k, D, L3 = vh.N, vh.K, vh.D, vh.L3
A = 723310559
EXCESS = 850000000
caps = (28, 26, 23, 20, 15, 9)
gamma = A - D + 4
eta = gb.ci.fi.gamma(A, D) + 8
specs = {
    "light": ((2000, 1448, 2696, 200), (3, 2, 9442)),
    "middle": ((16000, 11584, 21568, 1520), (3, 2, 75536)),
    "linear": ((320000, 232384, 431360, 43392), (3, 2, 1511008)),
    "quadratic": ((200000, 143452, 269600, 18400), (3, 2, 943000)),
}


def local():
    """Check the coefficient lemma on every displacement up to degree 13."""
    counts = {2: 0, 3: 0, 4: 0}
    for a in product(range(14), range(9), range(5), range(3), range(3)):
        if sum(a) > 13 or sum(i * t for i, t in enumerate(a)) > 8:
            continue
        for b in product(*(range(t + 1) for t in a)):
            j = sum(b)
            if j not in counts:
                continue
            counts[j] += 1
            length = j - b[0]
            weight = sum(i * t for i, t in enumerate(b))
            coeff = prod(comb(u, v) for u, v in zip(a, b, strict=True))
            # Each term is (power of z, power of T, coefficient).
            terms = [
                (weight - length + i, b[0] + i, coeff * comb(length, i))
                for i in range(length + 1)
            ]
            assert all(0 <= p <= 8 for p, _, _ in terms)
            if weight == 8:
                assert a[1:] == b[1:] and terms[-1] == (8, j, comb(a[0], b[0]))
            # At z=-1/T every term has the same order before cancellation.
            assert all(t - p == j - weight for p, t, _ in terms)
            assert sum((-1) ** p * c for p, _, c in terms) == (0 if length else coeff)
    assert counts == {2: 2274, 3: 2649, 4: 2669}
    print("displacement terms", counts)


def boundary(b, z, p, u, r):
    """Certify the adjacent failure and a strictly positive slope on [k,A]."""
    m, W, v, c = b.m, b.W, b.v, b.c
    a = A - 1
    previous = (
        m * a * z
        - D * p
        + u
        - n * r
        + gb.tb.correction(b, a)
        - b.graded_loss(a, D, 10, 9, 1, a - D + 4, 0, 30)
    )
    steps = min(c, W // 9, v // 10)
    partial = b.F[W + 1]
    lower = m * b.clipped_count(m - 1, W, c, 0) - steps * (z + m * partial)
    assert m <= v and 0 < steps < m and 0 < gamma < D and k < A and lower > 0
    assert previous == -216453987265589444772958475522
    print("previous linear margin, slope lower bound", previous, lower)


def adaptive(spec, b, z, S, r, e0, E, l):
    """Bound the signed loss at the two extreme exceptional-set sizes."""
    (m, W, v, c), tilt = spec
    b = copy(b)
    r1 = rank(m + 2 * l, W, v, c, (tilt,))[2]
    raised = copy(b)
    raised.m = m + 2 * l
    assert gb.ct.audit(raised, tilt)["rank"] == r1
    assert (
        0 < r < r1 <= (m + 2 * l) * z
        and 0 <= e0 < E < 2 * D
        and E > D
        and 0 < l <= c // 2
    )
    # Negative width loss through l. Require the smaller width to cover
    # the whole increment, using the smaller support and larger excess.
    b.degree, b.mu = 13, 55
    gain_count = 0
    for i in range(1, l + 1):
        t = min(v - 13 * i, (m * A - i * (12 * D + E - 8)) // D)
        assert min(t, W - 8 * i, c - 2 * i, tilt[2] - 55 * i) >= 0
        gain_count += b.clipped_count(t, W - 8 * i, c - 2 * i, 13 * i)
    # Positive width loss after l. Use the larger support and smaller excess.
    b.degree, b.mu = 12, 40
    print(
        "adaptive",
        m,
        l,
        "base and raised ranks",
        r,
        r1,
        "gain_count",
        gain_count,
        "S",
        S,
    )
    for j in (3, 4):
        c0 = (j - 1) * A - j * D + 8
        H = E - (j - 3) * D
        assert 0 <= max(0, c0) <= H < n and 2 * c0 <= eta < gamma < D
        loss = 0
        shift = l * (gamma - c0 + H)
        for i in range(l + 1, 1 + min(v // 12, W // 8, c // 2)):
            t = min(
                v - 12 * i,
                (m * A + shift + W - i * (12 * D + e0 + gamma) + gamma - 1) // D,
            )
            loss += gamma * b.clipped_count(t, W - 8 * i, c - 2 * i, 12 * i)
        margins = [
            S - loss - h * (r1 - r) + (h - c0) * gain_count for h in (max(c0, 0), H)
        ]
        print("variation", j, "c0", c0, "H", H, "tail", loss, "margins", margins)
        assert min(margins) > 0


def compare():
    assert 0 < eta < gamma < D
    for key, _, cuts in gb.tests(A):
        if key == "graded_linear":
            continue
        if key == "linear":
            cuts = [
                (cap + 1, w, 1, gamma, 0, 3 * (cap + 1))
                for w, cap in enumerate(caps, 4)
            ] + [(3, 10, 1, gamma, 0, 9)]
        if key == "quadratic":
            cuts = [(12, 8, 2, gamma, EXCESS, 40)]
        spec = specs[key]
        b = gb.Board(*spec)
        m, W, v, c = spec[0]
        z, p, u, r = gb.clipped(b, (b.tilt,))
        assert (
            max(m * A + W, spec[1][2], m + 48) < gb.ih.BUDGET
            and 0 < 4 * c <= W
            and v + 2 * W + 1 < gb.ih.BUDGET
            and v * D > m * A + W
            and 0 <= r <= m * z
        )
        assert z == b.clipped_count(v, W, c, 0)
        S = m * A * z - D * p + u - n * r
        free = S + gb.tb.correction(b, A)
        assert all(
            0 <= gap < D and 0 < 4 * q <= w <= 4 * d and ex >= 0 and mu >= 3 * d
            for d, w, q, gap, ex, mu in cuts
        )
        margins = [(free - b.graded_loss(A, D, *cut), cut) for cut in cuts]
        print(key, len(margins), "weakest", min(margins))
        assert min(margins)[0] > 0
        if key == "linear":
            assert min(margins)[0] == 303936814977317994457653829715
            boundary(b, z, p, u, r)
        if key == "middle":
            assert gb.ct.audit(b, b.tilt)["rank"] == r
            assert (2, 8, 2, eta, 0, 6) in cuts
            adaptive(spec, b, z, S, r, 0, 750000000, 24)
            adaptive(spec, b, z, S, r, 750000000, EXCESS, 14)


def charges():
    assert (
        (n, k) == (2**30, 2**29)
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
    assert pc.guards(v, W, 33, 0, (0,)) == 4424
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

    values = []
    for vol, d, w in gb.ih.volumes(caps):
        if (d, w) == (15, 8):
            cost = gv.isolated(k, None)
        elif base := gb.base_data(d, w, vol):
            deg, points = base
            cost = deg * k**4 - Fraction(sum(points), 6) * (k - 3) ** 4
        else:
            cost = vol * (k + 4) ** 4
        values.append((cost, d, w))
    term, d, w = max(values)
    assert len(values) == 115 and (d, w) == (15, 8)
    parts = [
        pc.vol(4, v, W) * K2,
        three(187, 103),
        three(93, 51),
        52 * n**2,
        delete(93, 51, "light"),
        delete(93, 11, "middle"),
        delete(39, 11, "linear"),
        delete(93, 8, "quadratic"),
        term,
    ]
    total = ceil(sum(parts))
    print("parts separately rounded", [ceil(x) for x in parts])
    print("total", total, "budget left", gb.ih.BUDGET - total)
    assert (
        min(parts) > 0
        and total == 153112602213260751140025086560539236539 <= gb.ih.BUDGET
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    local()
    charges()
    compare()
    print("agreement", A, "safe", n - A, "floor", n - A + 1, "gain", vh.A - A)
