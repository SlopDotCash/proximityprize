"""Verify the two-scale discriminant comparison in mixed-half.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: mixed_half.py")


from copy import copy
from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil

if __package__:
    from . import reduced_half as rh
else:
    import reduced_half as rh

h, gb, tc, n, k, D, L3, pc = rh.h, rh.gb, rh.tc, rh.n, rh.k, rh.D, rh.L3, rh.pc
A = 723273738
gamma = A - D + 4
eta = gb.ci.fi.gamma(A, D) + 8
primary = ((2340, 1721, 3113, 430), (3, 2, 11032))
specs = {
    "light": ((1100, 796, 1483, 116), (3, 2, 5193)),
    "middle": rh.specs["middle"],
    "linear": ((160000, 116192, 215680, 21696), (3, 2, 755504)),
    "adaptive": rh.specs["adaptive"],
    "mixed": ((192000, 137894, 258816, 17856), (3, 2, 905664)),
}


def pop():
    m, W, v, _ = primary[0]
    z, p, u, r = gb.clipped(gb.Board(*primary), (primary[1],))
    L = m * A - 32 * (A - D)
    margin = L * (z - 1) - D * p - n * r
    assert L > D * v and 0 < margin <= (m - 32) * (z - 1)
    print("Primary at A-1", margin - (m - 32) * (z - 1))
    independent = gb.recount(gb.Board(*primary))
    assert tuple(
        independent[x] for x in ("jets", "moment", "weight_moment", "rank")
    ) == (z, p, u, r)
    print("primary", z, p, u, r, L, L * (z - 1) - D * p - n * r)
    assert (
        (n, k, D) == (2**30, 2**29, 2**29 - 1)
        and 6 <= k < A < n
        and 0 < A - D < n // 4
        and 6 * A >= n
        and 10 * (A - k) >= n
    )
    assert n**2 - 12 >= n * (A - D) and 150 * A + 300 * k * n < n**2 * A
    assert 33 <= m and 33**3 <= 54 * 30**2 and 2 * v // 33 >= 2 and v // 33 <= 150
    assert all(
        0 < 4 * spec[0][3] <= spec[0][1] and spec[1][2] >= 3 * spec[0][2]
        for spec in [primary, *specs.values()]
    )
    assert (
        max(
            33 * (10 * v + 47 * W),
            v + 2 * W + 1,
            m,
            n,
            L + 5,
            3 * (k + 1) * (v // 33 + 1),
            k + 1300,
        )
        < gb.ih.BUDGET
    )
    assert max(2 * W, 2 * v, *(max(s[0][1:3]) for s in specs.values())) <= k - 2600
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

    d0, w0 = v // 33, W // 33
    checks = pc.guards(v, W, 33, 0, (0,))
    assert (d0, w0, 2 * v // 33, 2 * W // 33, checks) == (94, 52, 188, 104, 4440)
    print("initial", d0, w0, 2 * v // 33, 2 * W // 33, checks)
    iso = rh.isolated()
    values = h.isolated_charges(iso)
    base = three(d0, w0) + (1 + w0) * n**2
    common = (
        base
        + pc.vol(4, v, W) * K2
        + three(2 * v // 33, 2 * W // 33)
        + delete(d0, w0, "light")
    )
    high = common + max(cost for cost, d, w in values if w >= 8 and (d, w) != (16, 8))
    low = common + delete(d0, 11, "middle") + delete(39, 11, "linear")
    assert all(specs["adaptive"][0][i] <= specs["mixed"][0][i] for i in (1, 2))
    small = low + delete(d0, 8, "mixed") + max(cost for cost, d, w in values if w <= 4)
    medium = low + max(cost for cost, d, w in values if w <= 7)
    coupled = []
    checks = 0
    x = v - 33 * 16
    for weight in range(8, w0 + 1):
        y = max(132, W - 33 * weight)
        checks += pc.guards(x, y, 33, 0, (0,))
        outside = pc.vol(4, x, y) * K2 + three(2 * x // 33, 2 * y // 33)
        light = delete(16, 8, "light")
        if weight > 8:
            light += delete(d0 - 16, weight - 8, "light")
        coupled.append((base + iso + outside + light, weight))
    special, where = max(coupled)
    totals = list(map(ceil, (small, medium, high, special)))
    print(
        "population",
        totals,
        "checks",
        checks,
        where,
        "slack",
        gb.ih.BUDGET - max(totals),
    )
    assert checks == 79964 and where == 8 and max(totals) <= gb.ih.BUDGET


def ordinary():
    h.lemma(A)
    assert 0 < 2 * (3 * A - 4 * D + 8) <= eta < gamma < D
    basic = {key: rows for key, _, rows in gb.tests(A)}
    assert (2, 8, 2, eta, 0, 6) in basic["middle"]
    basic["linear"] = [
        (d + 1, w, 1, gamma, 0, 3 * (d + 1)) for w, d in enumerate(h.caps, 4)
    ]
    basic["linear"] += [(10, 9, 1, gamma, 600000000, 30)]
    basic["adaptive"] = [(12, 8, 2, gamma, 1500000000, 40)]
    for key in ("light", "middle", "linear", "adaptive"):
        b, free, _ = source(key)
        worst = min((free - b.graded_loss(A, D, *cut), cut) for cut in basic[key])
        print(key, worst)
        assert worst[0] > 0


@cache
def source(key):
    return h.source(specs[key], A)


def fixed_sets():
    lo = 0
    for M, l in [
        (640, 160),
        (700, 140),
        (760, 120),
        (800, 100),
        (820, 90),
        (850, 80),
        (870, 80),
        (880, 80),
        (920, 80),
        (1020, 80),
    ]:
        hi = M * 10**6
        branches = [(3, 0, min(hi, 800000000))]
        if hi > 800000000:
            branches.append((2, 800000000, n))
        if hi <= 880000000:
            branches.append((4, 3 * A - 4 * D + 8, hi - D))
        h.adaptive(source("adaptive"), lo, hi, l, branches, A)
        lo = hi


def shifts():
    # b = nu_1, y = nu_2 - nu_1.  c lower bounds the discriminant order.
    # The slope multiplying the excess H-uD is s.
    checks = 0
    for u in range(2, 13):
        s = {2: F(1), 3: F(1), 5: F(4, 3), 6: F(5, 4)}.get(u, F(3, 2))
        assert 0 < s <= F(3, 2)
        for b in range(u + 1):
            for y in range(min(b, u - b) + 1):
                c = b * (b - 1) + y * y
                assert max(0, b + F(y, 4) - F(3 * u, 8)) + s * (
                    u * (u - 1) // 2 - c
                ) / (2 * (u - 1)) <= F(3 * u, 8)
                checks += 1
    print("discriminant checks", checks)


def mixed():
    shifts()
    orig, S, (z, _, _, r) = source("mixed")
    m, W, v, c = orig.m, orig.W, orig.v, orig.c
    l = 64
    assert l % 8 == 0 and 2 * D < 1500000000 < 3 * D and n == 2 * (D + 1)
    rho = F(tc.rank(m + 21 * l, W, v, c, (orig.tilt,))[2] - r, 21 * l)
    assert 0 < rho <= z and m + 21 * l < gb.ih.BUDGET
    print("secant", rho, "Z", z)
    # With U nonlinear ordinate degrees and epsilon remaining height excess,
    # the cutoff gain is base + U*(D-ceil(3*A/8)) + epsilon.  The rank
    # debit is at most rho*l*(3*n*U/8 + 3*epsilon/2).  Both slopes
    # in the net margin are checked below before using upper endpoints.
    base = 2 * D - 8 + gamma - ceil(F(3, 2) * A)
    assert 0 < base < gamma and D > ceil(F(3, 8) * A)
    margins = []
    for d, start in [(12, 1020000000), (13, 880000000), (14, 2 * D)]:
        ends = [start]
        if d == 13:
            ends.append(905000000)
        while ends[-1] < 1500000000:
            ends.append(min(1500000000, ends[-1] + 100000000))
        for lo, hi in pairwise(ends):
            top = d - 2
            b = copy(orig)
            b.degree, b.mu = 14, 58
            gain = sum(
                b.clipped_count(
                    min(v - 14 * i, (m * A - i * (12 * D + hi - 8)) // D),
                    W - 8 * i,
                    c - 2 * i,
                    14 * i,
                )
                for i in range(1, l + 1)
            )
            assert 0 < gain <= l * z
            b.degree, b.mu = d, 3 * d + 4
            extra = hi - (d - 12) * D
            assert lo >= (d - 12) * D
            save = base + top * (D - ceil(F(3, 8) * A)) + extra
            assert (
                l * save
            ).denominator == 1 and m * A + l * save + W + gamma < gb.ih.BUDGET
            loss = gamma * sum(
                b.clipped_count(
                    min(
                        v - d * i,
                        int(
                            (
                                m * A
                                + l * save
                                + W
                                - i * (12 * D + lo + gamma)
                                + gamma
                                - 1
                            )
                            // D
                        ),
                    ),
                    W - 8 * i,
                    c - 2 * i,
                    d * i,
                )
                for i in range(l + 1, 1 + min(v // d, W // 8, c // 2))
            )
            rcost = F(3, 8) * n * top + F(3, 2) * extra
            assert (D - ceil(F(3, 8) * A)) * gain <= l * F(
                3, 8
            ) * n * rho and gain <= l * F(3, 2) * rho
            # If the early width difference is positive, pay for omitted jets too.
            err = (gamma - base) * (l * z - gain)
            margin = S - loss + (save - gamma) * gain - l * rcost * rho - err
            print("mixed", d, lo, hi, margin, margin // (m * z))
            margins.append((margin, d, lo))
    print("min margin", min(margins))
    assert min(margins)[0] > 0


def linear_marks():
    b, S, (z, _, _, r) = source("linear")
    b = copy(b)
    l = 32
    assert 10 * D - 9 >= 7 * A and 0 < gamma < D
    # marks g-7 clipped at 12, mu <= 48. e <= 600M
    m, W, v, c = b.m, b.W, b.v, b.c
    rho = F(tc.rank(m + l * 12, W, v, c, (b.tilt,))[2] - r, l * 12)
    b.degree, b.mu = 10, 48
    gain = sum(
        b.clipped_count(
            min(v - 10 * i, (m * A - i * (10 * D + 600000000 - 9)) // D),
            W - 9 * i,
            c - i,
            10 * i,
        )
        for i in range(1, l + 1)
    )
    b.degree, b.mu = 10, 30
    save = 10 * D - 9 + gamma - 7 * A + 600000000
    loss = gamma * sum(
        b.clipped_count(
            min(
                v - 10 * i,
                (m * A + l * save + W - i * (10 * D + gamma) + gamma - 1) // D,
            ),
            W - 9 * i,
            c - i,
            10 * i,
        )
        for i in range(l + 1, 1 + min(v // 10, W // 9, c))
    )
    assert gain < l * 2 * rho
    margin = S - loss + (save - gamma) * gain - 2 * l * 600000000 * rho
    print("linear marks", l, margin, margin // (m * z))
    assert margin > 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    pop()
    ordinary()
    linear_marks()
    fixed_sets()
    mixed()
    print("A, safe, lower, gain", A, n - A, n - A + 1, rh.A - A)
