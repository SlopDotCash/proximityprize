"""Terminal weight-nine and last-quadratic cuts at 723060000 agreements."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: short_tuples_half.py")


from fractions import Fraction as F
from functools import cache
from unittest.mock import patch

if __package__:
    from . import linear_w_half as linear
    from . import nine_moment_half as nm
    from . import paired_prices_half as pp
    from . import primary_w_half as primary
    from . import telescoping_quotient as tq
    from .graded_hit_orders import length, weight
else:
    import linear_w_half as linear
    import nine_moment_half as nm
    import paired_prices_half as pp
    import primary_w_half as primary
    import telescoping_quotient as tq
    from graded_hit_orders import length, weight

h, p, wc, sh = pp.h, pp.p, pp.wc, pp.sh
A, D, N = 723060000, pp.D, pp.N
G = A - D + 4
ADAPTIVE = (384000, 276864, 517632, 36864, 1812096)
SMALL = wc.RETAINED
PARAMS = (
    (21200000, 7927),
    (18900000, 6125),
    (16160000, 4849),
    (13220000, 3903),
    (10820000, 3133),
)


@cache
def curvature(spec):
    m, W, v, c, C = spec
    box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
    X = (v + 3 * ((C - 3 * v) // 2) - m - m * (N - A) // N - 1) // 4
    assert 0 < X < W and C >= 3 * v + 2 * X
    assert v + 3 * ((C - 3 * v) // 2) - 4 * X > m * (2 - h.alpha)
    P = h.tc.count(box, [weight - W])
    S = h.tc.count(box, [weight - W, length - X])
    # Independent Gaussian polynomial calculation.
    tab = tq.table(W + 1, (1, 2, 3, 4), ())[0]

    def full(t, u):
        if t < 0:
            return 0
        return sum(sign * tab[max(0, u - j - k * t)] for j, sign, k in tq.shifts)

    def capped(t):
        return full(t, W + 1) - full(t - c - 1, W + 1 - 4 * (c + 1))

    assert (P, S) == (capped(W), capped(X))
    J = F(9 * P - 2 * S, 7)
    z = p.source(spec)[0]
    scale = min(m, round(z / J))
    assert (X, P, S, scale) == (99254, 9714924980248997729, 3336749829390697435, 332142)
    print("length, counts and scale", X, P, S, scale, flush=True)
    return P, S, scale, J


def weighted(cell, var):
    m = ADAPTIVE[0]
    z, _, sur = p.source(ADAPTIVE)
    P, S, scale, J = curvature(ADAPTIVE)
    assert 0 < var < F(1, 1000) and 0 < scale <= m and 2 * m < h.B

    def margin(l, j, b):
        cutoff = (m - 1) * A + int(N * l * var)
        debit = N * (j * l * l * var / 2 + F(b * l, 30))
        raw = sur + (cutoff - m * A) * z - debit - h.loss(ADAPTIVE, cell, cutoff=cutoff)
        return raw // (m * z)

    value = margin(scale, J, 3 * P - 2 * S)
    if cell[0] == 15:
        old = margin(round(F(7 * z, 9 * P)), F(9 * P, 7), 3 * P)
        print("old and new", old, value, flush=True)
        assert (old, value) == (-10786, 2968)
    assert value > 0
    return value


def covariance():
    assert ADAPTIVE == h.specs["adaptive"] and h.alpha == F(A, N)
    wc.cov.local()
    alpha = h.alpha
    c0 = (3 * A + 7) // 8
    base = 2 * D - 8 + G - (3 * A + 1) // 2
    mid = N // 2
    assert D - c0 - F(3, 8) * A < 0 and F(4, 3) * alpha < 1 < F(3, 2) * alpha
    assert 3 * mid // 2 == F(4, 3) * mid + F(N, 12) and 16 + 8 - F(3, 2) <= 23
    floors = []
    for i, (gap, units) in enumerate(PARAMS, 10):
        assert 0 < gap < G
        var = F(units, 10**7)
        a = (
            base + i * (D - c0) + mid - gap - alpha * (F(3 * N * i, 8) + 3 * mid // 2)
        ) / N
        b = 1 - F(5, 4) * alpha
        assert (
            min(a, b) > 0
            and a * a > var * F((5 * i) ** 2, 256)
            and 2 * a * b > var * F(115, 4)
        )
        cell = i + 2, 8, 2, 3 * i + 10
        h.compare(ADAPTIVE, cell, allowance=G - gap)
        floors.append(weighted(cell, var))
    print("weighted quadratic floors", floors, flush=True)
    assert floors == [77717, 31580, 9676, 2968, 4368]
    h.compare(ADAPTIVE, (20, 8, 2, 60))


def nine():
    nm.moment(A, 2)
    assert 4 < G - nm.U < G < D and SMALL == tuple(x // 16 for x in nm.LINEAR)
    assert nm.MOMENT == F(45420, 100000) and nm.U == 20000000 and nm.E == 900000000
    h.compare(SMALL, (16, 9, 1, 54))
    cell = 10, 9, 1, 30
    h.compare(SMALL, cell, allowance=G - nm.U)
    wc.weighted(SMALL, cell, nm.MOMENT - h.alpha**2)
    for d in range(10, 17):
        e = (15 - d) * D + nm.E
        assert e > 0 and e + d * D == 15 * D + nm.E
        h.compare(SMALL, (d, 9, 1, 3 * d), excess=e)
        for r in range(3, 10):
            for m0 in range(d - r + 1):
                if d == 16 and 3 * (r + m0) + 2 * r >= 54:
                    continue
                assert r + m0 <= 15 and m0 <= 12


def signed():
    # The same supports and fixed prices as in the archived comparisons.
    tests = contacts = 0
    for w, ds in [(8, range(17, 20)), (9, range(7, 10))]:
        for d in ds:
            floors = []
            for mu in range(max(3 * d, 15), min(5 * d, 3 * d + 2 * w) + 1):
                if w == 8 and d >= 18:
                    ref = 723120000 if d == 18 else 723080000
                    spec = nm.profile(d, w, 2, mu)
                else:
                    ref = pp.REFERENCE
                    (m, W, v, c, C), j = pp.profile(d, w, mu)
                    scale = 14 if w == 8 else 20
                    assert v == 6800000 // scale
                    spec = tuple(scale * x for x in (m, W, c, C)), j, scale
                with (
                    patch.multiple(sh, A=ref, G=ref - D + 4),
                    patch.object(sh, "profile", return_value=spec),
                ):
                    floor, grade, _g, price, b = sh.compare(d, w, 2, mu)
                (m, W, c, C), j, scale = spec
                assert grade == mu and b == m // scale + j * price
                wc.support((b, W // scale, 6800000 // scale, c // scale, C // scale))
                floors.append(floor + A - ref)
                tests += 1
                contacts += d + w + 1
            print("quadratic", d, w, min(floors), flush=True)
            assert min(floors) > 0
    print("grades and contacts", tests, contacts, flush=True)


def coverage():
    assert (A, D, N, G) == (primary.A, primary.D, primary.N, primary.G)
    assert primary.SECTION == (260000000, 156000000)
    for spec in (ADAPTIVE, SMALL):
        assert 2 * spec[2] <= primary.SECTION[0] and 2 * spec[1] <= primary.SECTION[1]
    assert min(primary.EXCESS[1, 9], primary.EXCESS[2, 9]) > G - nm.U
    assert primary.GRADE[1, 9, 16] == 53
    remaining = {
        (q, w, d)
        for (q, w), lo in primary.LOW.items()
        for d in range(lo, primary.TOP[q, w] + 1)
    }
    assert len(remaining) == 31
    for q, w, lo, hi in (
        (1, 8, 17, 20),
        (1, 10, 8, 10),  # linear_w_half
        (1, 9, 11, 16),
        (2, 9, 10, 15),  # coefficient moment
        (2, 8, 12, 16),
        (2, 8, 20, 20),  # covariance and ordinary
        (2, 8, 17, 19),
        (2, 9, 7, 9),  # signed
    ):
        for d in range(lo, hi + 1):
            remaining.remove((q, w, d))
    assert not remaining
    print("agreements, safe errors, first-failure floor", A, N - A, N - A + 1)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (A, N, D, G) == (723060000, 2**30, 2**29 - 1, 186189093)
    counter = pp.prices.cached_counter()
    with (
        patch.object(h.tc, "count", counter),
        patch.object(sh.triangular_profiles, "count", counter),
        wc.parameters(A),
    ):
        for spec in (ADAPTIVE, SMALL):
            wc.support(spec)
        covariance()
        nine()
        signed()
    coverage()


if __name__ == "__main__":
    primary.verify()
    linear.verify()
    verify()
