"""Exact checks for height-half.md, using six-dimensional quotient counts."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: height_half.py")


from fractions import Fraction as Q
from functools import cache
from math import ceil
from types import SimpleNamespace

if __package__:
    from . import mixed_half as mh
else:
    import mixed_half as mh

rh, gb, pc, h, tc = mh.rh, mh.gb, mh.pc, mh.h, mh.tc
n, k, D, L3 = mh.n, mh.k, mh.D, mh.L3
A = 723249325
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = P // 2**128
delta = A - D
gamma = delta + 4
eta = gb.ci.fi.gamma(A, D) + 8
MILL = 10**6
specs = {
    "primary": (2331, 1732, 3118, 377, 10979),
    "light": (1100, 796, 1483, 116, 5193),
    "middle": (768000, 552960, 1035264, 78336, 3624960),
    "linear": (640000, 465600, 862720, 88000, 3020000),
    "adaptive": (3840000, 2768640, 5176320, 368640, 18120960),
}


def population():
    assert (k, n, D, L3, B) == (2**29, 2**30, k - 1, k + 80, gb.ih.BUDGET)
    assert 10**4 < k < A < n and 0 < delta < n // 4 and 6 * A >= n and 10 * (A - k) >= n
    assert n * n - 12 >= n * delta and (150 * A + 300 * k * n) < n * n * A
    m, W, v, c, C = specs["primary"]
    L = m * A - 32 * delta
    assert (
        33 <= m
        and 33**3 <= 54 * 30**2
        and 10 * (v // 33) + 47 * (W // 33) >= 10 + 4 * 47
    )
    assert (v // 33, W // 33, 2 * v // 33, 2 * W // 33) == (94, 52, 188, 104)
    assert (
        max(33 * (10 * v + 47 * W), 3 * (k + 1) * 95, n, L + 5, k + 1300, 36**5 * 3315)
        < B
        < P
    )
    assert max(2 * v, 2 * W, *(max(a[1:3]) for a in specs.values())) < k - 2600
    assert (L - 1) // 33 + 4 < P and 900 * MILL < 2 * D
    for m1, W1, v1, c1, C1 in specs.values():
        assert 0 < 4 * c1 <= W1 and C1 >= 3 * v1
        assert (
            max(
                m1 + 50000,
                v1 + 2 * W1 + 1,
                C1,
                v1 * D,
                m1 * A + W1 + gamma + 8000 * 20 * n,
            )
            < B
        )
    b = gb.Board((m, W, v, c), (3, 2, C))
    z, p, u, r = gb.clipped(b, (b.tilt,))
    data = gb.recount(b)
    assert tuple(data[i] for i in ("jets", "moment", "weight_moment", "rank")) == (
        z,
        p,
        u,
        r,
    )
    margin = L * (z - 1) - D * p - n * r
    print("primary", L, margin, "margin A-1", margin - (m - 32) * (z - 1))
    assert L > D * v and margin > 0 > margin - (m - 32) * (z - 1)
    B0 = Q(k * n, A)
    K = 1 + 2 * B0 + 4 * B0**2

    def phi(s, t, x, y):
        assert s >= t + 1
        return pc.ci.second(4, s, t + 1, s, t, x, y)

    def three(s, t):
        return (pc.vol(3, s, t + 1) + phi(s, t, s, t)) * (4 * L3**3 + K) + pc.vol(
            2, s, t
        ) * K

    def pay(s, t, key):
        _, y, x, _, _ = specs[key]
        return 4 * L3**3 * phi(s, t, x, y)

    assert pc.guards(v, W, 33, 0, (0,)) == 4472
    iso = rh.isolated()
    vals = h.isolated_charges(iso)
    assert len(vals) == 118 and h.caps == (28, 26, 23, 20, 16, 10, 3)
    base = three(94, 52) + 53 * n * n
    common = base + pc.vol(4, v, W) * K + three(188, 104) + pay(94, 52, "light")
    low = common + pay(94, 11, "middle") + pay(39, 11, "linear")
    short = low + max(t for t, d, w in vals if w <= 4)
    small = short + pay(94, 8, "adaptive")
    mid = low + max(t for t, d, w in vals if w <= 7)
    high = common + max(t for t, d, w in vals if w >= 8 and (d, w) != (16, 8))
    checks = 0
    x = v - 33 * 16
    coupled = []
    for w in range(8, 53):
        y = max(132, W - 33 * w)
        checks += pc.guards(x, y, 33, 0, (0,))
        earlier = pay(78, w - 8, "light") if w > 8 else 0
        coupled.append(
            (
                base
                + iso
                + pc.vol(4, x, y) * K
                + three(2 * x // 33, 2 * y // 33)
                + earlier
                + pay(16, 8, "light"),
                w,
            )
        )
    print("cofactor checks", checks, max(coupled)[1])
    assert max(coupled)[1] == 8
    totals = [ceil(vv) for vv in (small, mid, high, max(coupled)[0])]
    print("populations", totals, "reserve", B - max(totals))
    assert max(totals) < B and checks == 81212


def local():
    """Both excess estimates on all allowable pairs of multiplicities."""
    count = 0
    for u in range(2, 13):
        s = {2: 1, 3: 1, 5: Q(4, 3), 6: Q(5, 4)}.get(u, Q(3, 2))
        for b in range(u + 1):
            for y in range(min(b, u - b) + 1):
                disc = b * (b - 1) + y * y
                assert max(0, 8 * b + 2 * y - 3 * u) * (u - 1) + 4 * s * (
                    u * (u - 1) // 2 - disc
                ) <= 3 * u * (u - 1)
                count += 1
                ss = min(s, Q(4, 3))
                fee = Q(1, 36) if u == 4 else 0
                assert (
                    max(0, Q(8 * b + 2 * y - 3 * u, 8))
                    + ss * Q(u * (u - 1) // 2 - disc, 2 * (u - 1))
                    <= Q(3 * u, 8) + fee
                )
    assert count == 249
    print("local", count)


@cache
def source(spec):
    """Use signed initial widths, a lower bound even after truncation."""
    m, W, v, c, C = spec
    z, p, u, r = gb.clipped(SimpleNamespace(m=m, v=v, W=W, c=c), ((3, 2, C),))
    assert 0 < r <= m * z and 0 < p <= v * z and 0 < u <= W * z
    S = m * A * z - D * p + u - n * r
    return z, r, S


@cache
def tot(spec, l, d, w, q, mu, a, b, N, early):
    """Count jets with an extra cut b*t+(b*d+a)*i <= N."""
    _m, W, v, c, C = spec
    stop = min(v // d, W // w, c // q, C // mu)
    assert 0 <= l < stop
    bounds = [
        (0, v),
        (0, W),
        (0, W),
        (0, W),
        (0, c),
        (1, l) if early else (l + 1, stop),
    ]
    y, i, j, h0, r, s = (tc.LinearForm(x + (0,)) for x in tc.I)
    x = i + j + h0 + r
    t = x + y
    wt = i + 2 * j + 3 * h0 + 4 * r
    cuts = [
        t + d * s - v,
        wt + w * s - W,
        r + q * s - c,
        3 * t + 2 * x + mu * s - C,
        b * t + (b * d + a) * s - N,
    ]
    return tc.count(bounds, cuts, k=100003)


def check(name, M, scale):
    print(name, M, "normalized", M // scale, flush=True)
    assert M > 0, name


def ordinary():
    assert 0 < 2 * (3 * A - 4 * D + 8) <= eta < gamma < D and gamma > 15 * MILL
    extra = D - 4 + 4 * (A - 15 * MILL) + 5 * (D - 4 - 15 * MILL) - 3 * D + 9
    tests = {
        "light": [
            (3, 12, 2, gamma, 0, 9),
            (4, 12, 1, gamma, 0, 12),
            (1, 4, 1, 4, 0, 3),
        ],
        "middle": [
            (2, 8, 2, eta, 0, 6),
            (3, 9, 2, gamma - 15 * MILL, 0, 9),
            (3, 9, 2, gamma, extra, 9),
            (3, 10, 2, gamma, 0, 15),
            (40, 4, 1, gamma, 0, 120),
        ],
        "linear": [
            (d + 1, w, 1, gamma, 0, 3 * (d + 1))
            for w, d in enumerate(h.caps, 4)
            if w < 9
        ]
        + [
            (5, 10, 1, gamma, 0, 15),
            (4, 10, 1, gamma, D, 15),
            (12, 9, 1, gamma, 0, 36),
            (11, 9, 1, gamma, 370 * MILL, 33),
            (10, 9, 1, gamma, 900 * MILL, 30),
        ],
    }
    # d=4,w>=10,q=1,e<D implies s_I<=Delta and uses Light.
    assert max(A, 2 * D) + D <= 4 * D - 11 and 3 * D < 4 * D - 11
    assert h.caps == (28, 26, 23, 20, 16, 10, 3)
    for key, rows in tests.items():
        m, W = specs[key][:2]
        z, _r, S = source(specs[key])
        for row in rows:
            d, w, q, gap, ex, mu = row
            assert 0 < 4 * q <= w <= 4 * d and 0 < gap < D and ex >= 0 and mu >= 3 * d
            a, b = Q((gap + ex) * 6 // D, 6).as_integer_ratio()
            assert a * D <= b * (gap + ex)
            loss = gap * tot(
                specs[key], 0, d, w, q, mu, a, b, b * (m * A + W + gap - 1) // D, False
            )
            check((key, row), S - loss, m * z)


def linear():
    spec = specs["linear"]
    m, W, v, c, C = spec
    z, r, S = source(spec)
    for d, E, l, maxj in [(11, 370 * MILL, 256, 8), (10, 900 * MILL, 320, 0)]:
        g = tot(spec, l, d, 9, 1, 3 * d + 18, 2, 1, m * A // D, True)
        assert 0 < E < 2 * D and 3 * gamma >= D and d * D - 9 > (d - 3) * A
        Bstar = 12 + maxj
        rho = Q(tc.rank(m + l * Bstar, W, v, c, ((3, 2, C),))[2] - r, l * Bstar)
        assert 0 < rho <= z and 0 < g <= min(l * z, 2 * l * rho)
        j = maxj
        assert A * g < 2 * D * l * rho
        save = d * D - 9 + gamma - (d - 3 - j) * A + E
        T = gamma * tot(
            spec,
            l,
            d,
            9,
            1,
            3 * d,
            1,
            3,
            3 * (m * A + l * save + W + gamma - 1) // D,
            False,
        )
        check(
            ("vertical", d, j),
            S - T + (save - gamma) * g - 2 * l * rho * (j * D + E),
            m * z,
        )


def quadratic():
    spec = specs["adaptive"]
    m, W, v, c, C = spec
    z, r, S = source(spec)

    def tail(l, shift, lo, a, b, d=12, mu=40):
        """Here lo is excess above d*D-8, measured from the lower degree cap."""
        assert a * D <= b * (gamma + lo)
        return gamma * tot(
            spec, l, d, 8, 2, mu, a, b, b * (m * A + shift + W + gamma - 1) // D, False
        )

    E = 1609 * MILL
    assert (
        2 * D < E < 3 * D
        and D + 280 * MILL < 950 * MILL < E
        and 2 * D < 1130 * MILL < 1280 * MILL < E
    )
    check("ordinary quadratic", S - tail(0, 0, E, 107, 32), m * z)
    l = 6400
    g = tot(spec, l, 13, 8, 2, 55, 2, 1, m * A // D, True)
    assert 0 < g <= l * z
    r2 = tc.rank(m + 2 * l, W, v, c, ((3, 2, C),))[2] - r
    for J, h0, h1, lo, a, b in [
        (3, 0, 660 * MILL, 0, 1, 3),
        (4, 3 * A - 4 * D + 8, 280 * MILL, D, 4, 3),
    ]:
        cJ = (J - 1) * A - J * D + 8
        assert cJ <= h0 <= h1 <= n
        T = tail(l, l * (gamma - cJ + h1), lo, a, b)
        check(("fixed", J), min(S - T + (x - cJ) * g - x * r2 for x in (h0, h1)), m * z)
    l = 2160
    base = 2 * D - 8 + gamma - ((3 * A + 1) // 2)
    c0 = (3 * A + 7) // 8
    r8 = tc.rank(m + 8 * l, W, v, c, ((3, 2, C),))[2]
    rho = Q(r8 - r, 8 * l)
    sigma = Q(tc.rank(m + 21 * l, W, v, c, ((3, 2, C),))[2] - r8, 13 * l)
    g = tot(spec, l, 14, 8, 2, 58, 1, 1, m * A // D, True)
    assert 0 < base < gamma and l % 8 == 0 and 0 < rho <= sigma <= z and 0 < g <= l * z
    assert 0 < D - c0 and 15 * sigma <= 16 * rho
    rows = [
        (660 * MILL, E, 660 * MILL, 3, 2, 12, 10),
        (D + 280 * MILL, 950 * MILL, 280 * MILL, 11, 6, 13, 11),
        (950 * MILL, E, 280 * MILL, 21, 10, 13, 11),
        (2 * D, E, 0, 7, 3, 14, 10),
        (2 * D, 1130 * MILL, 0, 7, 3, 14, 11),
        (1130 * MILL, E, 0, 12, 5, 14, 11),
        (2 * D, 1130 * MILL, 0, 7, 3, 14, 12),
        (1130 * MILL, 1280 * MILL, 0, 22, 9, 14, 12),
        (1280 * MILL, E, 0, 8, 3, 14, 12),
    ]
    print("mixed inputs", z, S, rho, sigma, g)

    def band(lo, hi, V, a, b, d, M):
        epsmax = hi - (M - 10) * D
        mu = max(3 * d, 3 * M + 10)
        assert lo >= V + (M - 10) * D and lo <= hi <= E and M + 2 <= d <= 14
        T = tail(
            l,
            l * (base + M * (D - c0) + epsmax),
            lo - (d - 12) * D,
            a - (d - 12) * b,
            b,
            d,
            mu,
        )

        def margin(U, eps):
            cost = 3 * n * U // 8 + min(
                Q(3, 2) * (eps - V), Q(4, 3) * (eps - V) + Q(n * (U // 4), 36)
            )
            debit = rho * cost + Q(5, 4) * sigma * V
            save = base + U * (D - c0) + eps
            return S - T + min(g * (save - gamma), l * z * (save - gamma)) - l * debit

        def worst(U):
            epsmin = lo - (M - 10) * D if U == M else V
            x = V + Q(n * (U // 4), 6)
            return min(
                (margin(U, e), U, e)
                for e in {epsmin, epsmax, x}
                if epsmin <= e <= epsmax
            )

        value, U, x = min(worst(U) for U in range(M + 1))
        check(("mixed", lo, hi, d, M, mu, U, x), value, m * z)

    for row in rows:
        band(*row)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print("A gamma eta", A, gamma, eta)
    local()
    population()
    quadratic()
    linear()
    ordinary()
    print("PASS", A, n - A, n - A + 1)
