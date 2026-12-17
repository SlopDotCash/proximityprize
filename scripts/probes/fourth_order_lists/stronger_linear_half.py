"""Exact half-rate comparisons with weighted hit orders at two terminal cells."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: stronger_linear_half.py")


from collections import Counter
from fractions import Fraction as Q
from math import ceil

if __package__:
    from . import height_half as hh
    from . import linear_hit_moment as lm
    from .graded_hit_orders import weight
else:
    import height_half as hh
    import linear_hit_moment as lm
    from graded_hit_orders import weight

gb, pc, h, tc = hh.gb, hh.pc, hh.h, hh.tc
n, k, D, L3, P, B, tot = hh.n, hh.k, hh.D, hh.L3, hh.P, hh.B, hh.tot
A = 723245237
delta = A - D
gamma = delta + 4
eta = gb.ci.fi.gamma(A, D) + 8
MILL = 10**6
specs = {
    "primary": (2480, 1843, 3317, 401, 11681),
    "light": (1100, 796, 1483, 116, 5193),
    "middle": (64000, 46080, 86272, 6528, 302080),
    "linear": (5120000, 3748800, 6897440, 695200, 24155200),
    "adaptive": (384000, 276864, 517632, 36864, 1812096),
}


def source(spec):
    z, r, surplus = hh.source(spec)
    return z, r, surplus + spec[0] * (A - hh.A) * z


def population(new8):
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
    assert (v // 33, W // 33, 2 * v // 33, 2 * W // 33) == (100, 55, 201, 111)
    assert (
        max(33 * (10 * v + 47 * W), 3 * (k + 1) * 101, n, L + 5, k + 1300, 36**5 * 3315)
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
    assert L > D * v and margin > 0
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

    assert v // 33 <= 150 and n * n - 14 > n * delta
    d0, w0 = v // 33, W // 33
    checks = pc.guards(v, W, 33, 0, (0,))
    assert new8 < 10**36
    vals = h.isolated_charges(new8)
    assert len(vals) == 118 and (new8, 16, 8) in vals
    base = three(d0, w0) + (w0 + 1) * n * n + pay(d0, w0, "light")

    def outside(x, y):
        return pc.vol(4, x, y) * K + three(2 * x // 33, 2 * y // 33)

    common = base + outside(v, W)
    low = common + pay(d0, 11, "middle") + pay(39, 11, "linear")
    four = max(t for t, d, w in vals if w == 4)
    pair = 2 * max(t for t, d, w in vals if w == 4 and d <= 13)
    # All Light cuts apply to distinct factors, including both members of a split pair.
    small = low + max(pair, four) + 2 * pay(d0, 8, "adaptive")
    mid = low + max(t for t, d, w in vals if w <= 7)
    high = common + max(t for t, d, w in vals if w >= 8 and (d, w) != (10, 9))
    x, y = v - 33 * 10, W - 33 * 9
    checks2 = pc.guards(x, y, 33, 0, (0,))
    retained = base + outside(x, y) + max(t for t, d, w in vals if (d, w) == (10, 9))
    print(
        "cofactor checks", checks, checks2, "residual", x, y, 2 * x // 33, 2 * y // 33
    )
    totals = list(map(ceil, (small, mid, high, retained)))
    print("populations", totals, "reserve", B - max(totals))
    assert max(totals) < B and (checks, checks2) == (4772, 3968)
    return max(totals)


def check(name, M, scale):
    print(name, M, "normalized", M // scale, flush=True)
    assert M > 0, name


def ordinary():
    assert 0 < 2 * (3 * A - 4 * D + 8) <= eta < gamma < D and gamma > 16 * MILL
    extra = D - 4 + 4 * (A - 16 * MILL) + 5 * (D - 4 - 16 * MILL) - 3 * D + 9
    tests = {
        "light": [
            (3, 12, 2, gamma, 0, 9),
            (4, 12, 1, gamma, 0, 12),
            (1, 4, 1, 4, 0, 3),
        ],
        "middle": [
            (2, 8, 2, eta, 0, 6),
            (3, 9, 2, gamma - 16 * MILL, 0, 15),
            (3, 9, 2, gamma, extra, 15),
            (3, 10, 2, gamma - 16 * MILL, 0, 15),
            (3, 10, 2, gamma, D - 4 + 4 * (A - 16 * MILL) - 3 * D + 10, 15),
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
            (11, 9, 1, gamma, 396 * MILL, 33),
            (10, 9, 1, gamma, 900 * MILL, 36),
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
            if (d, w) == (17, 8):
                a, b = 42, 121
            if (d, w) == (11, 9):
                a, b = 13, 12
            assert a * D <= b * (gap + ex)
            loss = gap * tot(
                specs[key], 0, d, w, q, mu, a, b, b * (m * A + W + gap - 1) // D, False
            )
            check((key, row), S - loss, m * z)
            if (d, w) == (17, 8):
                assert a * D <= b * (gap - 1)
                loss0 = (gap - 1) * tot(
                    specs[key],
                    0,
                    d,
                    w,
                    q,
                    mu,
                    a,
                    b,
                    b * (m * (A - 1) + W + gap - 2) // D,
                    False,
                )
                prior = S - m * z - loss0
                print("d17 margin A-1", prior)
                assert prior <= 0


def linear():
    spec = specs["linear"]
    m, W, v, c, C = spec
    z, r, S = source(spec)
    for d, E, l, maxj in [(11, 396 * MILL, 2048, 8), (10, 900 * MILL, 2560, 0)]:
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
            (36 if d == 10 else 3 * d),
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
    sp = specs["adaptive"]
    m, W, _v, _c, _C = sp
    z, _r, S = source(sp)
    gap = 9 * MILL
    V0 = Q(1, 2500)
    # Bound covariance with the actual marks. t = epsilon - vertical degree.
    alpha = Q(A, n)
    c0 = (3 * A + 7) // 8
    base = 2 * D - 8 + gamma - (3 * A + 1) // 2
    assert 1 - Q(3, 2) * alpha < 0 < 1 - Q(4, 3) * alpha
    assert D - c0 - Q(3, 8) * A < 0
    t = n // 2
    assert 3 * t // 2 == Q(4, 3) * t + Q(n, 12)
    a = (base + 12 * (D - c0) + t - gap - alpha * (Q(3 * n * 12, 8) + 3 * t // 2)) / n
    b = 1 - Q(5, 4) * alpha
    assert a > 0 and b > 0 and a * a > V0 * Q(225, 16) and 2 * a * b > V0 * Q(105, 4)
    print("covariance a,b", a, b)
    cutoff, penalty = weighted(sp, V0)
    for d, mu, cut, allowance, debit in [
        (15, 45, m * A, gamma, 0),
        (12, 40, m * A, gamma - gap, 0),
        (12, 40, cutoff, gamma, penalty),
    ]:
        a, b = Q(allowance * 6 // D, 6).as_integer_ratio()
        assert 0 < allowance < D and a * D <= b * allowance
        loss = allowance * tot(
            sp, 0, d, 8, 2, mu, a, b, b * (cut + W + allowance - 1) // D, False
        )
        check(
            ("quadratic", d, mu, cut, allowance),
            S + (cut - m * A) * z - debit - loss,
            m * z,
        )


def weighted(sp, V0):
    """At most two ordinate exponents per positive tuple for a given order."""
    m, W, _v, c, _C = sp
    z = source(sp)[0]
    box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
    J = 2 * tc.count(box, [weight - W])
    L = round(Q(z, J))
    assert V0 > 0 and 0 < L * A < m * n and m + L < B
    cutoff = (m - 1) * A + int(n * L * V0)
    penalty = J * (Q(n, 8) + L**2 * n * V0 / 2)
    assert 0 < cutoff + W + gamma < B
    print("weighted J,L,cutoff", J, L, cutoff)
    return cutoff, penalty


M = lm.SCALE
MOMENT = Q(454, 1000)
U = 4000000


def duals():
    lm.check_moment()  # certifies local rows incl. strict discriminants for all original patterns
    special = {
        (7, (1,) * 6): (345, -800, 1535, 21, 64),
        (7, (2,) * 3): (282, -800, 1535, 31, 391),
        (8, (1,) * 5): (344, -800, 1537, 16, 112),
    }
    margins = []
    used = Counter()
    for r, duals in lm.DUALS.items():
        parts = (
            p
            for m in range(16 - r, -1, -1)
            for p in lm.partitions(m)
            if all(t >= 2 for t in Counter(p).values())
        )
        for part, weights in zip(parts, duals, strict=True):
            m = sum(part)
            if (r, m) in [(4, 12), (6, 9)]:
                ex = 410000000
                assert 3 * (r + m) + 2 * r >= 56
            else:
                ex = 620000000
            used[ex] += 1
            groups = Counter(part)
            indices = range(len(groups))
            d = list(groups.values())
            pairs = [(i, j) for i in indices for j in indices if i <= j]
            if (r, part) in special:
                C, S, T, W, Z = special[r, part]
                weights = (C * 10**6, S * 10**6, T * 10**6, W * 10**6, Z * 10**5, 0)
                c, s, q, w, u, _v = weights
                lam = part[0]
                degree = d[0]
                L = lm.BANDS[r] + (0,) * (m + 2)
                assert len(groups) == 1 and u * 2 * (degree - 1) <= lam * (M + w)
                for a in range(degree + 1):
                    for b in range(min(a, degree - a) + 1):
                        for h in range(r + 1):
                            x = lam * a
                            y = lam * b
                            g = min(
                                x + h + r - L[h + x],
                                x + y + 2 * h + r - 4,
                                m + r + h - L[h],
                            )
                            if h == r:
                                assert g == x + h + r
                            intercept = c + (M + w) * h + u * (a * (a - 1) + b * b)
                            slope = s - M * g
                            assert intercept >= 0 and intercept + slope + q >= 0
                            if -2 * q < slope < 0:
                                assert 4 * q * intercept >= slope * slope, (
                                    r,
                                    part,
                                    a,
                                    b,
                                    h,
                                    g,
                                )
            c, s, q, w = weights[:4]
            cut = 4 + len(pairs)
            charges = list(zip(pairs, weights[4:cut], strict=True))
            evaluations = weights[cut:]
            rhs = (
                c * n
                + q * MOMENT * n
                + w * ((16 - r - m) * D + ex)
                + sum(z * t * D for z, t in zip(evaluations, d))
            )
            for (i, j), z in charges:
                rhs += z * d[i] * (d[j] - (i == j)) * D
            margin = M * ((r + m - 1) * D + A - U - 4) - s * A - rhs
            margins.append((margin // M, r, part, ex))
            if (r, part) in special:
                print("replacement", margins[-1])
    print("dual minimum", min(margins), "patterns", used)
    assert len(margins) == 233 and min(margins)[0] > 0


def retained():
    duals()
    base = hh.specs["linear"]
    alt = specs["linear"]
    small = (64000, 46560, 86272, 8800, 302000)
    assert (lm.N, lm.D, lm.K, M) == (n, D, k, 10**8)
    assert gamma - U > 4 and Q(A, n) ** 2 < MOMENT
    for sp, ex, mu, a, b, allow, marked in [
        (base, 620000000, 48, 3, 2, gamma, False),
        (alt, 410000000, 56, 11, 10, gamma, False),
        (small, 0, 48, 1, 3, gamma - U, False),
        (small, 0, 48, 1, 3, gamma, True),
        (specs["light"], 0, 48, 0, 1, 4, False),
    ]:
        m, W, v, c, C = sp
        assert 0 < 4 * c <= W and C >= 3 * v and max(v, W) < k - 2600
        z, _, S = source(sp)
        assert a * D <= b * (ex + allow)
        cut, penalty = weighted(sp, MOMENT - Q(A, n) ** 2) if marked else (m * A, 0)
        loss = allow * tot(
            sp, 0, 16, 8, 1, mu, a, b, b * (cut + W + allow - 1) // D, False
        )
        check(
            ("retained", m, allow, marked),
            S + (cut - m * A) * z - penalty - loss,
            m * z,
        )
    _, W, v, _, _ = specs["light"]
    light = ceil(4 * L3**3 * pc.ci.second(4, 16, 9, 16, 8, v, W))
    ordinary, large, both = (lm.tail(sp[2], sp[1]) for sp in (base, alt, small))
    high = max(ordinary, large, 2 * both + 13)
    print("retained charges", light, ordinary, large, both, light + high)
    assert light + high == 602753255654021009871739180639129458
    return high


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("A gamma eta", A, gamma, eta)
    hh.local()
    population(retained())
    quadratic()
    linear()
    ordinary()
    print("A, safe errors, first failure floor", A, n - A, n - A + 1)
