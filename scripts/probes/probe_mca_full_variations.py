"""Reproduce mca-full-variations.md with integer and rational arithmetic.

The two negative controls keep all profiles and site choices fixed.
Run with python3 -B scripts/probes/probe_mca_full_variations.py.
"""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement
from math import ceil

import probe_mca_derivative_products as dp
from probe_mca_derivative_products import (
    B,
    D,
    dot,
    k,
    maximum,
    mix,
    n,
    plus,
    projected,
    scale,
)

if not __debug__:
    raise RuntimeError("assertions required")
A = 728960000
H = 6469
gamma = A - D
tau = Q(n * k, A)
c2 = 3 * tau * tau + 2 * tau + 1
C = 4 * k**3 + 2 * c2
P = H, 146, 62, 184, 34, 57
small = (999, 27, 8)
height = 999
# w, first, last, Newton, m,H,V,W,L,F
profiles = [
    (3, 1, 13, 1, 4000, 35000000, 5440, 2560, 660, 6840),
    (3, 14, 27, 0, 4000, 100000000, 5440, 3100, 760, 0),
    (4, 2, 15, 1, 4000, 35000000, 5440, 2560, 660, 6840),
    (4, 16, 27, 0, 4000, 35000000, 5440, 2800, 750, 0),
    (5, 2, 15, 1, 4000, 35000000, 5440, 2560, 660, 6840),
    (5, 16, 27, 0, 3500, 15000000, 4760, 2397, 735, 0),
    (6, 2, 15, 1, 1100, 1500000, 1496, 616, 158, 0),
    (6, 16, 27, 0, 2000, 2700000, 2720, 1220, 360, 0),
    (7, 3, 11, 0, 2500, 5000000, 3400, 1225, 500, 0),
    (8, 3, 11, 0, 2500, 5000000, 3400, 1225, 500, 0),
]


@cache
def f(P, q=0):
    h, v, w, l, cut = P
    args = (h, v, w, l, None, cut or None)
    if q > 0:
        return dp.br.rank(q, *args)
    assert q in (0, -1)
    return dp.br.moments(*args)[-q]


def records(
    w, lo, hi, nt, m, H, V, W, L, F, *, marks=A, theta_drop=0, intercept_drop=0
):
    """Yield shape and site data, followed by the margin and its slope in A."""
    P = H, V, W, L, F
    N, J = f(P), f(P, -1)
    for d in range(lo, hi + 1):
        for ell in range(1, w // 3 + 1):
            for cut in range(max(d, 2 * ((w + 2) // 3)), d + w + 1) if F else (0,):
                for h in (height, d):
                    C = H - h, V - d, W - w, L - ell, F - cut
                    assert C[0] >= C[1] and min(C) >= 0
                    K, T = f(C), f(C, -1)
                    M = N - K
                    if h == height:
                        u = K // M - theta_drop
                    assert 0 < M and 0 < u * M <= K
                    common = w, d, ell, cut, h, N, J, K, T, u
                    if not nt:
                        z = max(4, d)
                        b = m + (u * (735 * z + 450) + 500) // 1000 - intercept_drop
                        gain = (
                            M * (b * marks - u * (marks - D))
                            + (K - u * M) * D * z
                            - D * (J - T)
                        )
                        for r in range(d + w + 1):
                            q = b - u * r
                            assert q > r and b > u
                            R, S = f(P, q), f(C, q - r)
                            yield common + (r, b, R, S, gain - n * (R - S), M * (b - u))
                        continue
                    for lam in range(d - (w + 2) // 3 + 1):
                        b = m + (
                            u * lam
                            if w == 3 and lam < 5 and (d, lam) != (11, 4)
                            else 4 * u * lam // 5
                            if w == 3
                            else 3 * u * lam // 4
                        )
                        for t in range(lam + 1):
                            q = b - u * t
                            v = q - t - round(Q(735 * (d - lam), 1000))
                            R, S = f(P, q), f(C, v)
                            s = f(C, v + 1) - S
                            assert 0 < v <= q and 0 < s < K
                            gain = (
                                M * b * marks
                                + (K - u * M) * D * lam
                                - D * (J - T)
                                - n * (R - S - (q - v - t) * s)
                            )
                            for j in [1] if w == 3 else range(2, min(w, d - lam) + 1):
                                room = min(d - j, cut - 2 * j if F else d) - lam
                                if room < 0:
                                    continue
                                extra = min(
                                    K * cost - n * s * x
                                    for x, cost in dp.g.tab(w, j, room)
                                )
                                yield common + (
                                    lam,
                                    t,
                                    j,
                                    b,
                                    R,
                                    S,
                                    s,
                                    gain + extra,
                                    M * b,
                                )


# H per m, minimum h,d,e, multiplicity, charge body (last entry for e 54-58 and 59-62)
tests = [
    (20, 1000, 1, 3, 13, (H, 146, 9)),
    (150, 1, 28, 3, 6, (999, 146, 9)),
    (150, 3, 3, 9, 7, (999, 27, 9)),
    (300, 3, 12, 7, 2, small),
    (150, 4, 4, 10, 14, (H, 146, 15)),
    (150, 6, 6, 16, 35, (H, 146, 31)),
    (46, 4500, 11, 32, 52, (H, 146, 53)),
    (50, 4500, 18, 54, 56, (H, 146, 58, 184, 34, 57)),
    (52, 4500, 20, 59, 57, P),
    (50, 11, 11, 32, 46, (4500, 146, 53)),
    (50, 18, 18, 54, 54, (4500, 146, 58, 184, 34, 57)),
    (50, 20, 20, 59, 54, (4500, 146, 62, 184, 34, 57)),
]


def primary():
    assert (108 * A - 1) // D == 146
    s = dp.costs(62, 17, 34, 28, 57, m=108, V=146, Fcap=184)
    N, J, R = tuple((H + 1) * a - b for a, b in zip(*s))
    net = 108 * A * N - D * J - n * R
    assert net == 14191307969902
    assert net - 23 * 108 * N > 0
    assert net - 24 * 108 * N == -439248767186
    print("primary", N, J, R, net)


def get(i):
    """Upper bound the coefficient dimensions lost while dividing the system."""
    hh, h, d, e, mu, _b = tests[i]
    m = 4000
    a, v, w, l, f = m * hh, (m * A - 1) // D, 2280, 600, 6840
    p = (a, v, w, l, None, f)
    N, J = dp.br.moments(*p)
    R = dp.br.rank(m, *p)
    net = m * A * N - D * J - n * R
    limit = min(a // h, v // d, w // e, l)
    spent = 0
    for t in range(1, limit + 1):
        y = (m * A - 1 - t * d * D - (t - 1) * gamma) // D
        spent += dp.debt(
            a - t * h, y, w - t * e, l - t, f - t * max(d, 2 * ((e + 2) // 3))
        )
    margin = net - gamma * ((mu - 1) * N + spent)
    assert margin > 0
    print("row", i + 1, N, J, R, spent, margin)
    return a, v, w, f, (w + l) // 2, w


def unit(b, u, mu, graph, *, marks=A, surface_factor=c2):
    a, d, w = b[:3]
    assert a > d > w + 2 and 7 * a < k and k * (a - 1) >= n - marks + 1
    base = a, d, w + 2
    U = u[:3]
    dp.chamber(U)
    e1, e2, e3 = (1, 0, 0), (0, 1, 0), (0, 0, 1)

    def row(x, y):
        return tuple(mix(t, x, y, base, base) for t in (e1, e2, e3))

    m = row(U, base)
    extra = scale(surface_factor, plus(scale(2, m), row(U, U)))
    if graph:
        if len(b) == 6:
            dp.recurrence(b)
        ans = scale(Q((k + 4) ** 3, mu), projected(b, u[: len(b)]))
    else:
        ans = scale(Q(4 * k**3, mu), m)
    return plus(ans, extra + (0,) * (len(b) - 3))


def lower(a=H, d=146, w=64, *, marks=A):
    tau = Q(n * k, marks)
    c2 = 3 * tau * tau + 2 * tau + 1
    C = 4 * k**3 + 2 * c2
    p0 = (d * (2 * tau + 1), (a - d) * (2 * tau + 1), 0)
    p1 = scale(
        c2, (2 * d * w - w * w, 2 * w * (a - d), d * (2 * a - d) - 2 * a * w + w * w)
    )
    p2 = scale(
        C / 8,
        (
            6 * w * w * (2 * d - w),
            12 * w * w * (a - d),
            12 * w * (2 * a * d - d * d) - 18 * a * w * w + 7 * w**3,
        ),
    )
    return maximum(p0, p1, p2)


def frozen(marks=A):
    return ceil(dot(small, dp.vec(small, small, marks)))


def fee(w, lo, d, nt, m, a, v, r, l, f, *, marks=A):
    if w < 6:
        y = (1996, 2 * d - 2, 5) if w == 5 else (998, d - 1, w - 2)
        p = (a + 998 * l, v + (d - 1) * l, r + (w - 3) * l)
        assert y[0] > y[1] > y[2] and (y[0] - 1) * k >= n - marks + 1
        value = dp.g.section(y, p)
    else:
        b = 999, d, w
        value = ceil(dot(b, dp.vec(b, (a, v, r), marks)))
    return value + nt * 2 * (2 * k - 1) * 27 * 999


def solve():
    primary()
    prices = []
    for i, (*_, mu, b) in enumerate(tests):
        u = get(i)
        p = unit(b, u, mu, i >= 4)
        assert min(p) > 0
        prices.append(p)
        print("units", i + 1, *map(ceil, p))
    r = maximum(lower(), *prices[:6])
    print("pool", *map(ceil, r))
    fees = [fee(*t) for t in profiles]
    print("fees", frozen(), *fees)
    allcases = []
    for e, offset in [(0, 0)] + [(e, o) for e in range(32, 63) for o in (0, 3)]:
        if e:
            i = 6 if e <= 53 else 7 if e <= 58 else 8
            p = prices[i + offset]
            b = tests[i][-1]
        else:
            p = (0, 0, 0)
            b = (0, 0, 0)
        base = ceil(
            1000 * H
            + dot(P[:2], maximum(r[:2], p[:2]))
            + e * p[2]
            + (62 - e) * r[2]
            + dot(p[3:], b[3:])
        )
        for t in range(3):
            for inds in combinations_with_replacement(range(len(fees)), t):
                z = sum(profiles[j][0] for j in inds)
                if z > min(8, 62 - e):
                    continue
                total = base + frozen() + sum(fees[j] for j in inds)
                allcases.append((total, e, inds, offset))
    for lo, hi in [(0, 0), (32, 53), (54, 58), (59, 62)]:
        rows = [x for x in allcases if lo <= x[1] <= hi]
        print("max", lo, hi, len(rows), max(rows))
    print("result", len(allcases), max(allcases), B - max(allcases)[0])
    assert len(allcases) == 1269
    assert max(allcases) == (153558060003172734384251955267316487408, 54, (9,), 0)
    assert B - max(allcases)[0] == 537127618785922044570199259585037077
    assert n + 1 - A == 344781825


def terminal():
    counts = []
    minima = []
    control = None
    for prof in profiles:
        values = []
        for row in records(*prof):
            value, slope = row[-2:]
            assert value > 0 and slope > 0
            values.append(value // slope)
            if control is None or value - 402 * slope < control[-2] - 402 * control[-1]:
                control = row
        counts.append(len(values))
        minima.append(min(values))
        print("terminal", *prof[:3], len(values), min(values), flush=True)
    print("comparisons", sum(counts))
    assert sum(counts) == 41820
    assert minima == [
        97145,
        171628,
        4282,
        26406,
        217777,
        8664,
        174795,
        401,
        17573,
        429636,
    ]
    assert control[:5] == (6, 16, 1, 0, 16)
    assert control[-2] - 401 * control[-1] == 2353273154489606950
    assert control[-2] - 402 * control[-1] == -13007046310734323106


if __name__ == "__main__":
    solve()
    terminal()
