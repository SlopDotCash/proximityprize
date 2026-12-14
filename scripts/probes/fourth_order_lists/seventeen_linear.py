"""Regular half-rate deletion for degree 17, weight 8 and last degree 1."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: seventeen_linear.py")


import json
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import pairwise, product
from math import ceil
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import degree_prices_half as dp
else:
    import degree_prices_half as dp


p, h, s, N, D = dp.p, dp.h, dp.s, dp.N, dp.D
lm = p.lm
M, E = 10**10, 600000000
# Minimum grade, gap and moment. The second row only needs lower grade 56.
SCHEMES = ((51, 13500000, Q(45420, 100000)), (56, 12350000, Q(45412, 100000)))
LINEAR = (5120000, 3748800, 6897440, 695200, 24155200)
SMALL = tuple(x // 2 for x in LINEAR)
assert N == 2**30 and D == 2**29 - 1 and LINEAR == dp.L


@cache
def moment_rows():
    """Recheck all partition inequalities, including exceptional cubic and strict diagonals."""
    lm.check_bands()
    rows = json.loads(Path(__file__).with_name("seventeen_linear.json").read_text())
    assert len(rows) == 303
    data = {(r, tuple(part)): weights for r, part, weights in rows}
    catalog = []
    tests = 0
    for r in range(3, 9):
        for m in range(18 - r):
            for part in lm.partitions(m):
                groups = Counter(part)
                if any(t < 2 for t in groups.values()):
                    continue
                assert sum(part) == m and sorted(part) == list(part)
                lam, d = list(groups), list(groups.values())
                ix = range(len(d))
                pairs = [(i, j) for i in ix for j in ix if i <= j]
                weights = data.pop((r, tuple(part)))
                assert all(
                    type(x) is int and (i == 1 or x >= 0) for i, x in enumerate(weights)
                )
                c, z, q, w = weights[:4]
                # The coefficient has ordinate degree at least m.
                mu, U, MOMENT = SCHEMES[int(5 * r + 3 * m >= 56)]
                assert mu <= max(51, 5 * r + 3 * m)
                us, vs = weights[4 : 4 + len(pairs)], weights[4 + len(pairs) :]
                cost = c * N + q * MOMENT * N + w * ((17 - r - m) * D + E)
                cost += sum(v * t * D for v, t in zip(vs, d, strict=True))
                price = list(vs)
                for (i, j), u in zip(pairs, us, strict=True):
                    cost += u * d[i] * (d[j] - (i == j)) * D
                    price[i] += u * (d[j] - (i == j))
                    price[j] += u * (d[i] - (i == j))
                assert all(price[i] <= (M + w) * lam[i] for i in ix)
                catalog.append((M * ((r + m - 1) * D - U - 4) - cost, M - z, r, part))
                tests += local_tests(r, part, d, lam, pairs, c, z, q, w, us, vs)
    assert not data and len(catalog) == 303 and tests == 665099
    print("partition duals, local tests", len(catalog), tests, flush=True)
    return tuple(catalog)


def local_tests(r, part, d, lam, pairs, c, z, q, w, us, vs):
    """Check each allowed contact and minimize the quadratic on [0,1]."""
    tests = 0
    m = sum(part)
    ix = range(len(d))
    band = lm.BANDS[r] + (0,) * (m + 2)
    assert all(i >= j for i, j in pairwise(band))
    states = [
        [(a, b) for a in range(t + 1) for b in range(min(a, t - a) + 1)] for t in d
    ]
    for state in product(*states):
        a = [i for i, j in state]
        b = [j for i, j in state]
        x = sum(lam[i] * a[i] for i in ix)
        y = sum(lam[i] * b[i] for i in ix)
        thresholds = [m - lam[i] * (d[i] - a[i] - b[i]) for i in ix]
        for h0 in range(r + 1):
            top = min(
                x + h0 + r - band[h0 + x],
                x + y + 2 * h0 + r - min(u + band[u] for u in range(h0, h0 + y + 1)),
                m + r + h0 - band[h0],
            )
            assert top >= 0 and (h0 < r or top == x + h0 + r)
            # Cover every integer contact, even away from discontinuities.
            fixed = c + (M + w) * h0
            fixed += sum(
                u * (a[i] * a[j] + b[i] * b[j] - (i == j) * a[i])
                for (i, j), u in zip(pairs, us, strict=True)
            )
            sl = z + sum(vs[i] * a[i] for i in ix)
            for g in range(top + 1):
                intercept = fixed
                if h0 == 0:
                    intercept += sum(
                        u
                        for (i, j), u in zip(pairs, us, strict=True)
                        if i == j and g > thresholds[i]
                    )
                if (r, part) == (6, (3, 3, 3)) and (a[0], b[0], h0, g) == (2, 1, 1, 13):
                    intercept += us[0]
                slope = sl - M * g
                assert intercept >= 0 and intercept + slope + q >= 0
                if -2 * q < slope < 0:
                    assert slope**2 <= 4 * q * intercept
                tests += 1
    return tests


def charge(sp, degree, weight):
    return (
        4
        * (D + 81) ** 3
        * p.pc.ci.second(4, degree, weight + 1, degree, weight, sp[2], sp[1])
    )


def population():
    assert p.L3 == D + 81
    high = charge(LINEAR, 17, 8)
    low = 2 * charge(SMALL, 17, 8) + 14
    existing = charge(LINEAR, 39, 11)
    assert max(low, high) < existing < h.B
    assert max(LINEAR[1:3]) < D + 1 - 2600
    cap = ceil(max(low, high))
    assert cap == 4256121536016157611667414901888778254
    print("ceilings small, large, available", ceil(low), ceil(high), ceil(existing))
    return cap


def small(A, mu, U, MOMENT):
    """Two disjoint small-excess populations use half of each cap."""
    gamma = A - D + 4
    m, W, v, c, C = SMALL
    assert 0 < 4 * c <= W and C >= 3 * v and 0 < gamma - U < gamma < D
    z, t, u = s.dimensions(W, v, c, C)
    R = s.rank(m, W, v, c, C)
    S = m * A * z - D * t + u - N * R
    V = MOMENT - Q(A, N) ** 2
    assert V > 0
    out = []
    with (
        patch.multiple(h, A=A, alpha=Q(A, N), gamma=gamma),
        patch.multiple(p, A=A, delta=A - D, gamma=gamma),
    ):
        assert p.source(SMALL) == (z, R, S)
        for gap, var in ((U, 0), (0, V)):
            cutoff, debit = p.weighted(SMALL, var) if var else (m * A, 0)
            loss = h.loss(SMALL, (17, 8, 1, mu), allowance=gamma - gap, cutoff=cutoff)
            margin = S + (cutoff - m * A) * z - debit - loss
            out.append(margin // (m * z))
    print("grade, non-tight, tight", mu, *out, flush=True)
    assert min(out) > 0
    return tuple(out)


@cache
def tail_data(mu):
    """Return the signed comparison as an affine function of A and gamma."""
    m, W, v, c, C = LINEAR
    J = 125000
    I, b = 5503000, 28250
    z, t, u = s.dimensions(W, v, c, C)
    tail = W - 8 * J, v - 17 * J, c - J, C - mu * J
    assert min(tail) > 0 and tail[-1] >= 3 * tail[1] and tail[0] >= 4 * tail[2]
    y, t1, u1 = s.dimensions(*tail)
    assert 0 < y < z and I > (J + b) * 25
    # extra cut t+17i <= v duplicates total degree, hence exact sum of counts.
    sumz = p.tot(LINEAR, J, 17, 8, 1, mu, 0, 1, v, True)
    assert J * y <= sumz <= J * z

    def cost(g):
        return s.rank(I - b * g, W, v, c, C) - s.rank(I - (b + J) * g, *tail)

    worst, g = max((cost(g), g) for g in range(26))
    derivative = J * y - b * (z - y)
    assert derivative > 0
    # L0 Z - cost0 - gamma Sum Zj - LJ ZJ + costJ - n worst
    fixed = -D * (t - t1) + u - u1 - N * worst + (17 * D - 8 + E) * derivative
    assert J * y // (z - y) >= 28330
    return fixed, I * (z - y), derivative - sumz, m * z, g


def audit_ranks():
    """Compare accelerated and direct ranks at the limiting contact."""
    _, W, v, c, C = LINEAR
    for step, mu in ((0, 51), (125000, 64), (125000, 65)):
        args = (
            5503000 - (28250 + step) * 14,
            W - 8 * step,
            v - 17 * step,
            c - step,
            C - mu * step,
        )
        assert s.rank(*args) == h.tc.rank(*args[:4], ((3, 2, args[4]),))[2]


def verify(*targets):
    """Replay the regular cell for each requested agreement count."""
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    rows = moment_rows()
    cap = population()
    with patch.object(h.tc, "count", dp.cached_counter()):
        tail = {mu: tail_data(mu) for mu in range(51, 68)}
        for A in targets or (723120000, 723060000):
            assert D + 1 < A <= N and 6 * A >= N and 10 * (A - D - 1) >= N
            minimum = min(((k + t * A) // M, r, part) for k, t, r, part in rows)
            print("A", A, "minimum moment margin and case", minimum)
            assert minimum[0] > 0
            small_margins = tuple(small(A, *scheme) for scheme in SCHEMES)
            margins = []
            for mu, (fixed, scale, coef, den, g) in tail.items():
                net = fixed + A * scale + (A - D + 4) * coef
                margins.append((net // den, mu, g))
            print("minimum signed floor and case", min(margins))
            assert min(margins)[0] > 0
            expected = {
                723120000: (1295737, ((67786, 54296), (61182, 42968)), (57080, 65, 14)),
                723060000: (470525, ((8955, 15956), (2324, 4618)), (5494, 65, 14)),
            }
            if A in expected:
                assert (minimum[0], small_margins, min(margins)) == expected[A]
    return cap


if __name__ == "__main__":
    verify()
    audit_ranks()
