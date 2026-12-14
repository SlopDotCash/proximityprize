"""Exact stopped-rank comparisons and half-rate population in stopped-half.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: stopped_half.py")


from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import ceil
from types import SimpleNamespace
from unittest.mock import patch

if __package__:
    from . import stronger_linear_half as prior
    from .triangular_profiles import dimensions
else:
    import stronger_linear_half as prior
    from triangular_profiles import dimensions

A = 723237755
n, D, k, B = prior.n, prior.D, prior.k, prior.B
specs, tc = prior.specs, prior.tc
gamma = A - D + 4
eta = prior.gb.ci.fi.gamma(A, D) + 8
alpha = Q(A, n)


def loss(sp, cell, excess=0, slope=None, allowance=None, cutoff=None, steps=0):
    """Full width cost, or the cost through a positive step inclusive."""
    d, w, q, mu = cell
    m, W = sp[:2]
    if allowance is None:
        allowance = gamma
    if cutoff is None:
        cutoff = m * A
    if slope is None:
        slope = Q(6 * (allowance + excess) // D, 6)
    assert 0 < 4 * q <= w <= 4 * d and mu >= 3 * d and 0 < allowance < D
    assert 0 <= slope * D <= allowance + excess and 0 < cutoff + W + allowance < B
    a, b = slope.as_integer_ratio()
    count = prior.tot(
        sp, steps, d, w, q, mu, a, b, b * (cutoff + W + allowance - 1) // D, steps > 0
    )
    return allowance * count


def compare(sp, cell, excess=0, slope=None, allowance=None, variance=None, missing=0):
    """Whole-chain test with uniform or minimum-norm site orders."""
    m = sp[0]
    z, rank, S = prior.source(sp)
    if allowance is None:
        allowance = gamma
    assert 0 <= missing < n and (not missing or variance is None)
    S += missing * rank
    cutoff, debit = prior.weighted(sp, variance) if variance else (m * A, 0)
    margin = (
        S
        + (cutoff - m * A) * z
        - debit
        - loss(sp, cell, excess, slope, allowance, cutoff)
    )
    prior.check((m, cell, excess, allowance, variance), margin, m * z)


def stopped(key, cell, high, J, E, slope, V, K):
    """Apply a single alternative to the whole regular population of the product."""
    sp = specs[key]
    d, w, q, mu = cell
    assert mu == 3 * d <= high and 0 < E < D and K > 0 and V > 0
    compare(sp, cell, E, slope)
    compare(sp, (d, w, q, high + 1))
    compare(sp, cell, variance=V)
    terminal_band(sp, cell, high, J, E, V, K, 9 if d == 11 else None)


def terminal_band(sp, cell, high, J, E, V, K, center=None):
    """Low variance, exact degree, grade in [mu, high], excess in [0, E]."""
    m, W, v, c, C = sp
    d, w, q, mu = cell
    assert 3 * d <= mu <= high and min(J, E, V, K) > 0
    z, _, S = prior.source(sp)
    T = m * z
    cost = loss(sp, cell, steps=J)
    W1, v1, c1 = W - J * w, v - J * d, c - J * q
    assert min(v1, W1, c1) > 0 and C - J * high >= 3 * v1
    # All triangular orders are at most 5*v1. At one larger threshold
    # the rank recovers their sum, which must equal the total moment.
    tilt = ((3, 2, C - J * high),)
    z1, t1, _ = dimensions(SimpleNamespace(W=W1, v=v1, c=c1), tilt)
    last = 5 * v1 + 1
    assert tc.rank(last, W1, v1, c1, tilt)[2] == last * z1 - t1
    base = d * D - w + gamma
    H = Q(base, A)
    if center is None:
        center = H

    def terminal(e):
        # Enlarge the source using the smallest possible grade reduction.
        cutoff = m * A - J * (base + e) + W1
        board = SimpleNamespace(v=min(v1, cutoff // D), W=W1, c=c1)
        assert board.v >= 0
        count, moment, _ = dimensions(board, ((3, 2, C - J * mu),))
        return cutoff * count - D * moment

    F0, FE = terminal(0), terminal(E)
    lam = Q(n * (F0 - FE), T * E)
    assert lam > 0

    def minimum(g):
        # Restrict the local image using the largest grade reduction in this case.
        order = m - J * g
        rank = (
            tc.rank(order, W1, v1, c1, ((3, 2, C - J * high),))[2] if order > 0 else 0
        )
        point = max(0, min(1, alpha - lam * (g - center) / (2 * K)))
        return (
            Q(n * rank + S - cost - F0, T)
            + lam * (point * (g - center) + alpha * (center - H))
            + K * ((point - alpha) ** 2 - V)
        )

    value, g = min((minimum(g), g) for g in range(1 + ceil(Q(m, J))))
    print("terminal", cell, "limiting contact", g, "normalized", value // 1, flush=True)
    assert value > 0


def ordinary(seventh=None):
    assert 0 < 2 * (3 * A - 4 * D + 8) <= eta < gamma < D and gamma > 16000000
    assert max(A, 2 * D) + D <= 4 * D - 11 and 3 * D < 4 * D - 11
    assert prior.h.caps == (28, 26, 23, 20, 16, 10, 3)
    light, middle, linear = (specs[key] for key in ("light", "middle", "linear"))
    compare(light, (3, 12, 2, 9))
    compare(light, (4, 12, 1, 12))
    compare(light, (1, 4, 1, 3), allowance=4)
    compare(middle, (2, 8, 2, 6), allowance=eta)
    gap = 16000000
    extra = D - 4 + 4 * (A - gap) - 3 * D
    for w, e in [(9, extra + 5 * (D - 4 - gap) + 9), (10, extra + 10)]:
        compare(middle, (3, w, 2, 15), allowance=gamma - gap)
        compare(middle, (3, w, 2, 15), e)
    compare(middle, (40, 4, 1, 120))
    for w, d in enumerate(prior.h.caps[:4], 4):
        compare(linear, (d + 1, w, 1, 3 * (d + 1)), slope=seventh if w == 7 else None)
    compare(linear, (5, 10, 1, 15))
    compare(linear, (4, 10, 1, 15), D)
    compare(linear, (12, 9, 1, 36))


def degree_ten():
    """Leading coefficient comparison on the degree-ten part of weight eight or nine."""
    sp = specs["linear"]
    E, l = 965000000, 2560
    compare(sp, (10, 9, 1, 36), E, Q(15, 7))
    m, W, v, c, C = sp
    z, r, S = prior.source(sp)
    assert 0 < E < 2 * D and 3 * gamma >= D and 10 * D - 9 > 7 * A
    early = prior.tot(sp, l, 10, 9, 1, 48, 2, 1, m * A // D, True)
    rho = Q(tc.rank(m + 12 * l, W, v, c, ((3, 2, C),))[2] - r, 12 * l)
    assert 0 < rho <= z and 0 < early <= min(l * z, 2 * l * rho)
    save = 10 * D - 9 + gamma - 7 * A + E
    tail = gamma * prior.tot(
        sp, l, 10, 9, 1, 36, 1, 3, 3 * (m * A + l * save + W + gamma - 1) // D, False
    )
    prior.check(
        "degree ten marked", S - tail + (save - gamma) * early - 2 * l * rho * E, m * z
    )


def quadratic():
    """Check both coefficients of the variance estimate at the new target."""
    V = Q(1, 2000)
    gap = 9000000
    c0 = (3 * A + 7) // 8
    base = 2 * D - 8 + gamma - (3 * A + 1) // 2
    assert 1 - Q(3, 2) * alpha < 0 < 1 - Q(4, 3) * alpha and D - c0 - Q(3, 8) * A < 0
    t = n // 2
    assert 3 * t // 2 == Q(4, 3) * t + Q(n, 12)
    a = Q(base + 12 * (D - c0) + t - gap - alpha * (Q(3 * n * 12, 8) + 3 * t // 2), n)
    b = 1 - Q(5, 4) * alpha
    assert a > 0 and b > 0 and a * a > V * Q(225, 16) and 2 * a * b > V * Q(105, 4)
    print("covariance", a, b)
    compare(specs["adaptive"], (12, 8, 2, 40), allowance=gamma - gap)
    compare(specs["adaptive"], (12, 8, 2, 40), variance=V)


def deletion(seventh=None):
    ordinary(seventh)
    degree_ten()
    prior.hh.local()
    quadratic()
    stopped(
        "linear", (17, 8, 1, 51), 55, 204800, 140000000, Q(3, 5), Q(1, 20000), 126000000
    )
    stopped(
        "adaptive", (15, 8, 2, 45), 49, 15360, 140000000, Q(3, 5), Q(1, 20000), 55000000
    )
    stopped(
        "linear",
        (11, 9, 1, 33),
        44,
        179200,
        505000000,
        Q(9, 7),
        Q(13, 100000),
        85000000,
    )


MOMENT = Q(454, 1000)
GAP = 5500000
# Minimum grade, excess threshold, additional slope.
BANDS = (
    (48, 755000000, Q(5, 3)),
    (56, 590000000, Q(10, 7)),
    (57, 455000000, Q(37, 31)),
)


def check_local(r, part, weights):
    """Check the local quadratic and sum its charges, including strict diagonal gains."""
    lm = prior.lm
    M = lm.SCALE
    m = sum(part)
    grade = max(48, 3 * (r + m) + 2 * r)
    _, excess, _ = max(row for row in BANDS if row[0] <= grade)
    groups = Counter(part)
    d = list(groups.values())
    lam = list(groups)
    idx = range(len(d))
    pairs = [(i, j) for i in idx for j in idx if i <= j]
    assert all(x >= 0 for i, x in enumerate(weights) if i != 1)
    c, s, q, w = weights[:4]
    cut = 4 + len(pairs)
    charges = list(zip(pairs, weights[4:cut], strict=True))
    ev = weights[cut:]
    price = list(ev)
    rhs = (
        c * n
        + q * MOMENT * n
        + w * ((16 - r - m) * D + excess)
        + sum(z * t * D for z, t in zip(ev, d, strict=True))
    )
    for (i, j), z in charges:
        rhs += z * d[i] * (d[j] - (i == j)) * D
        price[i] += z * (d[j] - (i == j))
        price[j] += z * (d[i] - (i == j))
    assert all(z <= (M + w) * t for z, t in zip(price, lam, strict=True))
    margin = M * ((r + m - 1) * D + A - GAP - 4) - s * A - rhs
    band = lm.BANDS[r] + (0,) * (m + 2)
    states = [
        [(a, b) for a in range(t + 1) for b in range(min(a, t - a) + 1)] for t in d
    ]
    for state in product(*states):
        a = [v[0] for v in state]
        b = [v[1] for v in state]
        x = sum(lam[i] * a[i] for i in idx)
        y = sum(lam[i] * b[i] for i in idx)
        thresholds = [m - lam[i] * (d[i] - a[i] - b[i]) for i in idx]
        for h in range(r + 1):
            top = min(
                x + h + r - band[h + x],
                x + y + 2 * h + r - min(u + band[u] for u in range(h, h + y + 1)),
                m + r + h - band[h],
            )
            assert top >= 0
            if h == r:
                assert top == x + h + r
            tests = {top}
            if h == 0:
                tests.update(t for t in thresholds if t < top)
            for g in tests:
                intercept = c + (M + w) * h
                for (i, j), z in charges:
                    bonus = i == j and h == 0 and g > thresholds[i]
                    intercept += z * (
                        a[i] * a[j] + b[i] * b[j] - (i == j) * a[i] + bonus
                    )
                slope = s - M * g + sum(a[i] * ev[i] for i in idx)
                assert intercept >= 0 and intercept + slope + q >= 0
                if -2 * q < slope < 0:
                    assert slope * slope <= 4 * q * intercept
    return margin // M, r, part, excess


def duals():
    lm = prior.lm
    assert (lm.N, lm.D, lm.K, lm.SCALE) == (n, D, k, 10**8)
    lm.check_bands()
    replacements = {
        (7, (1,) * 6): (345000000, -800000000, 1535000000, 21000000, 6400000, 0),
        (7, (2,) * 3): (282000000, -800000000, 1535000000, 31000000, 39100000, 0),
        (8, (1,) * 5): (344000000, -800000000, 1537000000, 16000000, 11200000, 0),
        (8, (1,) * 4): tuple(
            Q(x, 10)
            for x in (50072996071, -145660714286, 116785714286, 5000, 162500000, 0)
        ),
        (4, (1,) * 4 + (2,) * 4): tuple(
            Q(x, 10)
            for x in (
                50074175101,
                -146207417582,
                118672161172,
                5000,
                83333333,
                66666667,
                270833333,
                0,
                0,
            )
        ),
    }
    margins = []
    for r, rows in lm.DUALS.items():
        parts = (
            p
            for m in range(16 - r, -1, -1)
            for p in lm.partitions(m)
            if all(t >= 2 for t in Counter(p).values())
        )
        for part, weights in zip(parts, rows, strict=True):
            margins.append(check_local(r, part, replacements.pop((r, part), weights)))
    assert not replacements and len(margins) == 233 and min(margins)[0] > 0
    print("duals", len(margins), min(margins), flush=True)


def retained(missing=0):
    duals()
    base = prior.hh.specs["linear"]
    alt = specs["linear"]
    small = tuple(i // 10 for i in base)
    assert gamma - GAP > 4 and alpha**2 < MOMENT
    for sp in (base, small):
        _m, W, v, c, C = sp
        assert 0 < 4 * c <= W and C >= 3 * v and max(v, W) < k - 2600
    cell = (16, 8, 1, 48)
    for mu, excess, slope in BANDS:
        compare(alt, (16, 8, 1, mu), excess, slope, missing=missing if mu == 57 else 0)
    compare(base, cell, allowance=gamma - GAP)
    compare(small, cell, variance=MOMENT - alpha**2)
    compare(specs["light"], cell, allowance=4)
    _, W, v, _, _ = specs["light"]
    light = ceil(4 * prior.L3**3 * prior.pc.ci.second(4, 16, 9, 16, 8, v, W))
    ordinary_cost, large, tight = (
        prior.lm.tail(sp[2], sp[1]) for sp in (base, alt, small)
    )
    high = max(large, ordinary_cost + tight + 13)
    print("retained charges", light, ordinary_cost, large, tight, light + high)
    assert light + high == 602753255654021009871739180639129458
    return high


def adjacent():
    """At one fewer agreement the fixed grade-57 full-chain test fails."""
    sp = specs["linear"]
    z, _, S = prior.source(sp)
    m = sp[0]
    mu, excess, slope = BANDS[-1]
    margin = S - m * z - loss(sp, (16, 8, 1, mu), excess, slope, gamma - 1, m * (A - 1))
    print("grade 57 at A-1", margin)
    assert margin <= 0


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("A gamma eta", A, gamma, eta)
    # The shared source and population routines read these module parameters.
    with patch.multiple(prior, A=A, delta=A - D, gamma=gamma, eta=eta):
        prior.population(retained())
        adjacent()
        deletion()
    print("A, safe errors, first failure floor", A, n - A, n - A + 1)


if __name__ == "__main__":
    main()
