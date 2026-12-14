"""Weight-nine linear comparisons by grade and height. See height-bands-half.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: height_bands_half.py")


from fractions import Fraction as Q
from functools import cache
from math import ceil
from types import SimpleNamespace
from unittest.mock import patch

if __package__:
    from . import stopped_half as h
else:
    import stopped_half as h

p, n, D = h.prior, h.n, h.D
LINEAR = (5120000, 3748800, 6897440, 695200, 24155200)
# Upper excess (millions), width slope, penalty (millions), centres (hundredths).
TWELVE = (
    (250, Q(1, 3), 70, (950, 950)),
    (500, Q(4, 5), 60, (990, 990)),
)
ELEVEN = (
    (100, Q(1, 3), 70, (880, 880, 880, 890, 916)),
    (200, Q(1, 2), 70, (890, 890, 890, 898, 920)),
    (350, Q(2, 3), 70, (900, 900, 900, 905, 928)),
    (550, Q(9, 10), 70, (914, 914, 914, 918, 939)),
    (800, Q(4, 3), 70, (935, 935, 935, 943, 961)),
    (1030, Q(9, 5), 70, (974, 974, 974, 976, 981)),
)


@cache
def ranks(d, high, J):
    """Terminal local ranks are independent of agreement count and excess."""
    m, W, v, c, C = LINEAR
    W, v, c, C = W - 9 * J, v - d * J, c - J, C - high * J
    assert min(W, v, c) > 0 and C >= 3 * v
    tilt = ((3, 2, C),)
    z, t, _ = h.dimensions(SimpleNamespace(W=W, v=v, c=c), tilt)
    last = 5 * v + 1
    assert h.tc.rank(last, W, v, c, tilt)[2] == last * z - t
    return tuple(
        h.tc.rank(order, W, v, c, tilt)[2] if (order := m - J * g) > 0 else 0
        for g in range(1 + ceil(Q(m, J)))
    )


def band(d, low, high, J, lo, hi, slope, V, K, center):
    """Extend stopped_half.terminal_band to an arbitrary excess interval."""
    m, W, v, c, C = LINEAR
    assert 3 * d <= low <= high and 0 <= lo < hi and min(J, V, K) > 0
    z, _, S = p.source(LINEAR)
    T = m * z
    cost = h.loss(LINEAR, (d, 9, 1, low), excess=lo, slope=slope, steps=J)
    B = d * D - 9 + h.gamma
    W, v, c, C = W - 9 * J, v - d * J, c - J, C - low * J

    def terminal(e):
        cutoff = m * h.A - J * (B + e) + W
        board = SimpleNamespace(v=min(v, cutoff // D), W=W, c=c)
        assert board.v >= 0
        z1, t1, _ = h.dimensions(board, ((3, 2, C),))
        return cutoff * z1 - D * t1

    left, right = terminal(lo), terminal(hi)
    lam = Q(n * (left - right), T * (hi - lo))
    assert lam > 0
    H = Q(B + lo, h.A)

    def site(g, r):
        x = max(0, min(1, h.alpha - lam * (g - center) / (2 * K)))
        return (
            Q(n * r + S - cost - left, T)
            + lam * (x * (g - center) + h.alpha * (center - H))
            + K * ((x - h.alpha) ** 2 - V)
        )

    value, g = min((site(g, r), g) for g, r in enumerate(ranks(d, high, J)))
    print("band", d, low, high, lo, hi, "contact", g, "margin", value // 1, flush=True)
    assert value > 0
    return value


def degree(d, highs, J, rows, slope, V, *, tighten=False):
    E = rows[-1][0] * 10**6
    assert d == 11 or (d == 12 and E < D)
    h.compare(LINEAR, (d, 9, 1, 3 * d), E, slope)
    grade_support = LINEAR if d == 11 and not tighten else (*LINEAR[:4], 24055200)
    assert grade_support[-1] >= 3 * LINEAR[2]
    h.compare(grade_support, (d, 9, 1, highs[-1] + 1))
    h.compare(LINEAR, (d, 9, 1, 3 * d), variance=V)
    results = []
    lo = 0
    for end, width, penalty, centers in rows:
        hi = end * 10**6
        low = 3 * d
        for high, center in zip(highs, centers, strict=True):
            results.append(
                band(d, low, high, J, lo, hi, width, V, penalty * 10**6, Q(center, 100))
            )
            low = high + 1
        lo = hi
    return results


def weight_nine():
    """Use inside the half-rate agreement patch. Handle all d >= 12 before d = 11."""
    if not __debug__:
        raise RuntimeError("Enable assertions for the certificate")
    assert (h.k, n, D) == (2**29, 2**30, 2**29 - 1)
    assert p.A == h.A and D < h.A < n and h.alpha == Q(h.A, n)
    assert p.gamma == h.gamma == h.A - D + 4
    assert p.specs["linear"] == h.specs["linear"] == LINEAR
    m, W, v, c, C = LINEAR
    assert 0 < 4 * c <= W <= v < h.k - 2600 and 3 * v <= C
    assert (
        max(m + 50000, v + 2 * W + 1, C, v * D, m * h.A + W + h.gamma + 8000 * 20 * n)
        < h.B
    )
    results = degree(12, (43, 46), 180000, TWELVE, Q(5, 4), Q(1, 8500))
    results += degree(11, (36, 39, 42, 45, 48), 160000, ELEVEN, Q(9, 4), Q(1, 3700))
    assert len(results) == 34
    print("agreements, minimum stopped floor", h.A, min(results) // 1, flush=True)
    return min(results)


def replay(t):
    gamma = t - D + 4
    print("agreements", t, flush=True)
    with (
        patch.multiple(h, A=t, gamma=gamma, alpha=Q(t, n)),
        patch.multiple(p, A=t, gamma=gamma, delta=t - D),
    ):
        return weight_nine()


if __name__ == "__main__":
    for target in (723198750, 723206598, 723210000):
        replay(target)
