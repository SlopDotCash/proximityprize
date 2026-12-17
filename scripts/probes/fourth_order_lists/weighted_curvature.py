"""Spaced triangular orders for the two half-rate weight-eight branches."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: weighted_curvature.py")


from contextlib import contextmanager
from fractions import Fraction as Q
from unittest.mock import patch

if __package__:
    from . import deep_cubic_half as deep
    from . import split_covariance_half as cov
    from .graded_hit_orders import weight
else:
    import deep_cubic_half as deep
    import split_covariance_half as cov
    from graded_hit_orders import weight

h, p, N, D = cov.h, cov.p, cov.n, cov.D
ADAPTIVE = (96000, 69216, 129408, 9216, 453024)
RETAINED = (320000, 234300, 431090, 43450, 1509700)
BANDS = ((11, 17800000, 61), (12, 14000000, 47), (13, 11000000, 38), (14, 8000000, 31))
GAP, MOMENT, EXCESS = 13700000, Q(45408, 100000), 10**9


@contextmanager
def parameters(t):
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks")
    g = t - D + 4
    assert (N, h.k, D) == (2**30, 2**29, 2**29 - 1)
    assert D < t < N and 0 < g < D and N * N - 14 >= N * (t - D)
    with (
        patch.multiple(h, A=t, gamma=g, alpha=Q(t, N)),
        patch.multiple(p, A=t, gamma=g, delta=t - D),
    ):
        yield


def support(sp):
    m, W, v, c, C = sp
    assert 0 < 4 * c <= W <= v < h.k - 2600 and C >= 3 * v
    assert (
        max(m + 50000, v + 2 * W + 1, C, v * D, m * h.A + W + h.gamma + 8000 * 20 * N)
        < h.B
    )


def weighted(sp, cell, variance):
    """Bound both one-sided changes in the sum of positive parts."""
    m, W, _, c, _ = sp
    z, _, surplus = p.source(sp)
    box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
    tuples = h.tc.count(box, [weight - W])
    scale = round(Q(7 * z, 9 * tuples))
    assert 0 < variance < Q(1, 1000) and 0 < scale * h.A < m * N and m + scale < h.B
    cutoff = (m - 1) * h.A + int(N * scale * variance)
    penalty = tuples * N * (9 * scale**2 * variance / 14 + Q(3 * scale, 30))
    margin = (
        surplus + (cutoff - m * h.A) * z - penalty - h.loss(sp, cell, cutoff=cutoff)
    )
    assert margin > 0
    print(
        "weighted", cell, "tuples", tuples, "scale", scale, "floor", margin // (m * z)
    )


def retained(t):
    """Check the irreducible linear factor below EXCESS. Return full high cost."""
    with parameters(t):
        assert h is deep.h and p is deep.p
        assert h.gamma > GAP + 4 and h.alpha**2 < MOMENT
        bands = ((48, EXCESS, Q(2)),)
        with (
            patch.multiple(h, GAP=GAP, MOMENT=MOMENT, BANDS=bands),
            patch.multiple(deep.cubic, GAP=GAP, MOMENT=MOMENT, BANDS=bands),
        ):
            deep.duals(t)
        cell = (16, 8, 1, 48)
        full = h.specs["linear"]
        assert tuple(16 * x for x in RETAINED) == full
        support(RETAINED)
        support(h.specs["light"])
        h.compare(RETAINED, cell, allowance=h.gamma - GAP)
        weighted(RETAINED, cell, MOMENT - h.alpha**2)
        h.compare(h.specs["light"], cell, allowance=4)
        high, short = (deep.lm.tail(sp[2], sp[1]) for sp in (full, RETAINED))
        assert 2 * short + 13 < high
        print("two cuts and exceptions", 2 * short + 13, "full high allowance", high)
        return high


def adaptive(t):
    """Check split and irreducible quadratics for d <= 16, ordinate degree 10..14."""
    with parameters(t):
        assert tuple(4 * x for x in ADAPTIVE) == h.specs["adaptive"]
        support(ADAPTIVE)
        cov.local()
        cov.split()
        alpha = h.alpha
        c0 = (3 * t + 7) // 8
        base = 2 * D - 8 + h.gamma - (3 * t + 1) // 2
        mid = N // 2
        assert D - c0 - Q(3, 8) * t < 0 and Q(4, 3) * alpha < 1 < Q(3, 2) * alpha
        assert 3 * mid // 2 == Q(4, 3) * mid + Q(N, 12) and 16 + 8 - Q(3, 2) <= 23
        lo = 10
        for hi, gap, units in BANDS:
            assert lo <= hi <= 14 and 0 < gap < h.gamma
            variance = Q(units, 100000)
            a = (
                base
                + hi * (D - c0)
                + mid
                - gap
                - alpha * (Q(3 * N * hi, 8) + 3 * mid // 2)
            ) / N
            b = 1 - Q(5, 4) * alpha
            assert min(a, b) > 0
            assert a * a > variance * Q((5 * hi) ** 2, 256)
            assert 2 * a * b > variance * Q(5 * 23, 4)
            cell = (lo + 2, 8, 2, 3 * lo + 10)
            h.compare(ADAPTIVE, cell, allowance=h.gamma - gap)
            weighted(ADAPTIVE, cell, variance)
            lo = hi + 1
        assert lo == 15


if __name__ == "__main__":
    for target in (723100000, 723130000, 723145000):
        print("agreements", target, flush=True)
        retained(target)
        adaptive(target)
