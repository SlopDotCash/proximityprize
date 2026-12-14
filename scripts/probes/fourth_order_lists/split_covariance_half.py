"""Weight-eight quadratic comparisons for split-covariance-half.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: split_covariance_half.py")


from fractions import Fraction as Q
from functools import cache
from unittest.mock import patch

if __package__:
    from . import stopped_half as h
else:
    import stopped_half as h


p, n, D = h.prior, h.n, h.D
GAP = 13_000_000
# Upper ordinate degree, lower bound on hit variance in units of 1/100000.
BANDS = ((11, 67), (12, 45), (13, 35), (14, 28))


@cache
def local():
    """Check both price bounds including nonlinear factors of degree 13 and 14."""
    count = 0
    for u in range(2, 15):
        slope = {2: 1, 3: 1, 5: Q(4, 3), 6: Q(5, 4)}.get(u, Q(3, 2))
        for b in range(u + 1):
            for y in range(min(b, u - b) + 1):
                price = max(0, b + Q(y, 4) - Q(3 * u, 8))
                disc = b * (b - 1) + y * y
                term = Q(u * (u - 1) // 2 - disc, 2 * (u - 1))
                fee = Q(1, 36) if u == 4 else 0
                assert price + slope * term <= Q(3 * u, 8)
                assert price + min(slope, Q(4, 3)) * term <= Q(3 * u, 8) + fee
                assert price <= Q(5 * u, 8)
                count += 1
    assert count == 369 and (14 // 4) * Q(1, 36) == Q(1, 12)
    print("local states", count)


@cache
def split():
    """Every feasible pair fits the existing single weight-four allowance."""
    assert p.h.caps[0] == 28
    charges = {d: t for t, d, w in p.h.isolated_charges() if w == 4}
    assert set(charges) == set(range(1, 29))
    pair = max(
        (charges[i] + charges[j], i, j) for i in range(1, 16) for j in range(1, 17 - i)
    )
    assert pair[0] <= max(charges.values())
    print("split pair, single allowance", pair, max(charges.values()))


def adaptive():
    """Call inside the half-rate replay after setting the agreement-dependent globals."""
    if not __debug__:
        raise RuntimeError("Enable assertions for the certificate")
    t, alpha, gamma = h.A, h.alpha, h.gamma
    assert (h.k, n, D) == (2**29, 2**30, 2**29 - 1)
    assert D < t < n and t == p.A and alpha == Q(t, n)
    assert p.gamma == gamma == t - D + 4 and 0 < GAP < gamma < D
    assert n * n - 14 >= n * (t - D)
    sp = h.specs["adaptive"]
    assert sp == p.specs["adaptive"] == (384000, 276864, 517632, 36864, 1812096)
    m, W, v, c, C = sp
    assert 0 < 4 * c <= W <= v < h.k - 2600 and C >= 3 * v
    assert (
        max(m + 50000, v + 2 * W + 1, C, v * D, m * t + W + gamma + 8000 * 20 * n) < h.B
    )
    local()
    split()
    h.compare(sp, (17, 8, 2, 51))
    c0 = (3 * t + 7) // 8
    base = 2 * D - 8 + gamma - (3 * t + 1) // 2
    mid = n // 2
    assert D - c0 - Q(3, 8) * t < 0 and Q(4, 3) * alpha < 1 < Q(3, 2) * alpha
    assert 3 * mid // 2 == Q(4, 3) * mid + Q(n, 12)
    assert 16 + 8 - Q(3, 2) <= 23
    lo = 10
    for hi, units in BANDS:
        assert lo <= hi <= 14
        variance = Q(units, 100000)
        a = Q(
            base
            + hi * (D - c0)
            + mid
            - GAP
            - alpha * (Q(3 * n * hi, 8) + 3 * mid // 2),
            n,
        )
        b = 1 - Q(5, 4) * alpha
        assert min(a, b) > 0
        assert a * a > variance * Q((5 * hi) ** 2, 256)
        assert 2 * a * b > variance * Q(5 * 23, 4)
        print("ordinate interval, covariance", lo, hi, a, b)
        cell = (lo + 2, 8, 2, 3 * lo + 10)
        h.compare(sp, cell, allowance=gamma - GAP)
        h.compare(sp, cell, variance=variance)
        lo = hi + 1
    assert lo == 15


def replay(t):
    gamma = t - D + 4
    eta = p.gb.ci.fi.gamma(t, D) + 8
    print("agreements", t, flush=True)
    with (
        patch.multiple(h, A=t, gamma=gamma, eta=eta, alpha=Q(t, n)),
        patch.multiple(p, A=t, gamma=gamma, delta=t - D, eta=eta),
    ):
        h.compare(h.specs["middle"], (2, 8, 2, 6), allowance=eta)
        h.compare(h.specs["light"], (1, 4, 1, 3), allowance=4)
        adaptive()


if __name__ == "__main__":
    for target in (723200000, 723210000, 723171000):
        replay(target)
