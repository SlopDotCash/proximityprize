"""Weight-eight quadratic factors at half rate. See quadratic-factors-half.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: quadratic_factors_half.py")


from fractions import Fraction as Q
from math import ceil
from types import SimpleNamespace

if __package__:
    from . import weighted_curvature as wc
    from .seventeen_linear import charge
    from .triangular_profiles import dimensions
else:
    import weighted_curvature as wc
    from seventeen_linear import charge
    from triangular_profiles import dimensions

h, p, N, D = wc.h, wc.p, wc.N, wc.D
A = 723050000
PRICE = Q(685, 100000)
SUPPORT = (384000, 276864, 517632, 36864, 1812096)
# Ordinate degree interval, contact gap, variance in millionths, expected floors.
ROWS = (
    (0, 15, 22000000, 750, (2753616, 10383, 14685)),
    (16, 19, 10000000, 300, (5626810, 53282, 51555)),
)


def local():
    """Check the content square and the concave maximum for every factor state."""
    assert 2 - Q(5, 2) * h.alpha - Q(5, 2) ** 2 / 20 > 0
    slopes = {2: Q(1, 3), 3: Q(11, 16), 4: Q(197, 200), 5: Q(9, 10), 6: Q(17, 20)}
    states = []
    for u in range(2, 20):
        rho = slopes.get(u, Q(1))
        eta = Q(1, 2) if u == 2 else Q(0)
        assert 0 <= rho <= 1 - eta <= 1
        center = Q(3, 4) * u * (1 - eta)
        for b in range(u + 1):
            for y in range(min(b, u - b) + 1):
                z = (1 - eta) * b + Q(y, 4)
                cost = Q(b * (b - 1) + y**2, 2 * (u - 1))
                maximum = (
                    h.alpha * z
                    + (z - center) ** 2 / (12 * u)
                    - rho * cost
                    - (1 - eta - rho / 2) * Q(u * D, N)
                )
                assert maximum < PRICE * u
                states.append((maximum / u, u, b, y))
    assert len(states) == 822 and max(states) == (Q(6307423799, 927712935936), 3, 2, 0)
    print("states, maximum per degree and witness", len(states), *max(states))


def replay():
    """Run inside wc.parameters(A) so both width counters use this agreement count."""
    assert h.A == p.A == A and h.alpha == Q(A, N) and h.gamma == A - D + 4
    assert 6 * A >= N and 10 * (A - h.k) >= N and 150 * A + 300 * h.k * N < N * N * A
    local()
    assert SUPPORT == h.specs["adaptive"]
    wc.support(SUPPORT)
    m, W, v, c, C = SUPPORT
    tilt = ((3, 2, C),)
    z, t, u = dimensions(SimpleNamespace(W=W, v=v, c=c), tilt)
    rank = h.tc.rank(m, W, v, c, tilt)[2]
    surplus = m * A * z - D * t + u - N * rank
    assert (z, rank, surplus) == p.source(SUPPORT)
    assert surplus == 3506289403815501812864406077601560944
    box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
    tuples = h.tc.count(box, [wc.weight - W])
    scale = round(Q(7 * z, 9 * tuples))
    assert tuples == 9714924980248997729 and scale == 306791
    assert 0 < scale * A < m * N and m + scale < h.B
    print("jets, degree sum, weight sum, rank, surplus", z, t, u, rank, surplus)
    covered = []
    for lo, hi, gap, units, expected in ROWS:
        covered.extend(range(lo, hi + 1))
        d = max(12, lo + 2)
        cell = (d, 8, 2, max(3 * d, 3 * lo + 10))
        variance = Q(units, 10**6)
        assert 0 < variance < Q(1, 1000) and 0 < gap < h.gamma - 4
        margin = 2 * D - 8 + h.gamma - Q(3 * A, 2) - gap
        margin -= N * (PRICE * hi + (3 * hi + 5) * variance)
        ordinary = surplus - h.loss(SUPPORT, cell, allowance=h.gamma - gap)
        cutoff = (m - 1) * A + int(N * scale * variance)
        debit = tuples * N * (9 * scale**2 * variance / 14 + Q(scale, 10))
        weighted = (
            surplus
            + (cutoff - m * A) * z
            - debit
            - h.loss(SUPPORT, cell, cutoff=cutoff)
        )
        floors = (margin // 1, ordinary // (m * z), weighted // (m * z))
        assert floors == expected and min(floors) > 0
        print("ordinate interval, lower cell, floors", lo, hi, cell, floors)
    assert covered == list(range(20))
    cost = 2 * ceil(charge(SUPPORT, 21, 8)) + 19
    assert cost == 783829895357745179216193490458771475 < h.B
    assert 2 * v <= 260000000 and 2 * W <= 156000000 and 19 <= N**2
    print("aggregate degree, weight, exceptions, population", 2 * v, 2 * W, 19, cost)


if __name__ == "__main__":
    with wc.parameters(A):
        replay()
