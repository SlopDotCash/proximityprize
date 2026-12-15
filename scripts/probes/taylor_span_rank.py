"""Check the shared-label and incidence thresholds in taylor-span-rank.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from math import comb
from types import SimpleNamespace

if __package__:
    from .fourth_order_lists.list_power_classes import B, N, P
    from .fourth_order_lists.triangular_profiles import dimensions, rank
    from .sponsor_ceilings.new_quotient import count
else:
    from fourth_order_lists.list_power_classes import B, N, P
    from fourth_order_lists.triangular_profiles import dimensions, rank
    from sponsor_ceilings.new_quotient import count

SUPPORTS = (
    (2, 167, 123, 224, 31, ((3, 2, 787),)),
    (4, 185, 181, 326, 33, ((1, 4, 895),)),
    (8, 216, 259, 497, 41, ()),
    (16, 286, 410, 867, 60, ()),
    (2, 1000, 735, 1340, 183, ((3, 2, 4715),)),
    (4, 1000, 979, 1760, 180, ((1, 4, 4840),)),
    (8, 1000, 1201, 2300, 190, ()),
    (16, 1000, 1434, 3030, 211, ()),
)


def last_safe(bound, low, high, budget=B):
    """Last integer for which a nondecreasing test passes."""
    assert bound(low) <= budget < bound(high)
    while high - low > 1:
        mid = (high + low) // 2
        if bound(mid) <= budget:
            low = mid
        else:
            high = mid
    assert bound(low) <= budget < bound(low + 1)
    return low


def hilbert(d, u):
    return d * comb(u + 4, 4) + d * (1 + (d - 1) ** 2) * comb(u + 4, 3)


def combined(d, total, skip):
    """Largest sT given the sum of the two affine dimension bounds."""
    return max(
        (total - r) * (1 + 2 * (d - 1) * (max(5, r) - skip)) for r in range(total + 1)
    )


def ranks():
    for d in (6, 7, 10, 30, 100, 1000):
        u = last_safe(lambda x, d=d: hilbert(d, x), 0, 2**40)
        limits = [
            last_safe(lambda x, d=d, skip=skip: combined(d, x, skip), 0, 50000, u) + 1
            for skip in (0, 2)
        ]
        print("degree", d, "max u", u, "necessary dimensions", limits)
    assert hilbert(7, 65 * (1 + 12 * 66)) == 2065201330490670323
    assert hilbert(7, combined(7, 39976, 0)) == 154089755318633581177885333980119050550


def population(d, R, C, *, skip=0, linear=False, direct=False):
    """Incidence bound, using differential cuts unless direct is set."""
    assert d >= 2 and C >= 1
    E = d - 1
    T = 1 + 2 * E * (max(R, 5) - skip)
    tail = d * (1 + E**2) * sum((T * C) ** j for j in range(4))
    if direct:
        return d * (T * C) ** 4 + tail
    t = 1 + (1 if linear else 2) * E * (max(R, 5) - skip)
    L = t + E * (C**3 + C**2 + C)
    return d * max(L**4, t**3 * C**4) + tail


def support(q, m, W, v, c, tilts):
    k = N // q
    assert 0 < c <= W and 0 < m < P and 2 <= v < P
    assert all(a > 0 and b > 0 and limit >= a * v for a, b, limit in tilts)
    Z, moment, U = dimensions(SimpleNamespace(W=W, v=v, c=c), tilts)
    rho = rank(m, W, v, c, tilts)[2]
    assert rank(m, W, v, c, tilts, k=103)[2] == rho
    A = ((k - 1) * moment - U + N * rho) // (m * Z) + 1
    margin = m * A * Z - (k - 1) * moment + U - N * rho
    assert k <= A <= N and 0 < margin <= m * Z
    C = 1 + (N - k) // (A - k + 1)
    limits = []
    for skip in (0, 2):

        def cost(r, skip=skip):
            return population(v, r, C, skip=skip)

        R = last_safe(cost, 5, k)
        assert max(C**4, cost(R), k) < P
        limits.append(R)
    print(q, m, "A", A, "errors", N - A, "ranks", limits, "C", C)
    print("jets, moments, rank, surplus", Z, moment, U, rho, margin)
    if q == 2 and m == 167:
        assert population(v, limits[0], C) == 154095119841527695119292402516698787584


def common(q, d, linear):
    k = N // q

    def cost(C):
        return population(d, k, C, linear=linear)

    C = last_safe(cost, 1, 1000)
    A = k + (N - k) // C
    assert k < A <= N and 1 + (N - k) // (A - k + 1) == C < 1 + (N - k) // (A - k)
    assert max(C**4, cost(C), k, d) < P
    print("fourth linear" if linear else "general", q, d, C, A, N - A)


def cubic():
    k = N // 4
    h = N // 512
    A = 133 * h - 1
    C = 1 + (N - k) // (A - k + 1)
    assert (A, C) == (278921215, 77)
    size = (count(9, 3, 132) + 255) // 256
    assert size == 3047131797459432747803453519636702746457870
    for target in (B + 1, size):
        for skip in (0, 2):
            first = 1 + last_safe(
                lambda d, skip=skip: hilbert(d, 379 * (1 + 2 * (d - 1) * (128 - skip))),
                2,
                100000,
                target - 1,
            )
            second = 1 + last_safe(
                lambda d, skip=skip: population(d, 128, C, skip=skip, direct=True),
                2,
                100000,
                target - 1,
            )
            print("cubic", target, skip, first, second)
    assert (
        population(14272, 128, C, direct=True)
        == 154083691866893263336818026335441972672
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    assert N == 2**30 and B == P // 2**128 == 154095187621958656428822154526901524485
    ranks()
    for row in SUPPORTS:
        support(*row)
    for rate, d0, d1 in ((2, 3, 5), (4, 5, 8), (8, 8, 12), (16, 11, 13)):
        common(rate, d0, False)
        common(rate, d1, True)
    cubic()
