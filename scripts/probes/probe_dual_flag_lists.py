"""Exact dimension-24 certificate for dual-flag-lists.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: probe_dual_flag_lists.py")

from collections import Counter
from fractions import Fraction as F
from itertools import pairwise
from math import ceil, lcm

if __package__:
    from . import probe_weighted_plane_lists as jets
else:
    import probe_weighted_plane_lists as jets

A = 549320000
D, N, B = jets.D, jets.N, jets.budget
g = A - D
BLOCKS = [(a, a + 999) for a in range(0, 2000000, 1000)] + [(2000000, D)]


def incidence(E):
    return F(N + E, g + E)


def johnson(E):
    return F(g * (N + E), g * g - (N - 2 * g) * E)


def breakpoint(predicate):
    """Suggest a breakpoint. The caller checks its sufficient inequality."""
    a, b = 0, 2000000
    while a + 1 < b:
        mid = (a + b) // 2
        if predicate(mid):
            a = mid
        else:
            b = mid
    return a


def general_bounds():
    """Upper bounds on integral flat populations from the general variety argument."""
    cap = F(1)
    cuts = []
    for _ in range(4):

        def valid(c, cap=cap):
            return g * g > (N - 2 * g) * c and johnson(c) <= cap * incidence(c)

        cut = breakpoint(valid)
        assert 0 < johnson(cut) <= cap * incidence(cut)
        cuts.append(cut)
        cap *= incidence(cut)

    scale = 10**9
    products = [cap] * len(BLOCKS)
    bounds = {}
    for idx, (i, _, w, v) in enumerate(jets.params, 5):
        assert idx == i
        P, U, R = jets.volume(i - 1, F(w, 10), F(v, 100))
        assert U + R > P > 0
        # The jet section factor at E is num / (start - delta * E).
        num = F(v, 100) * (g + i - 1) * P
        start = g * P - N * R
        delta = U + R - P

        def valid_jet(x, num=num, start=start, delta=delta):
            return num * (g + x) < (N + x) * (start - delta * x)

        cut = breakpoint(valid_jet)
        assert num > 0 and valid_jet(cut)
        cuts.append(cut)
        flat_rate = incidence(cut)
        den = lcm(start.denominator, delta.denominator, num.denominator)
        numerator, base, slope = (int(y * den) for y in (num, start, delta))
        for j, (_, b) in enumerate(BLOCKS):
            rate = F(numerator, base - slope * b) if b < cut else flat_rate
            products[j] *= F(ceil(rate * scale), scale)
        # Only the final comparison on a degree-one flat uses this floor.
        bounds[i] = list(map(int, products))
    print("breakpoints", cuts)
    return bounds


def plane_targets(bounds):
    """Propagate sufficient integer caps down to planes by suffix minima."""
    targets = [B] * len(BLOCKS)
    for i in range(24, 2, -1):
        limit = B
        for j in reversed(range(len(BLOCKS))):
            a, _ = BLOCKS[j]
            if i < 5 or bounds[i][j] > targets[j]:
                limit = min(limit, ((targets[j] + 1) * (g + a) - 1) // (N + a))
            targets[j] = limit
    return targets


def flag_test(a, b, M):
    """Exclude M dual lines by the rank and moving Wronskian inequalities."""
    assert a > 0 and M > 0
    L, r = F(N + a, a), F(g + b, b)
    mean = M * r / L
    for e in range(2, 7):
        for d in range(5, 400):
            # q = (d + 1) / r = m + j / (g + b).
            m, j = divmod((d + 1) * b, g + b)
            scaled_cost = m * (2 * e + m + 1) // 2 * (g + b) + j * (e + m + 1)
            size = (d + 1) * (e + 1) * (d + e + 2) // 2
            if size * (g + b) * a <= scaled_cost * (N + a):
                continue
            max_slope = F(d * (2 * e - 1) - 2 * e, e * e)
            x = min(mean, (max_slope + e + 1) / 2)
            slope = 2 * x - e - 1
            if 0 < slope <= max_slope and slope * M * r - x * x * L > 2 * (d - 1) * M:
                return e, d
            if x == mean:
                break
    raise AssertionError((a, b, M))


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert (D, N, g, N // g) == (536870911, 536870913, 12449089, 43)
    assert B == 154095187621958656428822154526901524485
    assert BLOCKS[0][0] == 0 and BLOCKS[-1][1] == D
    assert all(a <= b for a, b in BLOCKS)
    assert all(b + 1 == c for (_, b), (c, _) in pairwise(BLOCKS))
    targets = plane_targets(general_bounds())
    counts = Counter()
    top = 0
    for (a, b), target in zip(BLOCKS, targets, strict=True):
        if int((N // g) * incidence(a)) <= target:
            counts["incidence"] += 1
        elif (N - 2 * g) * b < g * g and int(johnson(b)) <= target:
            counts["Johnson"] += 1
        else:
            e, d = flag_test(a, b, target + 1)
            counts[e] += 1
            top = max(top, d)
    print("blocks by method or flag degree", counts, "largest d", top)
    assert sum(counts.values()) == len(BLOCKS) == 2001
    assert [counts[e] for e in range(2, 7)] == [340, 154, 177, 342, 80]
    assert top == 191
    print("agreements, errors, dimension, list cap", A, jets.n - A, 24, B)


if __name__ == "__main__":
    verify()
