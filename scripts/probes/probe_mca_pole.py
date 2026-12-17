#!/usr/bin/env python3
"""Exact half-rate pole counts and small folded-word interpolation tests.

Run from the repository root with python3 -B scripts/probes/probe_mca_pole.py.
Use the signed tree classes of the marked-child calculation. All ordinary
positions are available. Restore the child order for asymmetric targets.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()

from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import prod

from probe_half_marked_child import BLS, CAPS, best, check, classes, poly

WEIGHTS = (1, 2, 1)
PRICES = (0, 0, 7, 4, 4, 4, 2)


def score(diff, left, right, h, k, size):
    """Choices for one ordered pattern. The root is a full inverse pair."""
    total = 0
    for c in range(3):
        for a in range(3):
            b = a - diff
            if not 0 <= b <= 2:
                continue
            u = poly(left, h - c - a)
            v = poly(right, k - c - b)
            total += (
                WEIGHTS[c]
                * WEIGHTS[a]
                * WEIGHTS[b]
                * sum(w * v.get(size - c - a - b - i, 0) for i, w in u.items())
            )
    return total


@cache
def price(depth, tree):
    """Cost in McaPoleMass.lean. This is unchanged by any child exchange."""
    if tree is None:
        return 0
    d, u, v = tree
    return (0, PRICES[depth], 20)[d] + price(depth - 1, u) + price(depth - 1, v)


@cache
def adjacency(depth, tree, lower=False):
    """Depth-dependent prices from McaPoleAdjacency.lean."""
    if tree is None:
        return 0
    diff, u, v = tree
    # The representatives in classes() choose the larger occupancy on the left.
    # Reflecting the tree moves both the lower child and its discount together.
    unit = 18 if depth == 6 else 19 if depth == 2 else 17
    discount = 3 if depth == 4 else 4
    here = (0, unit - lower * discount, 70)[diff]
    return here + adjacency(depth - 1, u) + adjacency(depth - 1, v, diff == 1)


def rows(depth, cost, h, k, size):
    for num, tree in classes(depth, cost):
        diff, left, right = tree
        if h == k or (diff == 0 and left == right):
            yield score(diff, left, right, h, k, size), num, tree
        else:
            check(num % 2 == 0, tree)
            yield score(diff, left, right, h, k, size), num // 2, tree
            yield score(-diff, right, left, h, k, size), num // 2, tree


def control():
    """Exhaust all 2^14 oriented masks of a three-level tree."""
    hist = Counter()
    for bits in product((0, 1), repeat=14):
        c, a, b, i, j, k, l = (sum(bits[x : x + 2]) for x in range(0, 14, 2))
        if i == j and k == l:
            hist[sum(bits), c + a + i, c + b + k, a - b] += 1
    for size, h, k, d in product(range(15), range(7), range(7), range(3)):
        actual = sorted(hist[size, h, k, diff] for diff in {d, -d})
        expected = sorted(w for w, n, _ in rows(2, d, h, k, size) for _ in range(n))
        check(actual == expected, (size, h, k, d, actual, expected))


def census():
    counts, masses = Counter(), Counter()
    near_counts, near_masses = Counter(), Counter()
    expected = (
        (103869, 87112632993413877203368801335933063099524, 20),
        (35179, 43556832379749787226537769817410013868718, 59),
        (30280, 39448810212206496453514853320484984676654, 69),
    )
    for right in (7, 8):
        scores = Counter()
        for cost in range(6):
            for w, n, tree in rows(6, cost, 7, right, 131):
                scores[w] += n
                if right == 7:
                    fee = price(6, tree)
                    counts[fee] += n
                    masses[fee] += w * n
                    level = adjacency(6, tree)
                    near_counts[level] += n
                    near_masses[level] += w * n
        check(sum(scores.values()) == 8213637, sum(scores.values()))
        for i in [0] if right == 7 else [1, 2]:
            result = best(sorted(scores.items(), reverse=True), CAPS[i])
            check(result == expected[i], result)
            print("sorted", 7, right, result, "failure by", 520093697 - result[-1])

    # Six unit gaps cost at least 22, and one double gap costs 20.
    # Therefore the preceding enumeration covers all prices through 19.
    def pair(S):
        return sum(counts[t] for t in S), sum(masses[t] for t in S)

    a, u = pair(range(17))
    b, v = pair((17, 19))
    check((a, u) == (41803, 38354145794695107825885773332065708414176), (a, u))
    check((b, v) == (116480, 69721873651525764515415753901416370786304), (b, v))
    print("bands", a, u, b, v)
    for cap, n, gain in zip(CAPS, (81458, 8691, 1829), (17, 41, 48), strict=True):
        need = 256 * (cap + 256)
        check(0 <= n <= b and (n - 1) * v < (need - u) * b <= n * v, n)
        check(2**21 // (a + n) == gain, gain)
        print("weighted", n, gain, "failure by", 520093697 - gain)

    # A nonconsecutive first band beats the cost cutoff at the middle cap.
    a, u = pair((*range(15), 16))
    b, v = pair((17,))
    check((a, u) == (30155, 31498799739720627614570686621317154206944), (a, u))
    check((b, v) == (23296, 14204835211080228599639292826752435978240), (b, v))
    need = 256 * (2**127 + 256)
    n = 19775
    check(0 <= n <= b and (n - 1) * v < (need - u) * b <= n * v, n)
    check(2**21 // (a + n) == 42, a + n)
    print("split bands", n, 42, "failure by", 520093697 - 42)

    # A double gap costs 70. Of six units the highest costs at least 17
    # and every other unit at least 13, so prices through 69 are exhaustive.
    full = (
        70, {53, 55, 57}, 53,
        104139, 86760049213658200505705942209282707739872,
        10080, 5528352360945206907837522227323240366080,
    )
    lower = (
        68, {51, 53, 55, 56, 57, 66}, 66,
        28859, 36212123455340369842722243670659468557536,
        19296, 14640886041803200201353223894189267673088,
    )
    bands = ((full, 643, 20), (lower, 9680, 54), (lower, 4266, 63))
    for cap, (band, n, gain) in zip(CAPS, bands, strict=True):
        end, skip, extra, *target = band
        first = set(range(end)) - skip
        check(extra not in first, extra)
        a, u = sum(near_counts[i] for i in first), sum(near_masses[i] for i in first)
        b, v = near_counts[extra], near_masses[extra]
        check([a, u, b, v] == target, (a, u, b, v))
        need = 256 * (cap + 256)
        check(0 <= n <= b and (n - 1) * v < (need - u) * b <= n * v, n)
        check(2**21 // (a + n) == gain, a + n)
        print("adjacent", n, gain, "failure by", 520093697 - gain)


def fits(p, k, xy):
    # Newton interpolation by successively removing a constant and a linear factor.
    for _ in range(k):
        a, b = xy[0]
        xy = [(x, (y - b) * pow(x - a, -1, p) % p) for x, y in xy[1:]]
    return not any(y for _, y in xy)


def test(p):
    """Interpolate the ordinary and reciprocal labels on an actual smooth coset."""
    n, h, m = 128, 32, 4
    g = next(w for u in range(2, 50) if pow(w := pow(u, (p - 1) // n, p), n // 2, p) == p - 1)
    # Nontrivial coset. Use normalized coordinates for the two rows.
    scale = next(i for i in range(2, 100) if pow(i, n, p) != 1)
    fibres = [[pow(g, i + h * j, p) for j in range(m)] for i in range(h)]
    V = [pow(xs[0], m, p) for xs in fibres]
    assert V[16] == p - 1 and len(set(V)) == 32
    fixed = [2, 6, 10, 14]
    singles = [i for i in range(1, 16) if i not in fixed]
    groups = defaultdict(list)

    def L(T, y):
        return prod((y - V[i]) % p for i in T) % p

    for bits in product((1, -1), repeat=len(singles)):
        T = tuple(fixed + [32 - i for i in fixed] + [i * s % 32 for i, s in zip(singles, bits)])
        groups[L(T, 0), L(T, 1)].append(T)
    assert len(groups) <= 32 and max(len({L(T, -1) for T in G}) for G in groups.values()) <= 2
    (c, d), G = max(groups.items(), key=lambda pair: len(pair[1]))

    def R(y):
        return (pow(y, 19, p) + (d - 1 - c) * y + c) % p

    def f(T, y):
        return (R(y) - L(T, y)) * pow(y * (y - 1), -1, p) % p

    zs = [z for z in range(2, 100) if z not in V]
    z = max(zs, key=lambda z: len({f(T, z) for T in G}))
    gamma = {-f(T, z) % p: T for T in G}
    assert len(gamma) > len(G) // 2
    pal = sorted({f(T, -1) for T in G})
    pad = fibres[0][:-1]
    rows = {}
    for i, y in enumerate(V):
        for j, x in enumerate(fibres[i]):
            w = prod(x - r for r in pad) * pow(y - z, -1, p) % p
            u = 0 if not i else pal[j % len(pal)] if i == 16 else R(y) * pow(y * (y - 1), -1, p) % p
            rows[x] = (scale * x % p, u * w % p, w)
    for a, T in list(gamma.items())[:6]:
        S = (
            pad
            + [x for i in T for x in fibres[i]]
            + [x for j, x in enumerate(fibres[16]) if pal[j % len(pal)] == f(T, -1)]
        )
        assert len(set(S)) >= 19 * m + m - 1 + 2
        assert fits(p, n // 2, [(x, (u + a * w) % p) for x, u, w in map(rows.get, S)])
        assert not fits(p, n // 2, [(x, w) for x, u, w in map(rows.get, S)])
        inv = pow(L(T, z), -1, p)
        dz = pow(z * (z - 1), -1, p)
        assert inv * (R(z) + z * (z - 1) * a) % p == 1
        assert fits(
            p,
            n // 2,
            [(x, (dz * w + inv * (u - R(z) * dz * w)) % p) for x, u, w in map(rows.get, S)],
        )
        assert not fits(p, n // 2, [(x, w * dz % p) for x, u, w in map(rows.get, S)])
    print(
        p,
        "n",
        n,
        "groups",
        len(groups),
        "largest",
        len(G),
        "z",
        z,
        "labels",
        len(gamma),
        "checked 6 supports",
    )


if __name__ == "__main__":
    control()
    census()
    for modulus in (257, 65537, BLS):
        test(modulus)
