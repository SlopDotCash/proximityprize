#!/usr/bin/env python3
"""Exact BLS residue-line census and off-grid multiplier bounds.

Standard library only. No random sampling, floating point, or network access.
See docs/research/proximity-gap/pp26-stability.md for scope and prior inputs.
"""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod

P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
H = 2**22
B = P // 2**128
W = (1, 2, 1)
U = 107 * 10**29  # Prior ordinary-value incidence bound, replayed arithmetically below.
MASKS_PER_VECTOR = 159868837758  # Prior uniform bound, replayed below.


def residue_census(full=False):
    """Every intersection orbit meets one of ten reference lines."""
    z = pow(7, (P - 1) // 256, P)
    assert pow(z, 128, P) == P - 1
    roots = [pow(z, j, P) for j in range(256)]
    assert len(set(roots)) == 256
    sqrt_two = (pow(z, 32, P) + pow(z, -32, P)) % P
    assert sqrt_two**2 % P == 2
    lines = []
    for target in range(3, 13):
        base = pow(sqrt_two, target, P)
        for j, u in enumerate(roots):
            intercept = base * u % P
            slope = pow(2, target, P) * pow(intercept, -1, P) % P
            assert slope * intercept % P == pow(2, target, P)
            lines.append((slope, intercept, target, j))
    assert len({(a, b) for a, b, _, _ in lines}) == 2560
    grid = set(roots)
    maxima = {False: 0, True: 0}
    orbit_histograms = []
    witnesses = {}
    for target in range(3, 13):
        base = pow(sqrt_two, target, P)
        buckets = defaultdict(list)
        parallel = 0
        for a, b, t, j in lines:
            if a == base:
                parallel += 1
                continue
            alpha = (b - base) * pow(base - a, -1, P) % P
            beta = base * (alpha + 1) % P
            # Independently test the equation, not just its solved form.
            assert (a * alpha + b - beta) % P == 0
            buckets[alpha].append((a, b, t, j))
        assert parallel + sum(map(len, buckets.values())) == len(lines)
        assert len(buckets[P - 1]) + 1 == 20  # Canceled pole, excluded.
        hist = Counter()
        for alpha, group in buckets.items():
            if alpha == P - 1:
                continue
            beta = base * (alpha + 1) % P
            assert beta != 0
            # First-reference extra zero is -alpha; other presentations can differ.
            on_grid = (-alpha) % P in grid
            count = len(group) + 1
            hist[on_grid, count] += 1
            maxima[on_grid] = max(maxima[on_grid], count)
            assert count <= 3
            if count == 3 and on_grid not in witnesses:
                witness_lines = [(base, base, target, 0)] + group
                assert all((a * alpha + b) % P == beta for a, b, _, _ in witness_lines)
                witnesses[on_grid] = (alpha, beta, tuple((t, j) for _, _, t, j in witness_lines))
        orbit_histograms.append((target, tuple(sorted(hist.items()))))
    assert maxima == {False: 3, True: 3}
    incidence_orbits = Counter()
    for _, histogram in orbit_histograms:
        for (_, population), frequency in histogram:
            incidence_orbits[population] += 256 * frequency
    assert all(total % population == 0 for population, total in incidence_orbits.items())
    global_points = {
        population: total // population for population, total in incidence_orbits.items()
    }
    assert global_points == {2: 3233536, 3: 5888}
    print("residue lines / reference lines / genuine-pole maximum:", len(lines), 10, 3)
    print("off-grid triple witness (alpha, beta, (target, phase)):", witnesses[False])
    print("on-grid triple witness (alpha, beta, (target, phase)):", witnesses[True])
    if full:
        intersections = Counter()
        for left, right in combinations(lines, 2):
            a, b = left[:2]
            c, d = right[:2]
            if a == c:
                continue
            alpha = (d - b) * pow(a - c, -1, P) % P
            beta = (a * alpha + b) % P
            if beta == 0:
                continue
            point = (alpha, beta)
            intersections[point] += 1
            assert intersections[point] <= 3
        multiplicities = Counter(intersections.values())
        # An m-line point contributes exactly binomial(m,2) pairs.
        assert multiplicities == Counter({1: global_points[2], 3: global_points[3]})
        print(
            "independent full pair census, pair multiplicity histogram:",
            sorted(multiplicities.items()),
        )
    return orbit_histograms


def merge(left, right, diff, weights=W):
    out = Counter()
    by = defaultdict(list)
    for v, t, z in right:
        by[v].append((t, z))
    for a in range(max(0, diff), min(2, diff + 2) + 1):
        b = a - diff
        for u, s, w in left:
            for t, z in by.get(u + a - b, ()):
                out[u + a, s + t + a + b] += weights[a] * weights[b] * w * z
    return tuple(sorted((u, s, w) for (u, s), w in out.items()))


def vector_caps(weights=W, depth=6, sizes=(129, 130, 131)):
    """Entrywise maxima bound a fixed sibling-difference vector by its cost."""
    states = {0: ((0, 0, 1),)}
    for _ in range(depth):
        maxima = [Counter() for _ in range(9)]
        for i, left in states.items():
            for j, right in states.items():
                for d in range(3):
                    row = maxima[min(8, i + j + d)]
                    for u, s, w in merge(left, right, d, weights):
                        row[u, s] = max(row[u, s], w)
        states = {
            i: tuple((u, s, w) for (u, s), w in row.items()) for i, row in enumerate(maxima) if row
        }
    out = defaultdict(Counter)
    for cost, tab in states.items():
        for u, s, w in tab:
            for root in range(3):
                if s + root in sizes:
                    out[s + root, u + root][cost] += weights[root] * w
    return out


def fourier_error():
    unit = 2**64

    def ceil_sqrt(x):
        v = isqrt(x)
        return v + (v * v < x)

    def cosine(j):
        if j > 128:
            return cosine(256 - j)
        if j > 64:
            lo, hi = cosine(128 - j)
            return -hi, -lo
        if j == 0:
            return unit, unit
        if j == 64:
            return 0, 0
        lo, hi = cosine(2 * j)
        return isqrt((unit + lo) * unit // 2), ceil_sqrt((unit + hi) * unit // 2)

    factors = [max(unit, ceil_sqrt(2 * (unit + cosine(j)[1]) * unit)) for j in range(256)]
    total = sum(
        prod(factors[(b * j + 128 * c) % 256] for j in range(1, 128))
        for b in range(256)
        for c in range(2)
        if b or c
    )
    # This is the prior character-product envelope, rounded upward.
    value = (total + 512 * unit**127 - 1) // (512 * unit**127)
    return value


def ordinary_incidence_arithmetic():
    states = Counter({(i, i, i): 1 for i in range(3)})
    for _ in range(6):
        nxt = Counter()
        paths = defaultdict(list)
        for (a, n, i), v in states.items():
            paths[a].append((n, i, v))
        for a, tab in paths.items():
            for n, i, v in tab:
                for l, j, z in tab:
                    if l + n > 131:
                        continue
                    weight = (v * z) << (160 * int(i == 1 or j == 1) + int(i == j == 1))
                    for k in range(3):
                        nxt[a + k, n + l + k, k] += weight
        states = nxt
    totals = defaultdict(Counter)
    for (target, size, root), word in states.items():
        if size != 129:
            continue
        for index in range(64):
            count, word = word % 2**160, word >> 160
            m = index + int(root == 1)
            for loss in range(4):
                length = max(0, min(63, m - loss))
                totals[target][loss] += count * 2**loss * (68 // (68 - length))
        assert word == 0
    frequencies = ({0: 29296, 1: 3424, 2: 48}, {0: 124, 1: 4}, {0: 8}, {0: 2}, {0: 1})
    # Rank-loss frequencies and the underlying BLS exclusions are prior inputs.
    cap = max(
        max(
            [F(row[0])]
            + [F(sum(v * row[j + 1] for j, v in f.items()), sum(f.values())) for f in frequencies]
        )
        for row in totals.values()
    )
    assert cap <= U
    return cap


def single_label():
    masks = {0: 1}
    for depth in range(1, 8):
        masks = {t: sum(masks.get(t - i, 0) ** 2 for i in range(3)) for t in range(2 * depth + 1)}
    maximum_masks = max(masks.values())
    assert maximum_masks == 10206486516250019296066673
    assert maximum_masks * 2**63 < 2**160
    unoriented = vector_caps((1, 1, 1))
    assert max(max(row.values()) for row in unoriented.values()) == MASKS_PER_VECTOR
    error = fourier_error()
    assert error == 827888100757795642
    caps = vector_caps()
    single = max(
        max(row.values()) // 512 + MASKS_PER_VECTOR * error
        for (size, _), row in caps.items()
        if size == 129
    )
    assert single == 196296277998800481608212895343736760
    assert ordinary_incidence_arithmetic() <= U
    return single, 64 * maximum_masks * H


def marked_partition(marks, p, q, w, depth=7):
    prev = [[1]]
    for level in range(1, depth + 1):
        limit = min(marks, 2 ** (level + 1) - 2)
        curr = [[0] * (2 * level + 1) for _ in range(limit + 1)]
        for i, left in enumerate(prev):
            for j in range(min(i + 1, limit + 1 - i)):
                pair = [x * y for x, y in zip(left, prev[j], strict=True)]
                for r in range(min(2, limit - i - j) + 1):
                    coefficients = (
                        (q * w) ** 2,
                        p * q * w * ((2 - r) * w + r),
                        p * p * w ** (2 - r),
                    )
                    row = curr[i + j + r]
                    for a in range(2 * level + 1):
                        value = sum(
                            coefficients[b] * pair[a - b]
                            for b in range(3)
                            if 0 <= a - b < len(pair)
                        )
                        row[a] = max(row[a], value)
        prev = curr
    return F(max(prev[marks]), (q * w) ** (2 ** (depth + 1) - 2))


def old_far(marks, p, q, w, exponent, pole):
    cutoff = F(exponent, w.bit_length() - 1)
    low = marked_partition(marks, p, q, w) * 2**exponent * F(q, p) ** 129
    regular = F(marks * H * U + pole, (cutoff - 1) * H)
    opposite = F(marks * H * (3 * 10**30) + pole, cutoff * H)
    return max(low + regular, (1 + F(q, p)) * low + regular + opposite)


def union_bounds(single, pole):
    off_grid = 3 * F(H * single + 254 * H * U + pole, H + 132)
    assert off_grid < B
    independent_centers = B // off_grid
    assert independent_centers == 258
    print("one off-grid center upper bound:", off_grid.numerator // off_grid.denominator)
    print("centers excluded using only this bound:", independent_centers)
    top = 153417495687291830702750301731284298590
    other = 132526434114440420700228186687331885170
    one = 54779658828376362611629642186336355
    slots = (H + 131) // 132
    tau = 1897217860294651519686881360923731712
    excess = 2052091486024250987208707401593346956920
    error = MASKS_PER_VECTOR * 827888100757795642
    marked = F(slots * tau + excess, 512) + slots * error

    def near(lo, hi):
        ordinary = top if lo == 0 else marked + F(H * one + hi * U + pole, lo)
        return max(other, ordinary + F(hi * (3 * 10**30) + pole, 132)) + F(hi * U + pole, 132)

    far = {
        m: old_far(m, p, q, w, e, pole)
        for m, p, q, w, e in (
            (119, 5, 2, 8, 55),
            (75, 7, 4, 16, 14),
            (60, 13, 8, 16, 5),
            (45, 11, 8, 16, 5),
        )
    }
    count = 2354
    cases = [
        max(near(0, 10000), off_grid) + (count - 1) * 3 * far[119],
        max(near(10000, H), off_grid) + (count - 1) * 3 * far[119],
        max(near(H, 45 * H), off_grid) + (count - 1) * 3 * far[75],
        max(far[45], off_grid) + (count - 1) * 3 * far[60],
    ]
    for index, bound in enumerate(cases, 1):
        assert bound < B
        print(
            "2354-center case / floor / integer budget margin:", index, int(bound), B - int(bound)
        )
    assert 131 * H + 131 == 549453955
    assert 256 * H - (131 * H + 130) == 524287870
    return cases


def small_controls():
    """Independent subset enumeration tests both tree recurrences at depth two."""
    # Three inverse-pair nodes: root and two leaves, each with two elements.
    caps = vector_caps(depth=1, sizes=tuple(range(7)))
    exact = Counter()
    for bits in range(64):
        occupancies = [(bits >> (2 * i) & 1) + (bits >> (2 * i + 1) & 1) for i in range(3)]
        root, left, right = occupancies
        if left != right:
            continue
        exact[sum(occupancies), root + left] += 1
    assert all(sum(row.values()) >= exact[key] for key, row in caps.items())
    # Exhaust every placement of marks and every selected subset, without a recurrence.
    p, q, w = 3, 2, 4
    for marks in range(7):
        actual = F(0)
        for selected_marks in combinations(range(6), marks):
            sums = Counter()
            marked = set(selected_marks)
            for bits in range(64):
                root = (bits & 1) + ((bits >> 1) & 1)
                left = ((bits >> 2) & 1) + ((bits >> 3) & 1)
                right = ((bits >> 4) & 1) + ((bits >> 5) & 1)
                if left != right:
                    continue
                selected = [i for i in range(6) if bits >> i & 1]
                sums[root + left] += F(p, q) ** len(selected) * F(1, w) ** len(
                    marked.intersection(selected)
                )
            actual = max(actual, max(sums.values()))
        assert actual <= marked_partition(marks, p, q, w, depth=2)
    # In the smallest tree there is only one admissible sibling difference, zero.
    assert all(sum(row.values()) == exact[key] for key, row in caps.items())
    print("independent small-tree controls: passed")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--full-census",
        action="store_true",
        help="also check all 3,275,520 line pairs without orbit reduction",
    )
    args = parser.parse_args()
    small_controls()
    residue_census(args.full_census)
    single, pole = single_label()
    union_bounds(single, pole)
    print(
        "PASS: exact census and numerical bounds; geometric and prior lattice inputs are documented"
    )


if __name__ == "__main__":
    main()
