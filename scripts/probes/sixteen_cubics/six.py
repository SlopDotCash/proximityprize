"""Six agreements for length-16 cubics. Run with python3 -B.

The geometric argument and the transfer to large characteristic are in
docs/research/proximity-gap/six-cubic-agreements.md. Only integers are used.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: six.py")


from collections import Counter
from itertools import combinations, pairwise, product
from math import comb

# Coefficients in Z[z]/(z^8+1), in increasing order.
ZERO = (0,) * 8
ONE = (1,) + (0,) * 7
SITES = range(16)


def root(i):
    a = [0] * 8
    a[i % 8] = 1 if i % 16 < 8 else -1
    return tuple(a)


def scale(n, a):
    return tuple(n * x for x in a)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def mul(a, b):
    c = [0] * 8
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[(i + j) % 8] += x * y * (1 if i + j < 8 else -1)
    return tuple(c)


def total(values):
    value = ZERO
    for v in values:
        value = add(value, v)
    return value


def conjugate(a, h=-1):
    return total(scale(c, root(h * i)) for i, c in enumerate(a) if c)


def norm(a):
    value = ONE
    for h in range(1, 16, 2):
        value = mul(value, conjugate(a, h))
    assert value[1:] == ZERO[1:]
    return value[0]


# The six omitted sites have received value zero.
CENTRE = {
    3: (-1, 0, 1, 0, -1, 0, 0, 0),
    4: (0, 0, 1, -1, -1, 1, 0, 0),
    5: (1, 0, -1, 0, 0, 0, 0, 0),
    6: (0, -1, 0, 0, 1, 0, -1, -1),
    7: ONE,
    11: (0, 0, 0, 0, 0, 0, -1, 0),
    12: (0, 0, 1, 1, -1, -1, 0, 0),
    13: (1, 0, 1, 0, 0, 0, 0, 0),
    14: (0, 1, 0, 0, 1, 0, -1, 1),
    15: (0, 0, 1, 0, -1, 0, 1, 0),
}


def doubled_inverse(i, j):
    """Return 2/(z^i-z^j) without division."""
    k = next(k for k in (1, 2, 4, 8) if (i - j) * k % 16 == 8)
    v = scale(-1, total(root((i - j) * h - j) for h in range(k)))
    assert mul(v, sub(root(i), root(j))) == scale(2, ONE)
    return v


def interpolate(indices, inverse):
    """Coefficients of eight times the cubic through the four specified sites."""
    poly = [ZERO] * 4
    for i in indices:
        term = [CENTRE.get(i, ZERO)]
        for j in indices:
            if i == j:
                continue
            # Multiply successively by 2(X-z^j)/(z^i-z^j).
            term = [
                mul(inverse[i, j], sub(a, mul(root(j), b)))
                for a, b in zip([ZERO] + term, term + [ZERO])
            ]
        poly = [add(a, b) for a, b in zip(poly, term)]
    return tuple(poly)


def witness():
    centre = tuple(scale(8, CENTRE.get(i, ZERO)) for i in SITES)
    inv = {(i, j): doubled_inverse(i, j) for i in SITES for j in SITES if i != j}
    words = {}
    for indices in combinations(SITES, 4):
        poly = interpolate(indices, inv)
        if poly not in words:
            values = tuple(
                total(mul(c, root(i * j)) for j, c in enumerate(poly)) for i in SITES
            )
            hits = frozenset(i for i in SITES if values[i] == centre[i])
            words[poly] = values, hits
        assert words[poly][1].issuperset(indices)
    profile = Counter(len(hits) for _, hits in words.values())
    assert profile == {4: 1165, 5: 68, 6: 21}
    assert sum(comb(h, 4) * n for h, n in profile.items()) == comb(16, 4)

    supports = set()
    norms = Counter()
    pair_degrees = Counter()
    for values, hits in words.values():
        if len(hits) == 6:
            supports.add(hits)
            pair_degrees.update(combinations(sorted(hits), 2))
            for i in set(SITES) - hits:
                norms[norm(sub(values[i], centre[i]))] += 1
    expected = {
        21: 8,
        24: 16,
        25: 32,
        26: 10,
        27: 32,
        28: 32,
        29: 16,
        30: 24,
        31: 24,
        32: 16,
    }
    assert norms == {2**e: count for e, count in expected.items()}
    assert len(supports) == 21 and sum(norms.values()) == 210
    assert max(pair_degrees.values()) == pair_degrees[1, 15] == pair_degrees[9, 15] == 7
    print("Hit counts for the fixed centre", dict(sorted(profile.items())))
    print("Mismatch norm exponents and multiplicities", expected)

    # Guarantee that all same-site coincidences transfer, including those
    # between interpolants that are not among the 21 witness polynomials.
    maximum = 0
    for i in SITES:
        values = {v[i] for v, _ in words.values()} | {centre[i]}
        for a in values:
            assert conjugate(a) == mul(root(21 - 3 * i), a)
            maximum = max(maximum, sum(map(abs, a)))
    assert maximum == 2560 and (2 * maximum) ** 8 < (2**66) ** 2
    return centre, tuple(words.values())


def neighbourhood(centre, words):
    """Optimize over every change at exactly one or exactly two coordinates."""
    one = two = 0
    for i in SITES:
        fixed = 0
        votes = Counter()
        for v, hits in words:
            left = len(hits) - (i in hits)
            if left >= 6:
                fixed += 1
            if left == 5 and v[i] != centre[i]:
                votes[v[i]] += 1
        one = max(one, fixed + max(votes.values(), default=0))
    for i, j in combinations(SITES, 2):
        fixed = 0
        rows, cols, joint = Counter(), Counter(), Counter()
        for v, hits in words:
            left = len(hits) - (i in hits) - (j in hits)
            a, b = v[i], v[j]
            if left >= 6:
                fixed += 1
            elif left == 5:
                if a != centre[i]:
                    rows[a] += 1
                if b != centre[j]:
                    cols[b] += 1
                if a != centre[i] and b != centre[j]:
                    joint[a, b] -= 1
            elif left == 4 and a != centre[i] and b != centre[j]:
                joint[a, b] += 1
        candidates = set(product(rows, cols)) | set(joint)
        best = max(max(rows.values(), default=0), max(cols.values(), default=0))
        for a, b in candidates:
            best = max(best, rows[a] + cols[b] + joint[a, b])
        two = max(two, fixed + best)
    assert (one, two) == (19, 18)
    print("Maximum after exactly one or two changes", one, two)


def row_heights():
    """Norm bound for every collinearity row, including its inverse-root row."""
    heights = Counter()
    for i, j, k in combinations(SITES, 3):
        pairs = ((j, k), (k, i), (i, j))
        row = tuple(sub(root(a), root(b)) for a, b in pairs)
        reverse = tuple(sub(root(-a), root(-b)) for a, b in pairs)
        unit = scale(-1, root(-i - j - k))
        weighted = tuple(mul(root(h), v) for h, v in zip((i, j, k), row))
        assert total(row) == total(weighted) == ZERO
        assert reverse == tuple(mul(unit, v) for v in weighted)
        squared = total(mul(v, conjugate(v)) for v in row)
        height = ONE
        for h in (1, 3, 5, 7):
            height = mul(height, conjugate(squared, h))
        assert height[1:] == ZERO[1:]
        heights[height[0]] += 1
    assert norm(sub(ONE, root(1))) == 2
    assert sum(heights.values()) == 560 and max(heights) == 4096
    assert (max(heights) // 2) ** 12 == (2**66) ** 2
    print(
        "Products of conjugate row lengths and multiplicities",
        dict(sorted(heights.items())),
    )


def monotone(points):
    points = sorted(points)
    if len({x for x, _ in points}) < len(points):
        return False
    steps = [b[1] - a[1] for a, b in pairwise(points)]
    return min(steps) > 0 or max(steps) < 0


def can_be_parallel(first, second):
    """Compare signs of slopes and possible order of intercepts, using ranks only."""
    if first & second:
        return False
    rising = min(first)[1] < max(first)[1]
    if rising != (min(second)[1] < max(second)[1]):
        return False
    signs = set()
    for (x, y), (u, v) in product(first, second):
        if x == u:
            signs.add(y > v)
        if y == v:
            signs.add(x < u if rising else x > u)
    return len(signs) <= 1


def grids():
    """All order patterns for the ten affine points with at least eight grid hits."""
    grid = list(product((0, 2, 4), repeat=2))
    gaps = (-1, 1, 3, 5)
    for x, y in product(gaps, repeat=2):
        yield grid + [(x, y)]
        for i, j in grid:
            yield [p for p in grid if p != (i, j)] + [(i, y), (x, j)]
    for j, x in product((0, 2, 4), gaps):
        yield grid + [(x, j)]
        yield grid + [(j, x)]


def four_rich_lines():
    """Eleven lines with four incidences each force an impossible grid pattern."""
    configurations = quartets = linear = splits = 0
    for points in grids():
        configurations += 1
        assert len(set(points)) == len(points) == 10
        lines = [
            frozenset(pts)
            for size in (3, 4)
            for pts in combinations(points, size)
            if monotone(pts)
        ]
        for four in combinations(lines, 4):
            quartets += 1
            if any(len(a & b) > 1 for a, b in combinations(four, 2)):
                continue
            linear += 1
            triples = [line for line in four if len(line) == 3]
            for bits in product((0, 1), repeat=len(triples)):
                # Interchange the two remaining directions so the first bit is zero.
                if (bits and bits[0]) or max(bits.count(0), bits.count(1)) > 3:
                    continue
                splits += 1
                assert any(
                    bits[i] == bits[j] and not can_be_parallel(triples[i], triples[j])
                    for i, j in combinations(range(len(triples)), 2)
                )
    assert (configurations, quartets, linear, splits) == (184, 18672, 1248, 8688)
    assert 11 * 4 > 14 * 3 + 1 and 1 + 5 * 3 > 14
    assert comb(16, 2) * 10 == comb(6, 2) * 80
    print(
        "Order patterns, quartets, linear quartets, direction assignments",
        configurations,
        quartets,
        linear,
        splits,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    four_rich_lines()
    row_heights()
    neighbourhood(*witness())
    print("All six-agreement checks passed.")
