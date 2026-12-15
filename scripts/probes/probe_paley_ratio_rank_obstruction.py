#!/usr/bin/env python3
"""Finite checks for the signed matrix in the sparse five-site rank obstruction."""

from collections import Counter, defaultdict
from itertools import permutations, product
from math import prod
from random import Random


def label(p, sites):
    """Infinity is p. Use brackets so permutations involving it are tested."""
    a, b, e, c, d = sites

    def bracket(x, y):
        return (1 if x == p else -1 if y == p else x - y) % p

    def image(x):
        den = bracket(x, a) * bracket(e, b)
        return bracket(x, b) * bracket(e, a) * pow(den, -1, p) % p

    u, v = image(c), image(d)
    assert u not in (0, 1) and v not in (0, 1, u)
    cycle = bracket(a, b) * bracket(c, b) * bracket(a, d) * bracket(c, d)
    assert pow(cycle, (p - 1) // 2, p) == pow(u * (u - v), (p - 1) // 2, p)
    return u, v


def projective_count(p, arrays, rng):
    """Test common projectivity invariance including a finite pole."""
    pole = arrays[0][0]

    def move(x):
        return 0 if x == p else p if x == pole else pow(x - pole, -1, p)

    values = set(sum(arrays, []))
    for _ in range(60):
        sites = rng.sample(sorted(values), 5)
        assert label(p, sites) == label(p, list(map(move, sites)))


def run(p, n, m, rng):
    raw = [p] + rng.sample(range(p), 2 * (2 * n + m) - 1)
    a, b, e = raw[:2*n], raw[2*n:4*n], raw[4*n:]
    projective_count(p, [a, b, e], rng)
    first = 2 * (n // 2)
    arrays = [a[:first], b[:first], e, a[first:], b[first:]]
    count = Counter()
    blocks = Counter()
    graph = []
    for slots in product(*(range(len(row)) for row in arrays)):
        sites = [row[j] for row, j in zip(arrays, slots)]
        uv = label(p, sites)
        count[uv] += 1
        pairs = tuple(j // 2 for j in slots)
        blocks[pairs, uv] += (-1) ** sum(slots)
        graph.append((slots, uv))

    # For every flattening, count actual row and column degrees.
    # Independently delete the invisible coordinate from the chart formula.
    for mask in range(32):
        left = [i for i in range(5) if mask >> i & 1]
        right = [i for i in range(5) if i not in left]
        for fixed, invisible, label_index in [(left, 4, 0), (right, 3, 1)]:
            deg = Counter()
            assignments = defaultdict(set)
            for slots, uv in graph:
                key = uv[label_index], tuple(slots[i] for i in fixed)
                deg[key] += 1
                assignments[key].add(tuple(slots[i] for i in range(5)
                                           if i not in fixed and i != invisible))
            k = 1 if invisible in fixed else len(arrays[invisible])
            assert all(deg[key] == k * len(assignments[key]) for key in deg)

    denominator = (n * (n-1))**2 * m
    reserved = prod(len(row) // 2 for row in arrays)
    margins = []
    for _ in range(8):
        chosen = [[rng.randrange(2) for _ in range(len(row)//2)] for row in arrays]
        used = [[row[2*j + bit] for j, bit in enumerate(bits)]
                for row, bits in zip(arrays, chosen)]
        hist = Counter()
        for (x, c), (y, d), z in product(permutations(used[0] + used[3], 2),
                                         permutations(used[1] + used[4], 2), used[2]):
            hist[label(p, (x, y, z, c, d))] += 1
        assert sum(hist.values()) == denominator

        direct, good, ghost = Counter(), Counter(), Counter()
        for slots, uv in graph:
            omitted = sum(j % 2 != bits[j // 2] for j, bits in zip(slots, chosen))
            direct[uv] += (-1) ** omitted
            (ghost if omitted else good)[uv] += 1
        via_pairs = Counter()
        for (pairs, uv), coeff in blocks.items():
            via_pairs[uv] += coeff * (-1) ** sum(bits[j] for j, bits in zip(pairs, chosen))
        assert direct == via_pairs
        assert sum(good.values()) == reserved
        assert all(hist[k] >= v for k, v in good.items())
        assert all(abs(v) <= count[k] for k, v in direct.items())
        overlap = sum(v * ghost[k] for k, v in hist.items())
        pairing = sum(v * direct[k] for k, v in hist.items())
        assert pairing >= reserved - overlap
        margins.append((pairing, overlap))

    # For fixed four sites, a full random scaling is uniform on the nonzero
    # line. Excluding the two forbidden scalings deletes precisely u=1, v=1.
    x, c, y, d = a[0], a[1], b[0], b[1]
    pair_set = {label(p, (x, y, z, c, d))
                for z in range(p+1) if z not in (x, y, c, d)}
    ratios = {v * pow(u, -1, p) % p for u, v in pair_set}
    assert len(ratios) == 1 and len(pair_set) == p-3
    ratio = ratios.pop()
    assert pair_set == {(t, t * ratio % p) for t in range(1, p)
                        if t != 1 and t * ratio % p != 1}

    print(f"p={p} N={n} M={m} candidates={len(graph)} labels={len(count)} "
          f"peak={max(count.values())} denominator={denominator} reserved={reserved} "
          f"min_pairing={min(x for x, _ in margins)} max_ghost={max(y for _, y in margins)}")


if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    random_source = Random(151001)
    for prime, size, auxiliary_size in [(257, 5, 5), (2053, 5, 8), (8191, 6, 9)]:
        run(prime, size, auxiliary_size, random_source)
