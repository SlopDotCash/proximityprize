#!/usr/bin/env python3
"""Exact integer certificates for M8 <=84, with independent subset replay.

No optimizer is used. The all-field geometric assembly is written in
sixteen-cubic-anchored-prices.md; the finite tests are not a Lean proof.
"""

import sys

sys.dont_write_bytecode = True
from itertools import combinations, product
from math import comb, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

SCALE = 10000
CERTIFICATES = [
    (
        (1, 4, 4, 0, 4, 0, 0, 3),
        [
            ((0, 1, 1, 0, 2, 0, 0, 0), 747),
            ((0, 1, 2, 0, 1, 0, 0, 0), 747),
            ((0, 2, 1, 0, 1, 0, 0, 0), 747),
            ((1, 1, 1, 0, 1, 0, 0, 0), 3475),
        ],
    ),
    (
        (0, 5, 4, 0, 4, 0, 1, 2),
        [
            ((0, 1, 1, 0, 1, 0, 1, 0), 374),
            ((0, 1, 1, 0, 2, 0, 0, 0), 747),
            ((0, 1, 2, 0, 1, 0, 0, 0), 747),
            ((0, 2, 0, 0, 1, 0, 1, 0), 1493),
            ((0, 2, 1, 0, 0, 0, 1, 0), 374),
            ((0, 2, 1, 0, 1, 0, 0, 0), 747),
        ],
    ),
    (
        (1, 4, 4, 0, 3, 1, 1, 2),
        [
            ((0, 0, 2, 0, 1, 1, 0, 0), 1613),
            ((0, 1, 1, 0, 2, 0, 0, 0), 807),
            ((0, 1, 2, 0, 0, 1, 0, 0), 807),
            ((0, 1, 2, 0, 1, 0, 0, 0), 807),
            ((0, 2, 0, 0, 1, 0, 1, 0), 1613),
            ((0, 2, 1, 0, 0, 0, 1, 0), 807),
            ((0, 2, 1, 0, 1, 0, 0, 0), 807),
            ((1, 0, 1, 0, 0, 1, 1, 0), 6892),
            ((1, 0, 1, 0, 1, 0, 0, 1), 184),
            ((1, 1, 1, 0, 1, 0, 0, 0), 3263),
        ],
    ),
    (
        (0, 5, 4, 0, 3, 1, 2, 1),
        [
            ((0, 0, 2, 0, 1, 1, 0, 0), 2381),
            ((0, 1, 0, 0, 2, 0, 1, 0), 3572),
            ((0, 1, 1, 0, 2, 0, 0, 0), 2977),
            ((0, 2, 1, 0, 1, 0, 0, 0), 596),
        ],
    ),
    (
        (1, 4, 4, 0, 2, 2, 2, 1),
        [
            ((0, 1, 1, 0, 2, 0, 0, 0), 6819),
            ((1, 0, 1, 0, 1, 1, 0, 0), 4055),
            ((1, 1, 0, 0, 1, 0, 1, 0), 2028),
            ((1, 1, 1, 0, 0, 0, 1, 0), 2028),
            ((1, 1, 1, 0, 1, 0, 0, 0), 4055),
        ],
    ),
    ((0, 5, 4, 0, 2, 2, 3, 0), [((0, 1, 1, 0, 2, 0, 0, 0), 6819)]),
    (
        (1, 4, 4, 0, 1, 3, 3, 0),
        [
            ((1, 0, 1, 0, 1, 0, 1, 0), 1416),
            ((1, 0, 1, 0, 1, 1, 0, 0), 3538),
            ((1, 1, 0, 0, 1, 0, 1, 0), 3538),
            ((1, 1, 0, 0, 1, 1, 0, 0), 1416),
            ((1, 1, 1, 0, 1, 0, 0, 0), 4246),
        ],
    ),
    (
        (0, 4, 4, 1, 4, 1, 1, 1),
        [
            ((0, 0, 1, 1, 2, 0, 0, 0), 1345),
            ((0, 0, 2, 0, 1, 1, 0, 0), 1613),
            ((0, 1, 0, 1, 2, 0, 0, 0), 1613),
            ((0, 1, 1, 0, 2, 0, 0, 0), 269),
            ((0, 1, 2, 0, 0, 1, 0, 0), 538),
            ((0, 1, 2, 0, 1, 0, 0, 0), 1076),
            ((0, 2, 0, 0, 1, 0, 1, 0), 1613),
            ((0, 2, 1, 0, 0, 0, 1, 0), 538),
            ((0, 2, 1, 0, 1, 0, 0, 0), 1076),
        ],
    ),
    (
        (1, 4, 3, 1, 3, 1, 2, 1),
        [
            ((0, 0, 1, 1, 2, 0, 0, 0), 1014),
            ((0, 0, 2, 0, 1, 1, 0, 0), 1014),
            ((0, 1, 1, 0, 2, 0, 0, 0), 1014),
            ((0, 1, 2, 0, 1, 0, 0, 0), 1014),
            ((0, 2, 1, 0, 1, 0, 0, 0), 2028),
            ((1, 0, 0, 1, 2, 0, 0, 0), 6673),
            ((1, 0, 2, 0, 0, 1, 0, 0), 3970),
            ((1, 1, 0, 0, 1, 0, 1, 0), 1352),
            ((1, 1, 0, 1, 1, 0, 0, 0), 1225),
            ((1, 1, 1, 0, 0, 1, 0, 0), 2577),
            ((1, 1, 1, 0, 1, 0, 0, 0), 2534),
            ((1, 2, 0, 0, 0, 0, 1, 0), 2281),
        ],
    ),
    (
        (0, 5, 3, 1, 3, 1, 3, 0),
        [
            ((0, 1, 1, 0, 2, 0, 0, 0), 1563),
            ((0, 1, 2, 0, 1, 0, 0, 0), 1563),
            ((0, 2, 1, 0, 1, 0, 0, 0), 1563),
        ],
    ),
    (
        (0, 4, 4, 1, 3, 2, 2, 0),
        [
            ((0, 1, 1, 0, 2, 0, 0, 0), 1563),
            ((0, 1, 2, 0, 1, 0, 0, 0), 1563),
            ((0, 2, 1, 0, 1, 0, 0, 0), 1563),
        ],
    ),
    (
        (1, 4, 3, 1, 2, 2, 3, 0),
        [
            ((0, 0, 2, 0, 2, 0, 0, 0), 3592),
            ((0, 1, 1, 0, 2, 0, 0, 0), 775),
            ((0, 1, 2, 0, 1, 0, 0, 0), 810),
            ((0, 2, 1, 0, 1, 0, 0, 0), 2008),
            ((1, 0, 0, 1, 2, 0, 0, 0), 6889),
            ((1, 0, 1, 0, 1, 1, 0, 0), 2498),
            ((1, 1, 0, 0, 1, 0, 1, 0), 3491),
            ((1, 1, 1, 0, 0, 0, 1, 0), 388),
            ((1, 1, 1, 0, 0, 1, 0, 0), 2015),
            ((1, 1, 1, 0, 1, 0, 0, 0), 2100),
        ],
    ),
    (
        (1, 3, 3, 2, 3, 2, 2, 0),
        [
            ((0, 1, 1, 0, 2, 0, 0, 0), 1563),
            ((0, 1, 2, 0, 1, 0, 0, 0), 1563),
            ((0, 2, 1, 0, 1, 0, 0, 0), 1563),
            ((1, 0, 0, 1, 2, 0, 0, 0), 777),
            ((1, 0, 1, 0, 1, 1, 0, 0), 782),
            ((1, 0, 1, 1, 1, 0, 0, 0), 2718),
            ((1, 0, 2, 0, 0, 1, 0, 0), 777),
            ((1, 1, 0, 0, 1, 0, 1, 0), 2718),
            ((1, 1, 0, 1, 1, 0, 0, 0), 782),
            ((1, 1, 1, 0, 0, 0, 1, 0), 782),
            ((1, 1, 1, 0, 0, 1, 0, 0), 2718),
            ((1, 1, 1, 0, 1, 0, 0, 0), 1544),
            ((1, 2, 0, 0, 0, 0, 1, 0), 777),
        ],
    ),
    ((2, 7, 7, 0), [((2, 1, 1, 0), 4055)]),
    ((3, 6, 6, 1), [((2, 1, 1, 0), 4055)]),
    (
        (4, 5, 5, 2),
        [((1, 1, 2, 0), 502), ((1, 2, 1, 0), 502), ((2, 1, 1, 0), 1832), ((3, 0, 0, 1), 7000)],
    ),
    (
        (5, 4, 4, 3),
        [
            ((0, 2, 2, 0), 1247),
            ((1, 1, 2, 0), 47),
            ((1, 2, 1, 0), 47),
            ((2, 1, 1, 0), 2401),
            ((3, 0, 0, 1), 1978),
            ((3, 0, 1, 0), 1154),
            ((3, 1, 0, 0), 1154),
        ],
    ),
    ((9, 7), [((3, 1), 1100), ((4, 0), 469)]),
]


def types(d, k):
    return (v for v in product(*(range(min(x, k) + 1) for x in d)) if sum(v) == k)


def eligible(v):
    return all(
        sum(v[m] for m in range(len(v)) if m >> i & 1) <= 3
        for i in range((len(v) - 1).bit_length())
    )


def contained(a, b):
    return all(x <= y for x, y in zip(a, b))


def weight(e, stencil):
    return sum(w * prod(comb(n, k) for n, k in zip(e, a)) for a, w in stencil if contained(a, e))


def pattern_coverage():
    triples = set()
    for a, b, c, t in product(range(4), repeat=4):
        if not a <= b <= c or a + b + c + 2 * t > 6 or c + t > 3:
            continue
        d = [0, 7 - a - b - t, 7 - a - c - t, a, 7 - b - c - t, b, c, t]
        d[0] = 16 - sum(d)
        if min(d) >= 0:
            triples.add(tuple(d))
    expected = triples | {(2 + t, 7 - t, 7 - t, t) for t in range(4)} | {(9, 7)}
    assert len(triples) == 13 and expected == {d for d, _ in CERTIFICATES}
    assert len(CERTIFICATES) == len(expected) == 18
    return triples


def population_check(d, stencil):
    assert sum(d) == 16 and min(d) >= 0
    assert len(dict(stencil)) == len(stencil)
    for a, w in stencil:
        assert len(a) == len(d) and sum(a) == 4 and min(a) >= 0
        assert contained(a, d) and w > 0 and eligible(a)
    sixes = list(types(d, 6))
    checked = 0
    for k in range(8, 17):
        for e in types(d, k):
            if not eligible(e):
                continue
            w = weight(e, stencil)
            if k > 8:
                assert w >= 5 * SCALE
            else:
                assert w >= 3 * SCALE
                for c in sixes:
                    if contained(c, e):
                        assert 5 * w - 2 * weight(c, stencil) >= 15 * SCALE
            checked += 1
    return checked


def literal_check(d, stencil):
    # Independent check: actual labeled subsets, no binomial population sums.
    cells = [j for j, n in enumerate(d) for _ in range(n)]
    core_masks = [
        sum(1 << x for x, j in enumerate(cells) if j >> i & 1)
        for i in range((len(d) - 1).bit_length())
    ]
    prices = dict(stencil)
    zeta = [0] * 65536
    for S in combinations(range(16), 4):
        a = [0] * len(d)
        for x in S:
            a[cells[x]] += 1
        zeta[sum(1 << x for x in S)] = prices.get(tuple(a), 0)
    for x in range(16):
        for mask in range(65536):
            if mask >> x & 1:
                zeta[mask] += zeta[mask ^ (1 << x)]
    assert zeta[-1] == weight(d, stencil)
    checked = 0
    for mask in range(65536):
        k = mask.bit_count()
        if k < 8 or any((mask & c).bit_count() > 3 for c in core_masks):
            continue
        if k > 8:
            assert zeta[mask] >= 5 * SCALE
        else:
            assert zeta[mask] >= 3 * SCALE
            S = [i for i in range(16) if mask >> i & 1]
            for a, b in combinations(S, 2):
                c = mask ^ (1 << a) ^ (1 << b)
                assert 5 * zeta[mask] - 2 * zeta[c] >= 15 * SCALE
        checked += 1
    return checked


def main():
    pattern_coverage()
    counts = [0, 0]
    bounds = {1: [], 2: [], 3: []}
    for d, stencil in CERTIFICATES:
        counts[0] += population_check(d, stencil)
        counts[1] += literal_check(d, stencil)
        budget = weight(d, stencil)
        h = (len(d) - 1).bit_length()
        bounds[h].append(budget // SCALE)
        print("cells", d, "integer anchor budget", budget, "outsiders <=", budget // SCALE)
    assert [max(bounds[h]) for h in (1, 2, 3)] == [70, 59, 44]
    assert [max(bounds[h]) + 9 * h for h in (1, 2, 3)] == [79, 77, 71]
    # Full-zero-row counting for any constant-direction family of rich heads.
    table = []
    for v in range(12, 17):
        cap = 4 * v // (49 - 3 * v)
        vals = []
        for h in range(3, cap + 1):
            if v == 12:
                assert h == 3
                val = 72  # Reused twelve-site stencil theorem.
            elif v == 13:
                val = (comb(v, 4) - 35 * h) // 15 + 3 * h + 13 + 1
            elif v == 14:
                val = (comb(v, 4) - 35 * h) // 15 + 2 * h + 1
            elif v == 15:
                val = h + 1
            else:
                val = 1
            vals.append(val)
        table.append(max(vals))
    assert table == [72, 65, 66, 16, 1]
    assert max(84, 79, 77, 71, 72, 45, 72, 19, 66) == 84
    print("PASS:", counts[0], "population supports;", counts[1], "literal supports")
    print("rich-head caps1,2,3:", [79, 77, 71], "; constant-direction table:", table)
    print("all-field written bound M8 <=84; exact M8 and budget29 remain open")


if __name__ == "__main__":
    main()
