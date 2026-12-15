#!/usr/bin/env python3
"""Exact counts for the linear-twist restrictions in eighth-planar-progress.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from collections import Counter
from itertools import permutations, product
from math import comb

N = 2**30
K = N // 8
P = N * (2**129 + 13) + 1
R0, R1, R2, R3 = 20_607_410, 2_280_700, 397_364, 110_297


def graph_cap(j, a, b, c, d):
    assert 1 <= a <= N and 1 <= a * c <= N
    assert a - 1 + N * (c - 1) < P and 1 <= d < P
    assert j * d * (a + d - 1) < a * b * c
    return (a - 1 + N * (c + b - 2)) // (j * d)


def graph_replay(p, n):
    """Check both graph involutions for every element of PGL2(F_p)."""
    h = [i for i in range(1, p) if pow(i, n, p) == 1]
    assert len(h) == n
    counts = Counter()
    for a, b, c, d in product(range(p), repeat=4):
        if not (a*d-b*c) % p or (a or b or c or d) != 1:
            continue

        def hit(x, y):
            return (y * (c * x + d) - a * x - b) % p == 0

        def div(x, y):
            return x * pow(y, -1, p) % p

        source = [(x, y) for x in h for y in h if hit(x, y)]
        if not source:
            continue
        images = [source]
        if a and d:
            r = div(-d, a)
            images.append([(r * y % p, div(x, r)) for x, y in source])
        if b and c:
            s = div(-b, c)
            images += [[(div(s, y), div(s, x)) for x, y in z] for z in images.copy()]
        cosets = {}
        for z in images:
            assert len(set(z)) == len(source)
            assert all(hit(x, y) for x, y in z)
            pairs = {(pow(x, n, p), pow(y, n, p)) for x, y in z}
            assert len(pairs) == 1
            cosets[pairs.pop()] = z
        if a and b and c and d:
            assert set(cosets) == {
                (pow(x, n, p), pow(y, n, p))
                for x, y in ((1, 1), (r, div(1, r)), (s, s), (r*s, div(s, r)))
            }
        assert len({x for z in cosets.values() for x, y in z}) == len(cosets) * len(source)
        counts[len(cosets)] += 1
    print(f'PGL2(F_{p}), subgroup order {n}, nonempty graphs by coset count', dict(counts))


def price(m, residual):
    return K - 4 * residual - 35 - 5*m


def main():
    caps = {
        1: graph_cap(1, 1_049_601, 2043, 1023, 1_046_527),
        2: graph_cap(2, 831_713, 2577, 1291, 831_713),
        4: graph_cap(4, 660_764, 3253, 1625, 660_764),
    }
    assert caps == {1: 3_143_679, 2: 2_495_504, 4: 1_980_875}
    print('Stepanov caps', caps)
    assert 4 * (K - R0 - 2) > 3 * K + 5
    print('full-edge exclusion, margin', 4 * (K - R0 - 2) - (3 * K + 5))
    for m, j, residual in [(4,1,R0), (6,1,R0), (8,1,R1), (10,2,R1), (12,4,R2)]:
        need, have = price(m, residual), comb(m, 2) * caps[j]
        print(f'm={m}, J={j}, residual={residual}, need={need}, cap={have}')
        assert need > have
    for residual in [R1, R2, R3]:
        need = price(10, residual) - 45 * caps[2]
        print('m=10, residual', residual, 'at least this many single-coset pairs',
              1 + (need - 1) // (caps[1] - caps[2]))
    q = 44_739_242
    assert 6*q == 2 * (K-2)
    need = price(6, R2)
    assert max(a*q + (15-a)*caps[1] for a in range(3)) < need
    opposite = need - 12 * caps[1]
    print('m=6, three opposite pairs, opposite hits at least', opposite)
    assert 2 * opposite > 3 * q
    # For every pairing of the six marked parameters, check the domain overlaps.
    owners = [{0, 1}, {0, 1}, {1, 2}, {1, 2}, {2, 0}, {2, 0}]
    for sigma in permutations(range(6)):
        if any(sigma[sigma[i]] != i or sigma[i] == i for i in range(6)):
            continue
        for i in range(3):
            assert max(sum(i in owners[t] and j in owners[sigma[t]] for t in range(6))
                       for j in range(3)) >= 3
    assert (K-30) - 2 - 12 - 8 - 4 - (5*R2+15) > 2 * (R2+3)
    graph_replay(17, 4)
    graph_replay(41, 8)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with Python assertions enabled.')
    main()
