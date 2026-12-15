#!/usr/bin/env python3
"""Verify two quarter-rate list witnesses selected with pair-overlap penalties."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations
from pathlib import Path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

from probe_oriented_fiber_lists import oriented_counter, signature_pool
from probe_quarter_coset_lists import require
from probe_rotated_locator_union import (
    LENGTH, PRIMES, SOURCE, check_signed_factors, overlaps, relative_mode,
)

# All indices below the prefix are selected. Bit j selects rank prefix+j.
# The most significant hexadecimal digit appears first, as for int(text, 16).
CASES = (
    (12, 1680,
     'ff000000ffffffffff00ffffffffff00000000ffff000000ff000000ff00000000ff000000000000ffff'
     'ffffff0000ffffffff00ff00ffffffffff00000000ffffffffffff00000000ffff0000ffffffffffff07'
     'feffffffff0000ffffffffffffffffffff0000',
     (2162, 1088872068, 14893542, 30968, 2673, 1074017513, 23280, 771728657)),
    (15, 4284,
     '2a66a0aa06565aa60a9aaa6969699a6aa66656a966a9aaa6a0a06660a9a0950060a69a6a0a0aa8e9a0aa'
     'aa600af09a9af95a555fff556fff5595f659569599656f695555f99599ffaff595555555f95a9fa965f9'
     '659af9959665f9ddff5f555996f9999ffaf959fff6ff55555ffff6',
     (4769, 2166222587, 18582533, 45978, 9485, 2147714487, 10553, 771741384)),
)


def census(binary, order, size, product, palettes):
    request = [f"{order} {size} {product}"]
    for a, row in enumerate(palettes):
        for vector, exponent in sorted(row):
            request.append(" ".join(map(str, (a, exponent, *vector))))
    output = run([binary], input="\n".join(request) + "\n", text=True, stdout=PIPE, check=True)
    rows = [tuple(map(int, line.split())) for line in output.stdout.splitlines()]
    require(len(rows) == 2 and all(len(row) == 3 for row in rows), 'incomplete census')
    require(rows[0][2] == rows[1][2], 'fourfold counts disagree')
    return rows


def check_small_boards(binary):
    for order, size, product in [(8, 3, 1), (16, 4, 0), (16, 5, 7), (32, 6, 15)]:
        step = order // 4
        ordinary = [j for j in range(order) if j % step]
        sets = [s for s in combinations(ordinary, size) if sum(s) % order == product]
        modes = [[relative_mode(s, a*step, order) for s in sets] for a in range(4)]
        for stride in [1, 2, 3, 0]:
            palettes = [set(sorted(set(row))[a % stride::stride]) if stride else set()
                        for a, row in enumerate(modes)]
            hits = [{i for i, mode in enumerate(row) if mode in palette}
                    for row, palette in zip(modes, palettes, strict=True)]
            rows = census(binary, order, size, product, palettes)
            for a, row in enumerate(rows):
                opp = hits[a] & hits[a+2]
                left, right = hits[(a+1) % 4], hits[(a+3) % 4]
                require(row == (len(opp), len(opp & (left ^ right)), len(opp & left & right)),
                        'incorrect higher multiplicities')
            singles = sum(map(len, hits))
            pairs = sum(len(x & y) for x, y in combinations(hits, 2))
            require(singles-pairs+sum(r[1] for r in rows)+3*rows[0][2] == len(set.union(*hits)),
                    'incorrect union')
        print(f'Order {order}, size {size}, checked four palettes on {len(sets)} subsets.')


def production(binary, union_binary):
    size, order, h = 17, 64, LENGTH//64
    count = oriented_counter(order, size, range(0, order, 16))
    pool = signature_pool(16, range(1, 6), 3, size, 12000)
    histograms = {tuple(v): count(v) for _, v in pool}
    for prime, (product, prefix, bits, expected) in zip(PRIMES, CASES, strict=True):
        check_signed_factors(prime, order)
        candidates = []
        for anchor in range(4):
            residue = (product-17*16*anchor) % order
            candidates += [(row[e], v, e, anchor) for v, row in histograms.items()
                           for e in (residue, residue+order) if row[e]]
        candidates.sort(reverse=True)
        mask = int(bits, 16)
        selected = candidates[:prefix] + [candidates[prefix+j] for j in range(mask.bit_length())
                                          if (mask >> j) & 1]
        palettes = [set() for _ in range(4)]
        for _, v, e, a in selected:
            palettes[a].add((v, e))
        k = len(selected)
        gain = (3*h+1)//k
        require(all(len(row)*gain <= h for row in palettes) and k*gain+h-1 <= 4*h,
                'physical fiber capacities')
        singles = sum(w for w, *_ in selected)
        incident = {}
        counts = overlaps(binary, order, 4, size, product, palettes, incident=incident)
        pairs = sum(counts.values())
        rows = census(union_binary, order, size, product, palettes)
        require(all(counts[a, a+2] == row[0] for a, row in enumerate(rows)),
                'independent opposite counts disagree')
        triples, quads = sum(row[1] for row in rows), rows[0][2]
        distinct = singles-pairs+triples+3*quads
        require(sum(incident.values()) == 2*pairs, 'pair incidence sum')
        exclusive = min(w-incident[v, e, a] for w, v, e, a in selected)
        require(distinct-exclusive <= prime//2**128, 'indispensability of every mode')
        print(f'At least {exclusive} exclusive supports per mode.')
        errors = LENGTH-18*h+1-gain
        require((k, singles, pairs, triples, quads, distinct, gain, errors) == expected and
                distinct > prime//2**128, 'strict over-budget witness')
        print(f'{k} modes, {singles} incidences, {pairs} pair intersections. '
              f'{triples} triples, {quads} quadruples. '
              f'{distinct} selected words at {errors} errors.')


if __name__ == '__main__':
    with TemporaryDirectory() as temp:
        exe = Path(temp) / 'pair-counter'
        run(['c++', '-std=c++20', '-O3', str(SOURCE), '-o', str(exe)], check=True)
        union = Path(temp) / 'union-counter'
        source = Path(__file__).with_name('probe_quarter_exact_union.cpp')
        run(['c++', '-std=c++20', '-O3', str(source), '-o', str(union)], check=True)
        check_small_boards(union)
        production(exe, union)
