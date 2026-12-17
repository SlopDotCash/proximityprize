#!/usr/bin/env python3
"""Replay the noncollinear rich-quartet classification and its exact 22 cap.

All compiled artifacts and logs go under /tmp. The small-prime program is
only an exclusion screen. Positive counts are repeated at the certified
prime 2**128-159, beyond the written graph-matrix transfer bound.
"""
import sys
sys.dont_write_bytecode = True

import importlib.util
import itertools
from pathlib import Path
import subprocess
import tempfile

if not __debug__:
    raise RuntimeError('Assertions must be enabled')
ROOT = Path(__file__).resolve().parents[2]
EDGES = list(itertools.combinations(range(4), 2))
PATTERNS = [(5, 2056, 20480, 8224, 1280, 32896),
            (21, 8224, 16384, 64, 32896, 5376),
            (69, 8224, 4096, 16, 32896, 17664),
            (259, 1028, 512, 8, 160, 6160),
            (259, 1028, 512, 32, 136, 12304),
            (259, 16448, 512, 2048, 8320, 4120)]
PENCILS = {(21, 24608, 32960), (69, 12320, 32912)}
P = 2**128 - 159


def load(name, relative):
    spec = importlib.util.spec_from_file_location(name, ROOT / relative)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def relabel(mask, a, b):
    return sum(1 << ((a*i+b) % 16) for i in range(16) if mask >> i & 1)


def canonical(pattern):
    permutations = [tuple(EDGES.index(tuple(sorted((s[i], s[j]))))
                          for i, j in EDGES)
                    for s in itertools.permutations(range(4))]
    return min(tuple(q[i] for i in permutation)
               for a in range(1, 16, 2) for b in range(16)
               for q in [tuple(relabel(m, a, b) for m in pattern)]
               for permutation in permutations)


def inspect_screen(output):
    ring = load('triangle_ring', 'scripts/probes/probe_sixteen_cubic_triangle.py')
    assert ring.prime(65537)
    patterns, pencils, degeneracies = set(), set(), 0

    def locator(mask, j):
        v = ring.ONE
        for i in range(16):
            if mask >> i & 1:
                v = ring.mul(v, ring.sub(ring.ROOTS[j], ring.ROOTS[i]))
        return v

    for line in output.splitlines():
        parts = line.split()
        if parts[0] == 'pattern':
            a, b, c, d, e, f = map(int, parts[1:7])
            patterns.add(canonical((a, b, d, c, e, f)))
        elif parts[0] == 'pencil':
            masks = tuple(map(int, parts[1:]))
            assert len(masks) == 3
            pencils.add(min(tuple(sorted(relabel(m, a, b) for m in masks))
                            for a in range(1, 16, 2) for b in range(16)))
        elif parts[0] == 'degenerate':
            a, b, c = map(int, parts[1:])
            e, f = [i for i in range(16) if c >> i & 1]
            # The only division not visibly by root differences in the
            # balanced normalization is unnecessary exactly in these cases.
            # Its vanishing is checked integrally, not inferred from 65537.
            s = ring.mul(locator(b, e), locator(a, f))
            t = ring.mul(locator(b, f), locator(a, e))
            assert s == t
            degeneracies += 1
    assert patterns == {canonical(p) for p in PATTERNS}
    assert pencils == PENCILS
    assert degeneracies == 314
    print('screen: six quartet orbits, two pencil orbits,', degeneracies,
          'integrally collinear triangle normalizations')


def independent_attainment():
    """Python bigint elimination, followed by all 12,870 eight-subsets.

    This shares neither field multiplication nor the four-anchor grouping
    implementation with the C++ decoder census.
    """
    z = pow(5, (P-1)//16, P)
    xs = [pow(z, j, P) for j in range(16)]
    rows = []
    for (i, j), mask in zip(EDGES, PATTERNS[0], strict=True):
        for x in range(16):
            if not mask >> x & 1:
                continue
            row = [0]*12
            for d in range(4):
                if i:
                    row[4*(i-1)+d] = pow(xs[x], d, P)
                if j:
                    row[4*(j-1)+d] = -pow(xs[x], d, P) % P
            rows.append(row)
    pivots = []
    for c in range(12):
        k = len(pivots)
        j = next((j for j in range(k, 12) if rows[j][c]), None)
        if j is None:
            continue
        rows[k], rows[j] = rows[j], rows[k]
        inv = pow(rows[k][c], -1, P)
        rows[k] = [v*inv % P for v in rows[k]]
        for j in range(12):
            if j != k:
                scale = rows[j][c]
                rows[j] = [(v-scale*w) % P for v, w in zip(rows[j], rows[k])]
        pivots.append(c)
    assert len(pivots) == 10
    basis = []
    for c in range(12):
        if c in pivots:
            continue
        v = [0]*12
        v[c] = 1
        for i, d in enumerate(pivots):
            v[d] = -rows[i][c] % P
        basis.append(v)
    heads = [[(0, 0)]*16]
    for h in range(3):
        heads.append([tuple(sum(v[4*h+d]*pow(x, d, P) for d in range(4)) % P
                            for v in basis) for x in xs])
    owners = [None]*16
    for (i, _), mask in zip(EDGES, PATTERNS[0], strict=True):
        for j in range(16):
            if mask >> j & 1:
                assert owners[j] is None
                owners[j] = i
    private = [j for j, h in enumerate(owners) if h is None]
    for h, j in enumerate(private):
        owners[j] = h
    uv = [heads[owners[j]][j] for j in range(16)]
    assert [sum(uv[j] == heads[h][j] for j in range(16)) for h in range(4)] == [7]*4
    cached, labels = {}, set()
    tested = 0
    for S in itertools.combinations(range(16), 8):
        tested += 1
        T = S[:4]
        if T not in cached:
            vals = []
            for j in range(16):
                v = [0, 0]
                for i in T:
                    weight = 1
                    for k in T:
                        if k != i:
                            weight = weight*(xs[j]-xs[k])*pow(xs[i]-xs[k], -1, P) % P
                    v = [(a+weight*b) % P for a, b in zip(v, uv[i])]
                vals.append(tuple((a-b) % P for a, b in zip(uv[j], v)))
            cached[T] = vals
        discrepancies = [cached[T][j] for j in S]
        first = next((a for a in discrepancies if a != (0, 0)), None)
        if first is not None and all((first[0]*a[1]-first[1]*a[0]) % P == 0
                                     for a in discrepancies):
            labels.add(-first[0]*pow(first[1], -1, P) % P if first[1] else P)
    assert tested == 12870 and len(labels) == 22
    print('independent bigint check: all', tested, 'eight-subsets,', len(labels), 'bad directions')


def main():
    heights = load('cubic_heights', 'scripts/probes/sixteen_cubics/heights.py')
    heights.prime()
    # Each row has at most eight unit entries; the largest relevant square
    # minor has order 20. Two conjugate zeroes force p^2 to divide its norm.
    assert 8**(20*4) == 2**240 < P*P
    with tempfile.TemporaryDirectory(prefix='sixteen-rich-', dir='/tmp') as tmp:
        for name in ('sixteen_rich_quartets_screen', 'sixteen_rich_quartets'):
            executable = str(Path(tmp)/name)
            subprocess.run(['c++', '-std=c++17', '-O3', '-Wall', '-Wextra', '-Werror',
                            '-fsanitize=undefined', '-fno-sanitize-recover=all',
                            str(ROOT/'scripts/probes'/f'{name}.cpp'), '-o', executable], check=True)
            result = subprocess.run([executable], check=True, text=True, capture_output=True)
            if name.endswith('_screen'):
                inspect_screen(result.stdout)
                print(result.stderr.strip())
            else:
                print(result.stdout.strip())
    independent_attainment()


if __name__ == '__main__':
    main()
