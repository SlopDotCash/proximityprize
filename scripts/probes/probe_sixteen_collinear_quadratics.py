#!/usr/bin/env python3
"""Exact census of four nonconstant-collinear seven-site cubic heads.

The 65537 screen excludes characteristic-zero configurations. Positive
identities are integral, and all counts are repeated beyond the graph-rank
transfer guard. The analytic argument and guard are in the companion note.
"""
import sys
sys.dont_write_bytecode = True
from itertools import combinations, permutations
from pathlib import Path
import subprocess
import tempfile
from probe_sixteen_cubic_triangle import ZERO, ONE, ROOTS, add, sub, mul, prime
from probe_sixteen_rich_quartets import canonical
from sixteen_cubics.heights import prime as reference_prime_certificate

if not __debug__:
    raise RuntimeError('Assertions must be enabled')
ROOT = Path(__file__).resolve().parents[2]
P = 2**128-159
EDGES = tuple(combinations(range(4), 2))
PATTERNS = (
    (3, 24, 8320, 1028, 4608, 2304),
    (3, 24, 16448, 1028, 6144, 768),
    (3, 1152, 2112, 16392, 32772, 768),
    (5, 80, 1280, 2056, 8224, 32896),
    (5, 80, 32896, 2056, 20480, 1280),
    (5, 2176, 4160, 16400, 32776, 1280),
    (17, 68, 32896, 2056, 17408, 4352),
    (257, 514, 1028, 2056, 4112, 8224),
    (257, 514, 1028, 2056, 8224, 32896),
    (257, 514, 1028, 4112, 8224, 16448),
    (257, 514, 1028, 16448, 8224, 4112),
    (257, 514, 1028, 32896, 8224, 2056),
)


def bits(mask):
    return [i for i in range(16) if mask >> i & 1]


def integral_heads(pattern):
    I, J, C, K, L, _ = pattern
    def locator(mask, x):
        v = ONE
        for j in bits(mask):
            v = mul(v, sub(x, ROOTS[j]))
        return v
    r, s = bits(K)[0], bits(L)[0]
    cnum, cden = locator(I, ROOTS[r]), locator(J, ROOTS[r])
    dnum, dden = locator(I, ROOTS[s]), locator(C, ROOTS[s])
    denominator = mul(cden, dden)
    assert denominator != ZERO
    heads = [(ZERO, mul(denominator, locator(I, x)),
              mul(mul(cnum, dden), locator(J, x)),
              mul(mul(dnum, cden), locator(C, x))) for x in ROOTS]
    for mask, (a, b) in zip(pattern, EDGES):
        assert bits(mask) == [j for j in range(16) if heads[j][a] == heads[j][b]]
    return heads


def rank(matrix):
    a = [row[:] for row in matrix]
    r = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        inverse = pow(a[r][col], -1, P)
        a[r] = [v*inverse % P for v in a[r]]
        for i in range(r+1, len(a)):
            c = a[i][col]
            a[i] = [(v-c*w) % P for v, w in zip(a[i], a[r])]
        r += 1
    return r


def interpolate(xs, anchors, word):
    out = []
    for x in xs:
        value = 0
        for i in anchors:
            weight = 1
            for j in anchors:
                if i != j:
                    weight = weight*(x-xs[j])*pow(xs[i]-xs[j], -1, P) % P
            value += weight*word[i]
        out.append(value % P)
    assert all(out[i] == word[i] for i in anchors)
    return out


def full_eight_scan(xs, u, v):
    """Independent exhaustive residual rank test, without the private-site lemma."""
    labels, cache = set(), {}
    for support in combinations(range(16), 8):
        anchors = support[:4]
        if anchors not in cache:
            cache[anchors] = (interpolate(xs, anchors, u), interpolate(xs, anchors, v))
        a, b = cache[anchors]
        residuals = [((u[i]-a[i]) % P, (v[i]-b[i]) % P) for i in support[4:]]
        w = next((w for w in residuals if w != (0, 0)), None)
        if w and all((w[0]*t[1]-w[1]*t[0]) % P == 0 for t in residuals):
            labels.add(-w[0]*pow(w[1], -1, P) % P if w[1] else P)
    return labels


def reference_census():
    z = pow(5, (P-1)//16, P)
    assert pow(z, 8, P) == P-1
    xs = [pow(z, j, P) for j in range(16)]
    pole_labels = {-pow(x, -1, P) % P for x in xs}
    total, largest_group, polynomial_cases = 0, 0, 0
    for pattern in PATTERNS:
        integral = integral_heads(pattern)
        heads = [[sum(c*pow(z, i, P) for i, c in enumerate(a)) % P for a in row]
                 for row in integral]
        for degree, expected in ((2, 8), (3, 10)):
            matrix = []
            for mask, (a, b) in zip(pattern, EDGES):
                for j in bits(mask):
                    row = [0]*(3*(degree+1))
                    for h, sign in ((a, 1), (b, -1)):
                        if h:
                            for k in range(degree+1):
                                row[(h-1)*(degree+1)+k] = sign*pow(xs[j], k, P) % P
                    matrix.append(row)
            assert rank(matrix) == expected
        used = 0
        for mask, (a, b) in zip(pattern, EDGES):
            assert not used & mask
            used |= mask
            assert bits(mask) == [j for j in range(16) if heads[j][a] == heads[j][b]]
        private = [j for j in range(16) if not used >> j & 1]
        assert len(private) == 4
        for assignment in permutations(range(4)):
            u = [None]*16
            for mask, (a, _) in zip(pattern, EDGES):
                for j in bits(mask):
                    u[j] = heads[j][a]
            for j, a in zip(private, assignment):
                u[j] = heads[j][a]
            assert all(sum(u[j] == heads[j][h] for j in range(16)) == 7 for h in range(4))
            v = [x*y % P for x, y in zip(xs, u)]
            a, b = interpolate(xs, private, u), interpolate(xs, private, v)
            groups, core = {}, 0
            for j in bits(used):
                du, dv = (u[j]-a[j]) % P, (v[j]-b[j]) % P
                if not du and not dv:
                    core += 1
                    continue
                label = -du*pow(dv, -1, P) % P if dv else P
                groups[label] = groups.get(label, 0)+1
            largest_group = max(largest_group, max(groups.values()))
            if core:
                assert all(b[j] == xs[j]*a[j] % P for j in range(16))
                assert core <= 2 and max(groups.values()) == 1
                polynomial_cases += 1
            outside = {g for g, n in groups.items() if core+n >= 4} - pole_labels
            assert not outside
            if assignment == (0, 1, 2, 3):
                assert full_eight_scan(xs, u, v) == pole_labels
            total += 1
    assert total == 288 and largest_group == 2 and polynomial_cases == 4
    print('12 integral quadratic quartets; quadratic/cubic graph ranks 8/10')
    print('288 assignments: exactly 16 labels; largest private-residual group', largest_group)
    print('assignments with a fifth joint anchor (polynomial branch)', polynomial_cases)
    print('independent controls: all 12,870 eight-subsets on each of 12 representatives')


def main():
    assert prime(65537)
    reference_prime_certificate()
    with tempfile.TemporaryDirectory(prefix='lane31-collinear-', dir='/tmp') as temp:
        binary = Path(temp)/'screen'
        subprocess.run(['c++', '-std=c++17', '-O3', '-Wall', '-Wextra', '-Werror',
                        '-fsanitize=undefined', '-fno-sanitize-recover=all',
                        str(ROOT/'scripts/probes/sixteen_collinear_quadratics.cpp'),
                        '-o', str(binary)], check=True)
        result = subprocess.run([str(binary)], check=True, text=True, capture_output=True)
    lines = result.stdout.splitlines()
    assert lines[0] == 'trials 8848 patterns 464'
    patterns = {tuple(map(int, line.split()[1:])) for line in lines[1:]}
    assert len(patterns) == 464
    assert {canonical(pattern) for pattern in patterns} == set(PATTERNS)
    print('exclusion screen: 8848 trials, 464 records, exactly 12 orbits')
    reference_census()
    print('written scope: nonconstant reduced collinear direction; p>2^120 suffices')
    print('constant-direction quartets and unrestricted M8 remain open')


if __name__ == '__main__':
    main()
