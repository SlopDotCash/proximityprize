#!/usr/bin/env python3
"""Exhaust the possible seven-word locator planes at the second prize prime."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: probe_septic_planes.py")

# SPDX-License-Identifier: MIT OR Apache-2.0
from collections import Counter
from functools import cache, reduce
from itertools import combinations
from operator import or_

if __package__:
    from .probe_list_quotients_transfer import P2, certify
    from .probe_septic_half_mca import P, W, evaluate, interpolate
    from .probe_septic_substitutions import minus, times
else:
    from probe_list_quotients_transfer import P2, certify
    from probe_septic_half_mca import P, W, evaluate, interpolate
    from probe_septic_substitutions import minus, times


ALL = (1 << 16) - 1
X = tuple(pow(W, j, P) for j in range(16))


@cache
def bits(mask):
    return tuple(j for j in range(16) if mask >> j & 1)


def subsets(mask, size):
    for indices in combinations(bits(mask), size):
        yield sum(1 << j for j in indices)


def rotate(mask, j):
    return (mask << j & ALL) | (mask >> (16 - j))


def rotations(masks):
    for j in range(16):
        yield tuple(sorted(rotate(m, j) for m in masks))


@cache
def least(mask):
    return min(rotate(mask, j) for j in range(16))


@cache
def locator(mask):
    f = (1,)
    for j in bits(mask):
        f = times(f, (-X[j], 1))
    return f


@cache
def values(mask):
    return tuple(evaluate(locator(mask), x, P) for x in X)


@cache
def inverse(mask):
    return tuple(pow(x, -1, P) if x else 0 for x in values(mask))


def pencils(r):
    """List triples of monic degree-six locators on a line after a common factor."""
    primitive = set()
    tested = 0
    for a in subsets(ALL, r):
        if least(a) != a:
            continue
        ua = values(a)
        for b in subsets(ALL ^ a, r):
            if least(b) < a:
                continue
            tested += 1
            vb = inverse(b)
            grouped = {}
            for j in bits(ALL ^ a ^ b):
                key = ua[j] * vb[j] % P
                grouped[key] = grouped.get(key, 0) | (1 << j)
            for c in grouped.values():
                assert c.bit_count() <= r
                if c.bit_count() == r:
                    primitive.update(rotations((a, b, c)))
    lines = set()
    for triple in primitive:
        for common in subsets(ALL ^ sum(triple), 6 - r):
            lines.add(tuple(m | common for m in triple))
    print("Residual degree, tested pairs, triples, lifted lines", r, tested,
          len(primitive), len(lines), flush=True)
    assert (tested, len(primitive), len(lines)) == {3: (5173, 64, 2240),
                                                     4: (28591, 72, 432),
                                                     5: (63415, 0, 0)}[r]
    return lines


def rref(vectors):
    """Row space and pivot columns over the actual prime."""
    rows = [list(v) for v in vectors]
    pivots = []
    for j in range(len(rows[0])):
        k = len(pivots)
        other = next((i for i in range(k, len(rows)) if rows[i][j]), None)
        if other is None:
            continue
        pivots.append(j)
        rows[k], rows[other] = rows[other], rows[k]
        scale = pow(rows[k][j], -1, P)
        row = rows[k] = [(x * scale) % P for x in rows[k]]
        for i in range(len(rows)):
            if i != k and rows[i][j]:
                c = rows[i][j]
                rows[i] = [(x - c * y) % P for x, y in zip(rows[i], row, strict=True)]
    return tuple(map(tuple, rows[:len(pivots)])), tuple(pivots)


@cache
def line_basis(triple):
    rows, pivots = rref([locator(m) for m in triple])
    assert len(rows) == 2
    return rows, pivots


def common_plane(first, second):
    """Two distinct lines span a projective plane iff the residual rank is one."""
    rows, (u, v) = line_basis(first)
    x, y = rows
    residual = []
    for w in line_basis(second)[0]:
        residual.append(tuple((c - w[u]*a - w[v]*b) % P
                              for a, b, c in zip(x, y, w, strict=True)))
    nonzero = [w for w in residual if any(w)]
    if not nonzero:
        return None
    w = nonzero[0]
    if len(nonzero) == 2:
        z = nonzero[1]
        j = next(i for i, c in enumerate(w) if c)
        if any((a*z[j] - b*w[j]) % P for a, b in zip(w, z, strict=True)):
            return None
    return rref((x, y, w))[0]


def plane_masks(rows):
    """All points of a plane cut out by at least two independent evaluations."""
    tests = [tuple(evaluate(f, x, P) for f in rows) for x in X]
    if not all(any(t) for t in tests):
        return ()
    result = set()
    for a, b in combinations(tests, 2):
        v = tuple((a[i-2]*b[i-1] - b[i-2]*a[i-1]) % P for i in range(3))
        if any(v):
            m = sum(1 << j for j, t in enumerate(tests)
                    if sum(x*y for x, y in zip(v, t, strict=True)) % P == 0)
            assert m.bit_count() <= 6
            if m.bit_count() == 6:
                result.add(m)
    return tuple(sorted(result))


def annihilator(rows):
    matrix, pivots = rref([(*r, 0) for r in rows] + [(0, *r) for r in rows])
    return tuple(tuple((-matrix[pivots.index(i)][j]) % P if i in pivots else int(i == j)
                       for i in range(8)) for j in range(8) if j not in pivots)


def quotient_row(masks, moments):
    """At length 16 the eight moments specify coefficients 15 through 8."""
    received = [evaluate((0,)*8 + moments[::-1], x, P) for x in X]
    out = []
    for mask in masks:
        good = bits(ALL ^ mask)
        word = interpolate([X[j] for j in good[:8]], [received[j] for j in good[:8]], P)
        assert all(evaluate(word, X[j], P) == received[j] for j in good)
        out.append(tuple(word))
    return out


def check():
    assert P == P2 and certify(P) and pow(W, 8, P) == P - 1
    lines = sorted(pencils(3) | pencils(4) | pencils(5))
    for line in lines:
        line_basis(line)
    canonical = {line: min(rotations(line)) for line in lines}
    seen = set()
    hist = Counter()
    survivors = set()
    for a in lines:
        if canonical[a] != a:
            continue
        for b in lines:
            if a == b or canonical[b] < a:
                continue
            if any((i & j).bit_count() > 3 for i in a for j in b if i != j):
                continue
            if a[0] & a[1] & a[2] & b[0] & b[1] & b[2]:
                continue
            rows = common_plane(a, b)
            if not rows or rows in seen:
                continue
            seen.add(rows)
            masks = plane_masks(rows)
            if len(masks) < 7:
                continue
            kernel = annihilator(rows)
            hist[len(masks), len(kernel)] += 1
            if len(kernel) != 2:
                continue
            assert len(masks) == 7 and reduce(or_, masks) == ALL
            f, h = [quotient_row(masks, u) for u in kernel]
            for i, j, k in combinations(range(7), 3):
                assert times(minus(f[i], f[j]), minus(h[k], h[j])) == \
                       times(minus(f[k], f[j]), minus(h[i], h[j]))
            survivors.add(min(rotations(masks)))
    assert len(seen) == 51 and hist == {(7, 2): 2}
    assert survivors == {(1799, 13364, 19532, 21074, 24929, 35466, 37265)}
    print("Distinct planes, (mask count, kernel dimension)", len(seen), sorted(hist.items()))
    print("Collinear seven-mask orbits", sorted(survivors))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O")
    check()
