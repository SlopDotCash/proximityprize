"""Exact projection and Newton profile checks for newton-quarter.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: newton_quarter.py")


import json
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import gcd
from pathlib import Path

N = 2**30
D = 2**28 - 1
AGREEMENTS = (474300000, 474345000)
E = 33000000
U = 405000
Q = 195300
SCALE = 10**8

# Single digits denote a common weaker table for the same length.
TABLES = {
    4: (4, 2, 1, 1),
    5: (5, 3, 2, 1, 1),
    6: (6, 3, 2, 1, 1),
    40: (4, 2, 2, 2, 1, 1, 1, 1),
    41: (4, 3, 2, 1, 1),
    42: (4, 3, 2, 2),
    50: (5, 3, 2, 1, 1, 1),
    51: (5, 3, 2, 2, 2),
    60: (6, 3, 2, 1, 1, 1, 1),
    61: (6, 4, 3, 2, 1),
    7: (7, 4, 3, 2, 1, 1, 1),
}


def units(size):
    return tuple(tuple(int(i == j) for i in range(size)) for j in range(size))


def annihilator(v):
    assert v[0] == 1
    return tuple((-v[i], *row[1:]) for i, row in enumerate(units(len(v))) if i)


# In order, take the first nonzero projection. Every earlier one vanishes.
STAGES = (
    (40, ((1, 1, 1, 1),)),
    (41, annihilator((1, -1, -1, 1))),
    (50, ((-1, 0, -1, 1, 0, 0), (4, 2, 3, 0, 1, 0), (-2, -1, -1, 0, 0, 1))),
    (60, ((1, 1, 1, 0, 0), (2, 1, 0, 1, 0), (-2, -1, 0, 0, 1))),
    (42, units(4)),
    (61, units(5)),
    (50, annihilator((1, -1, -2, -1, 4, -1))),
    (7, units(4)),
    (51, units(6)),
)


def weight(e):
    return sum(i * v for i, v in enumerate(e, 1))


def expand(e):
    factors = [range(i + 1) for i, v in enumerate(e, 1) for _ in range(v)]
    return Counter(tuple(p.count(j) for j in range(1, 5)) for p in product(*factors))


def insert(basis, row):
    """Reduce a row over the rationals. Every division must survive reduction mod p."""
    for i, x in enumerate(row):
        if not x:
            continue
        if i not in basis:
            assert max(abs(x.numerator), x.denominator) < 2**200
            basis[i] = [F(v, x) for v in row]
            return True
        row[:] = [a - x * y for a, y in zip(row, basis[i], strict=True)]
    return False


def linear():
    """Verify every required projection on the translated top coefficients."""
    assert all(
        (key, units(size)) in STAGES
        for key, size in ((42, 4), (51, 6), (61, 5), (7, 4))
    )
    projection_check(STAGES, TABLES, 7)


def projection_check(stages, tables, maximum):
    """Check successive scalar projections allowing top lengths four through maximum."""
    terms = [
        e for e in product(range(12), range(6), range(4), range(3)) if weight(e) <= 11
    ]
    maps = [expand(e) for e in terms]
    previous = []
    for key, masks in stages:
        table = tables[key]
        r = table[0]
        for b, limit in enumerate(table):
            idx = [i for i, e in enumerate(terms) if weight(e) > 11 - limit]

            def row(e, idx=idx):
                return [maps[i][e] for i in idx]

            def projected(s, v):
                rows = [row(e) for e in terms if weight(e) == 11 and sum(e) == s]
                return [
                    sum(x * y for x, y in zip(v, col, strict=True))
                    for col in zip(*rows, strict=True)
                ]

            basis = {}
            for e in terms:
                if weight(e) < 11 - b or (
                    weight(e) == 11 and not 4 <= sum(e) <= maximum
                ):
                    insert(basis, row(e))
            for s, v in previous:
                insert(basis, projected(s, v))
            for v in masks:
                assert not insert(basis, projected(r, v)), (table, v, b)
        previous.extend((r, v) for v in masks)
        print("Linear", table)


def partitions(total, start=1):
    if total == 0:
        yield ()
    for i in range(start, total + 1):
        for tail in partitions(total - i, i):
            yield (i,) + tail


SLOPES = sorted(
    ((u, t) for t in range(1, 20) for u in range(1, t + 1) if gcd(u, t) == 1),
    key=lambda a: F(*a),
)


@cache
def profiles(d, start=0):
    out = [()]
    for j in range(start, len(SLOPES)):
        u, t = SLOPES[j]
        if t <= d:
            out.extend(((u, t),) + rest for rest in profiles(d - t, j))
    return out


@cache
def pair(left, right):
    return sum(min(u * s, v * t) for u, t in left for v, s in right)


def nodes(groups, mult):
    """Newton vertices and the interior of a single primitive binomial raised to a power."""
    edges = Counter()
    for p, m in zip(groups, mult, strict=True):
        for slope in p:
            edges[slope] += m
    j = sum(t * c for (_, t), c in edges.items())
    b = 0
    yield b, j
    for u, t in sorted(edges, key=lambda a: F(*a)):
        if u == t:
            break
        count = edges[u, t]
        if u == 1 and sum(p.count((u, t)) for p in groups) == 1:
            for i in range(1, count):
                yield b + i, j - i * t
        b += count * u
        j -= count * t
        yield b, j


def check(table, part, z):
    """Check one exact quadratic dual against all local root and content profiles."""
    assert type(z) is list
    r = table[0]
    cnt = Counter(part)
    mult = tuple(sorted(cnt))
    deg = tuple(cnt[m] for m in mult)
    pairs = [
        (i, j)
        for i in range(len(deg))
        for j in range(i, len(deg))
        if i != j or deg[i] > 1
    ]
    assert len(z) == 6 + len(deg) + len(pairs) and z[2] == 0
    assert all(type(v) is int and (i == 1 or v >= 0) for i, v in enumerate(z))
    c, s, _, q, w, low = z[:6]
    uu = z[6 : 6 + len(pairs)]
    vv = z[6 + len(pairs) :]
    rhs = N * c + q * F(Q * N, 10**6) + w * ((23 - sum(part) - r) * D + E) + low * U
    rhs += sum(x * d * D for x, d in zip(vv, deg, strict=True))
    y = vv[:]
    for u, (i, j) in zip(uu, pairs, strict=True):
        rhs += u * deg[i] * (deg[j] - (i == j)) * D
        y[i] += u * (deg[j] - (i == j))
        y[j] += u * (deg[i] - (i == j))
    assert all(t <= (SCALE + w) * m for t, m in zip(y, mult, strict=True))
    margin = min(
        SCALE * ((r + sum(part) - 1) * D + a - U - 7) - rhs - s * a for a in AGREEMENTS
    )
    assert margin > 0
    ell = table + (0,) * 40
    for groups in product(*(profiles(d) for d in deg)):
        aa = tuple(sum(u for u, t in p) for p in groups)
        charge = c + sum(
            u * (pair(groups[i], groups[j]) - (i == j) * aa[i])
            for u, (i, j) in zip(uu, pairs, strict=True)
        )
        linear = s + sum(v * a for v, a in zip(vv, aa, strict=True))
        vertices = tuple(nodes(groups, mult))
        for h in range(len(table) + 1):
            g = r + h + min(b + j - ell[b + h] for b, j in vertices)
            C = charge + (SCALE + w) * h
            R = linear + low * (g < 5) - SCALE * g
            assert (
                C >= 0
                and C + R + q >= 0
                and (R >= 0 or R <= -2 * q or R * R <= 4 * C * q)
            ), (table, part, h, g)
    return margin // SCALE


def replay():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    linear()
    data = json.loads(Path(__file__).with_suffix(".json").read_text())
    records = {(tag, tuple(part)): z for tag, part, z in data}
    assert len(records) == len(data)
    for r in (4, 5, 6, 7):
        margins = []
        keys = sorted({key for key, _ in STAGES if TABLES[key][0] == r})
        for m in range(24 - r):
            for part in partitions(m):
                test = keys
                if (r, part) in records:
                    for key in keys:
                        assert len(TABLES[r]) <= len(TABLES[key])
                        assert all(a <= b for a, b in zip(TABLES[r], TABLES[key]))
                    test = (r,)
                for tag in test:
                    margins.append(check(TABLES[tag], part, records.pop((tag, part))))
        print(
            "length",
            r,
            "comparisons",
            len(margins),
            "minimum margin",
            min(margins),
            flush=True,
        )
    assert not records


if __name__ == "__main__":
    replay()
