#!/usr/bin/env python3
"""Exact rational replay for the written all-field sixteen-site M8 <= 71 bound.

The optimizer is not a dependency. See sixteen-cubic-coupled-gram.md for the
geometric proof and the distinction between replay and Lean verification.
"""

import sys

sys.dont_write_bytecode = True
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
from random import Random
from probe_sixteen_cubic_saturated_overlap import CONDITIONERS, admissible_types

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def price(t):
    return Q(15, 944) * (t - 4) * (t - 1) * (11 * t - 18)


DIFF = [sum((-1) ** (j - i) * C(j, i) * price(i) for i in range(j + 1)) for j in range(4)]
U, W, V = Q(8595, 118), Q(8115, 118), Q(8180, 118)


def averaged(m, n, r):
    return sum(DIFF[j] * C(r, j) * Q(C(8, j), C(m, j)) * Q(C(8, j), C(n, j)) for j in range(4))


def kernel_and_local():
    for t in range(9):
        g1 = Q(t - 4, 4)
        g2 = Q(15 * t * t - 120 * t + 224, 224)
        g3 = Q((t - 4) * (13 * t * t - 104 * t + 168), 672)
        assert price(t) == 1 + Q(10905, 1534) * g1 + 14 * g2 + Q(6930, 767) * g3
    assert all(price(t) <= 0 for t in range(5))
    assert 0 < price(5) + 2 * price(3) < price(5) < price(6)
    assert price(8) + 3 * price(6) + 8 * price(5) == U
    assert price(8) + 4 * price(6) + 8 * (price(5) + 2 * price(3)) == U
    assert price(8) + 16 * price(5) == W
    assert price(8) + 2 * price(6) + 8 * price(5) < W
    assert U - Q(415, 118) == V and W < V < U
    for m in (9, 10):
        assert price(6) - averaged(8, m, 6) >= Q(415, 118)
    for m in range(8, 17):
        diag = averaged(m, m, m)
        direct = sum(Q(C(8, t) * C(m - 8, 8 - t), C(m, 8)) * price(t) for t in range(9))
        assert diag == direct
        if m > 8:
            positive = (
                max(3 * price(6) + 10 * price(5), 20 * price(5))
                if m <= 10
                else max(2 * price(6) + 8 * price(5), 16 * price(5))
            )
            assert diag + positive < 66
    # The marked-six-core color obstruction used for the mixed-size row bounds.
    triples = [frozenset(s) for s in combinations(range(6), 3)]
    families = []

    def extend(fam, start):
        families.append(fam)
        for j in range(start, 20):
            if all(len(triples[j] & s) <= 1 for s in fam):
                extend(fam + (triples[j],), j + 1)

    extend((), 0)
    assert len(families) == 271 and max(map(len, families)) == 4
    for m in (9, 10):
        for fam in families:
            for colors in product(range(m - 7), repeat=len(fam)):
                if any(
                    colors[i] and colors[i] == colors[j] and fam[i] & fam[j]
                    for i in range(len(fam))
                    for j in range(i)
                ):
                    continue
                r = sum(bool(c) for c in colors)
                assert 3 * price(6) + (2 * len(fam) + r) * price(5) <= 3 * price(6) + 10 * price(5)
    print("kernel: positive rational Gram expansion; all mixed sizes8..16;271 triple packings")


def matchings(mask):
    if not mask:
        yield ()
        return
    a = mask & -mask
    rest = mask ^ a
    while rest:
        b = rest & -rest
        rest ^= b
        for tail in matchings(mask ^ a ^ b):
            yield (a | b,) + tail


def double_balance():
    core = 63
    group = [core | (3 << (6 + 2 * i)) for i in range(5)]
    totals = []
    for r in range(3):
        checked = 0
        for aa in combinations_with_replacement(range(min(2, 3 - r) + 1), 5):
            if sum(aa) != 6 - r:
                continue
            other = (1 << r) - 1
            for i, a in enumerate(aa):
                other |= ((1 << a) - 1) << (6 + 2 * i)
            for pairs in matchings(65535 ^ other):
                if any((p & core).bit_count() + r > 3 for p in pairs):
                    continue
                overlaps = [(s & (other | p)).bit_count() for s in group for p in pairs]
                # In fact the two outside-core conditions already exclude six-overlaps.
                assert max(overlaps) <= 5
                assert overlaps.count(3) >= 2 * overlaps.count(5)
                assert sum(price(t) for t in overlaps) <= (
                    price(5) + 2 * price(3)
                ) * overlaps.count(5)
                if r == 2:
                    k = overlaps.count(5)
                    assert 2 <= k <= 4 and overlaps.count(3) == 2 * k + (k == 3)
                checked += 1
        totals.append(checked)
    assert totals == [2835, 2835, 360]
    # Independent population identity for one outside mark, including long-support marks.
    for c, n0, n1, n2 in product(range(4), range(6), range(6), range(6)):
        if n0 + n1 + n2 == 5 and c + n1 + 2 * n2 == 8:
            hits = lambda t: sum(n for i, n in enumerate((n0, n1, n2)) if c + i == t)
            assert hits(3) >= hits(5)
    print("double balance:6030 representative pair partitions; independent outside-mark balance")


def degree_histograms(count, total, gap, start=0):
    if count == 0:
        if total == gap == 0:
            yield ()
        return
    for d in range(start, 13):
        g = (d - 4) * (d - 5)
        if count * d > total or g > gap:
            continue
        for tail in degree_histograms(count - 1, total - d, gap - g, d):
            yield (d,) + tail


def twelve_core_obstruction():
    counts = []
    for e in range(5):
        hs = list(degree_histograms(16, 72, 8 - 2 * e))
        assert hs
        counts.append(len(hs))
        for ds in hs:
            assert sum(d * d for d in ds) == 336 - 2 * e
            assert all(a + b >= 5 for a, b in combinations(ds, 2))
        for deficient in range((e + 1) // 2, e + 1):
            # Unaffected cores each need four zero-codegree pairs outside themselves.
            # At most6-D zero pairs, each outside at most7 cores.
            assert 4 * (12 - 2 * deficient) > 7 * (6 - deficient)
    assert 8 * 4**2 + 8 * 5**2 == 328
    assert U * 73 < 73**2
    assert 8115 * 72 + 480 * 55 < 118 * 72**2
    assert 8180 * 72 + 415 * 55 - 392 < 118 * 72**2
    for m in range(72, 201):
        assert 8115 * m + 480 * 55 < 118 * m * m
        assert 8180 * m + 415 * 55 - 392 < 118 * m * m
    print(
        "twelve-core obstruction: degree histograms by deficit",
        counts,
        "=> at most11 critical heads",
    )


THREE = (
    (4, 1, 1, 3, 1, 3, 3, 0),
    {
        (2, 1, 1, 1, 1, 1, 1, 0): 14766,
        (3, 0, 0, 2, 1, 1, 1, 0): 11273,
        (3, 0, 1, 1, 0, 2, 1, 0): 11273,
        (3, 1, 0, 1, 0, 1, 2, 0): 11273,
        (4, 0, 1, 0, 1, 0, 2, 0): 472,
        (4, 1, 0, 0, 1, 2, 0, 0): 472,
        (4, 1, 1, 2, 0, 0, 0, 0): 472,
    },
    Q(159, 100),
)
NEW_CONDITIONERS = [
    (d, w, Q(29, 25) if len(d) == 2 else Q(7, 5) if d[-1] < 3 else Q(4, 3))
    for d, w, _ in CONDITIONERS
] + [THREE]


def orbit_kernel(d, e, f):
    distribution = [Q(1)]
    for n, a, b in zip(d, e, f):
        dd = [Q(C(a, i) * C(n - a, b - i), C(n, b)) for i in range(min(a, b) + 1)]
        nxt = [Q(0)] * (len(distribution) + len(dd) - 1)
        for i, x in enumerate(distribution):
            for j, y in enumerate(dd):
                nxt[i + j] += x * y
        distribution = nxt
    assert sum(distribution) == 1
    return sum(v * price(i) for i, v in enumerate(distribution))


def conditioning():
    for d, weights, lower in NEW_CONDITIONERS:
        es = admissible_types(d)
        assert set(weights) <= set(es) and min(weights.values()) > 0
        w = {e: Q(v, sum(weights.values())) for e, v in weights.items()}
        vals = {e: sum(v * orbit_kernel(d, e, f) for f, v in w.items()) for e in es}
        a = min(vals.values())
        b = sum(v * vals[e] for e, v in w.items())
        assert a > 0 and b > 0 and a * a >= lower * b
        # Independent literal eight-subsets, not the hypergeometric recursion.
        cells = [i for i, n in enumerate(d) for _ in range(n)]
        all_sets = {f: [] for f in w}
        for S in combinations(range(16), 8):
            f = tuple(sum(cells[x] == i for x in S) for i in range(len(d)))
            if f in all_sets:
                all_sets[f].append(sum(1 << x for x in S))
        for e in es:
            mask = 0
            for i, n in enumerate(e):
                for x in [j for j, c in enumerate(cells) if c == i][:n]:
                    mask |= 1 << x
            for f, sets in all_sets.items():
                assert sum((price((mask & s).bit_count()) for s in sets), Q(0)) / len(
                    sets
                ) == orbit_kernel(d, e, f)
        print("conditioning", d, "types", len(es), "a", a, "b", b, "lambda >=", lower)
    assert Q(29, 25) * 63 > U and Q(7, 5) * 53 > U and Q(4, 3) * 55 > U and Q(159, 100) * 46 > U
    assert max(62 + 9, 52 + 18, 54 + 17, 45 + 13, 45 + 22, 66, 71) == 71


def census(p, xs, rows, name):
    heads = {}
    chosen = {}
    for T in combinations(range(16), 4):
        pred = []
        for x in xs:
            v = [0, 0]
            for i in T:
                w = prod((x - xs[j]) * pow(xs[i] - xs[j], -1, p) % p for j in T if j != i) % p
                for h in (0, 1):
                    v[h] += w * rows[i][h]
            pred.append(tuple(a % p for a in v))
        pred = tuple(pred)
        if pred in heads:
            continue
        core = set()
        groups = {}
        for j in range(16):
            u, v = ((rows[j][h] - pred[j][h]) % p for h in (0, 1))
            if u == v == 0:
                core.add(j)
            else:
                g = -u * pow(v, -1, p) % p if v else p
                groups.setdefault(g, set()).add(j)
        heads[pred] = frozenset(core)
        for g, fresh in groups.items():
            E = core | fresh
            if len(E) >= 8:
                record = (len(E), tuple(sorted(E)))
                if g not in chosen or record < chosen[g]:
                    chosen[g] = record
    E = [frozenset(s) for _, s in chosen.values()]
    assert max(map(len, heads.values())) <= 6
    critical = []
    sat = []
    for core in heads.values():
        if len(core) != 6:
            continue
        users = {i for i, e in enumerate(E) if core <= e and len(e) == 8}
        if len(users) >= 4:
            critical.append((core, users))
        if len(users) == 5:
            sat.append((core, users))
    assert len(critical) <= 11
    assert all(len(c & d) <= 2 and not u & v for (c, u), (d, v) in combinations(critical, 2))
    mass = sum(len(u) for c, u in critical)
    assert mass <= 55
    energy = sum((averaged(len(e), len(f), len(e & f)) for e in E for f in E), Q(0))
    m = len(E)
    long = sum(len(e) > 8 for e in E)
    assert m * m <= energy <= U * m
    if long:
        assert 118 * energy <= 8180 * m + 415 * mass - 392 * long
    else:
        assert 118 * energy <= 8115 * m + 480 * mass
    assert m <= 71
    print(
        name,
        "labels",
        m,
        "lengths",
        sorted(map(len, E)),
        "critical",
        len(critical),
        "energy",
        energy,
    )


def controls():
    rng = Random(3109)
    for p in (17, 19, 97):
        for _ in range(2):
            census(
                p,
                list(range(1, 17)),
                [(rng.randrange(p), rng.randrange(p)) for _ in range(16)],
                "random F_" + str(p),
            )
    p = 65537
    xs = list(range(1, 17))
    for sizes in ((2, 2, 2, 2, 2), (2, 2, 2, 2, 1, 1), (3, 2, 2, 3), (4, 2, 2, 2), (9, 1)):
        rows = [(0, 0)] * 6
        for g, k in enumerate(sizes):
            for _ in range(k):
                v = rng.randrange(1, p)
                rows.append((-g * v % p, v))
        census(p, xs, rows, "six-core fresh sizes " + str(sizes))


def main():
    kernel_and_local()
    double_balance()
    twelve_core_obstruction()
    conditioning()
    controls()
    print("PASS: written unconditional M8<=71; global geometry is not end-to-end Lean")


if __name__ == "__main__":
    main()
