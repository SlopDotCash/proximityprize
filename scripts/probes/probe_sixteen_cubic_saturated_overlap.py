#!/usr/bin/env python3
"""Exact certificates for the written all-field M8 <=75 theorem.

No optimizer, floating point or trusted proof shortcut is used. Geometry and
kernel-verification boundaries are stated in sixteen-cubic-saturated-overlap.md.
"""

import sys

sys.dont_write_bytecode = True
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
from random import Random

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def price(t):
    return Q(3, 16) * (t - 4) * (t - 2) * (t - 1)


DIFFERENCES = [sum((-1) ** (j - i) * C(j, i) * price(i) for i in range(j + 1)) for j in range(4)]


def averaged(m, n, r):
    # Independent uniformly marked eight-subsets of full supports of sizes m,n.
    return sum(
        DIFFERENCES[j] * C(r, j) * Q(C(8, j), C(m, j)) * Q(C(8, j), C(n, j)) for j in range(4)
    )


def local_certificate():
    from probe_sixteen_cubic_overlap import certificate

    certificate()  # Frozen exact positive-kernel expansion.
    diagonals = [averaged(m, m, m) for m in range(8, 17)]
    assert diagonals == [
        Q(63, 2),
        Q(37, 2),
        Q(341, 30),
        Q(159, 22),
        Q(519, 110),
        Q(899, 286),
        Q(387, 182),
        Q(189, 130),
        Q(1),
    ]
    for m in range(8, 17):
        direct = sum(Q(C(8, t) * C(m - 8, 8 - t), C(m, 8)) * price(t) for t in range(9))
        assert averaged(m, m, m) == direct
    # In a saturated six-core, five fresh pairs partition its complement.
    for c, n0, n1, n2 in product(range(4), range(6), range(6), range(6)):
        if n0 + n1 + n2 == 5 and n1 + 2 * n2 == 8 - c:
            hit = lambda t: sum(n for i, n in enumerate((n0, n1, n2)) if c + i == t)
            assert hit(5) <= hit(3)
    # Exhaust every triple packing on six sites, independently of the numerical bound.
    triples = [frozenset(t) for t in combinations(range(6), 3)]
    families = []

    def extend(fam, start):
        families.append(tuple(fam))
        for j in range(start, len(triples)):
            if all(len(triples[j] & t) <= 1 for t in fam):
                extend(fam + [triples[j]], j + 1)

    extend([], 0)
    assert max(map(len, families)) == 4
    assert all(len(f) <= 2 for f in families if any(not a & b for a, b in combinations(f, 2)))
    for m in (9, 10):
        q = m - 8
        # No six-core is entirely in the mark. Same outside point => disjoint triples.
        assert max(Q(9, 4) * (3 * r + 2 * s) for r in range(2 * q + 1) for s in range(9 - r)) <= 45
        # An internal six-core leaves a triple packing on its six sites.
        maximum = Q(0)
        for fam in families:
            for colors in product(range(q + 1), repeat=len(fam)):
                if any(
                    colors[i] and colors[i] == colors[j] and fam[i] & fam[j]
                    for i in range(len(fam))
                    for j in range(i)
                ):
                    continue
                r = sum(bool(c) for c in colors)
                s = len(fam) - r
                maximum = max(maximum, Q(15, 2) * 3 + Q(9, 4) * (3 * r + 2 * s))
        assert maximum <= 45
    assert Q(15, 2) * 2 + 4 * Q(9, 4) * 2 == 33
    assert 8 * Q(9, 4) * 2 == 36
    assert max(diagonals[1:]) == Q(37, 2)
    assert Q(63, 2) + Q(15, 2) * 4 + Q(15, 8) * 8 == Q(153, 2)
    assert Q(63, 2) + Q(15, 2) * 3 + Q(9, 4) * 8 == 72
    assert Q(37, 2) + 45 < 72 and Q(37, 2) + 36 < 72
    print("local certificate:", len(families), "six-site triple packings; diagonals", diagonals)


def histograms(count, total, gap, start=0):
    if count == 0:
        if total == gap == 0:
            yield ()
        return
    for d in range(start, 14):
        g = (d - 5) * (d - 6)
        if d * count > total or g > gap:
            continue
        for tail in histograms(count - 1, total - d, gap - g, d):
            yield (d,) + tail


def saturation_certificate():
    # Thirteen six-cores, intersections <=2: e is the total intersection deficit.
    # sum d=78, sum d^2=390-2e, and integer balancing implies e<=4.
    assert 14 * 5**2 + 2 * 4**2 == 382
    counts = []
    for e in range(5):
        hs = list(histograms(16, 78, 12 - 2 * e))
        counts.append(len(hs))
        for ds in hs:
            assert sum(d * d for d in ds) == 390 - 2 * e
            low = [d for d in ds if d <= 4]
            L = len(low)
            assert L <= 6 - e and sum(low) >= 5 * L - 6 + e
            if e >= 2:
                assert L < 5  # An unaffected core needs five disjoint low-endpoint pairs.
            elif e == 1:
                if L >= 5:
                    assert L == 5 and any(d > 2 for d in low)
                    # Eleven unaffected cores would force all low degrees <=2.
            else:
                if L >= 5:
                    assert sum(low) > 13 * (L - 5)
                    # Every core would contain at most L-5 low sites.
    assert all(counts)
    for a, b, e in product(range(5, 14), range(5, 14), range(5)):
        assert a * b > 2 * (a + b) + e  # The signed-column square bound forbids a zero codegree.
    assert 76**2 > 72 * 76 + 270
    assert all(m * m > 72 * m + 270 for m in range(76, 200))
    print(
        "thirteen-core degree histogram counts by deficit0..4:",
        counts,
        "=> at most12 saturated heads",
    )


CONDITIONERS = [
    ((9, 7), {(5, 3): 991, (8, 0): 9}, Q(23, 20)),
    ((2, 7, 7, 0), {(2, 3, 3, 0): 10000}, Q(4, 3)),
    ((3, 6, 6, 1), {(2, 3, 3, 0): 8013, (3, 2, 2, 1): 1987}, Q(4, 3)),
    ((4, 5, 5, 2), {(2, 3, 3, 0): 4081, (3, 2, 2, 1): 5775, (4, 1, 1, 2): 144}, Q(4, 3)),
    (
        (5, 4, 4, 3),
        {
            (2, 3, 3, 0): 1163,
            (3, 2, 2, 1): 6924,
            (4, 1, 1, 2): 1740,
            (5, 0, 3, 0): 86,
            (5, 3, 0, 0): 87,
        },
        Q(4, 3),
    ),
]


def admissible_types(d):
    return [
        e
        for e in product(*(range(n + 1) for n in d))
        if sum(e) == 8
        and all(
            sum(e[j] for j in range(len(d)) if j >> i & 1) <= 3
            for i in range((len(d) - 1).bit_length())
        )
    ]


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


def conditioning_certificate():
    for d, weights, lower in CONDITIONERS:
        es = admissible_types(d)
        assert set(weights) <= set(es) and min(weights.values()) > 0
        total = sum(weights.values())
        w = {e: Q(v, total) for e, v in weights.items()}
        vals = {e: sum(v * orbit_kernel(d, e, f) for f, v in w.items()) for e in es}
        a = min(vals.values())
        b = sum(v * vals[e] for e, v in w.items())
        assert a > 0 and b > 0 and a * a >= lower * b
        # Independent direct subset sum for each representative e against every used orbit f.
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
                direct = sum((price((mask & s).bit_count()) for s in sets), Q(0)) / len(sets)
                assert direct == orbit_kernel(d, e, f)
        print("conditioning", d, "types", len(es), "min inner", a, "norm square", b, "lower", lower)
    assert Q(23, 20) * 67 > Q(153, 2) and Q(4, 3) * 58 > Q(153, 2)
    assert 66 + 9 == 57 + 18 == 75


def census(p, xs, rows, name):
    # Full four-anchor interpolation; all homogeneous residual directions, including infinity.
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
            E = frozenset(core | fresh)
            if len(E) >= 8:
                record = (len(E), tuple(sorted(E)))
                if g not in chosen or record < chosen[g]:
                    chosen[g] = record
    E = [frozenset(s) for _, s in chosen.values()]
    cap = max(map(len, heads.values()))
    assert cap <= 6, (name, cap)
    sat = []
    for core in heads.values():
        users = [i for i, e in enumerate(E) if core <= e]
        if len(core) == 6 and len(users) == 5:
            assert all(len(E[i]) == 8 for i in users)
            assert set.union(*(set(E[i] - core) for i in users)) == set(range(16)) - core
            sat.append((core, set(users)))
    assert len(sat) <= 12
    assert all(len(c & d) <= 2 and not u & v for (c, u), (d, v) in combinations(sat, 2))
    energy = sum((averaged(len(e), len(f), len(e & f)) for e in E for f in E), Q(0))
    M = len(E)
    A = 5 * len(sat)
    assert M * M <= energy <= 72 * M + Q(9, 2) * A <= 72 * M + 270
    assert energy <= Q(153, 2) * M and M <= 75
    print(
        name,
        "heads max",
        cap,
        "labels",
        M,
        "full lengths",
        sorted(map(len, E)),
        "saturated",
        len(sat),
        "averaged energy",
        energy,
    )


def controls():
    rng = Random(3108)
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
    rows = [(0, 0)] * 6
    for g in range(5):
        for _ in range(2):
            v = rng.randrange(1, p)
            rows.append((-g * v % p, v))
    census(p, xs, rows, "saturated six-core with five fresh pairs")
    for m in range(9, 16):
        rows = [(0, 0)] * 6
        for j in range(6, 16):
            g = 0 if j < m else j
            v = rng.randrange(1, p)
            rows.append((-g * v % p, v))
        census(p, xs, rows, "long full support " + str(m))


def menon_boundary():
    # A 2-(16,6,2) incidence design, not a field-valued MCA witness.
    def q(x):
        return ((x & 1) * ((x >> 1) & 1) + ((x >> 2) & 1) * ((x >> 3) & 1)) % 2

    blocks = [sum(1 << x for x in range(16) if q(x ^ a)) for a in range(16)]
    assert all(b.bit_count() == 6 for b in blocks)
    assert all((a & b).bit_count() == 2 for a, b in combinations(blocks, 2))

    def works(ids):
        family = [blocks[i] for i in ids]
        allowed = [0] * 16
        for x, y in combinations(range(16), 2):
            if not any(b >> x & 1 and b >> y & 1 for b in family):
                allowed[x] |= 1 << y
                allowed[y] |= 1 << x

        @lru_cache(None)
        def matching(mask):
            if not mask:
                return True
            bit = mask & -mask
            x = bit.bit_length() - 1
            rest = mask ^ bit
            options = rest & allowed[x]
            while options:
                other = options & -options
                options ^= other
                if matching(rest ^ other):
                    return True
            return False

        return all(matching(65535 ^ b) for b in family)

    # Independent implementation: enumerate all945 perfect matchings first,
    # recording the block sets that forbid them. No graph recursion is used here.
    def pairings(sites):
        if not sites:
            yield ()
            return
        x = sites[0]
        for k in range(1, len(sites)):
            y = sites[k]
            for tail in pairings(sites[1:k] + sites[k + 1 :]):
                yield ((x, y),) + tail

    blockers = []
    for core in blocks:
        records = []
        for pairs in pairings(tuple(x for x in range(16) if not (core >> x & 1))):
            records.append(
                sum(
                    1 << i
                    for i, b in enumerate(blocks)
                    if any(b >> x & 1 and b >> y & 1 for x, y in pairs)
                )
            )
        assert len(records) == 945
        blockers.append(set(records))
    for size, expected in ((7, 0), (6, 448)):
        count = 0
        for ids in combinations(range(16), size):
            family = sum(1 << i for i in ids)
            independent = all(any(not (bad & family) for bad in blockers[i]) for i in ids)
            assert independent == works(ids)
            count += independent
        assert count == expected
    assert works((0, 1, 2, 4, 8, 15))
    print("Menon boundary: all11440 seven-block subfamilies fail;448 six-block subfamilies pass")
    print("This is a necessary matching test, NOT an MCA realization")


def main():
    local_certificate()
    saturation_certificate()
    conditioning_certificate()
    controls()
    menon_boundary()
    print("PASS: written all-field M8<=75; no30-label witness or exact M8 is claimed")


if __name__ == "__main__":
    main()
