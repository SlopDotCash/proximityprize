#!/usr/bin/env python3
"""Exact certificates for the written smooth-sixteen cubic MCA bound M8 <= 68.

Characteristic zero or p^b > 2^160 (p > 2^80 suffices), arbitrary extensions, cosets and positive
widths. This is not an end-to-end Lean verification. No numerical solver is
used. See sixteen-cubic-matching-prices.md for transfer and completeness.
"""

import sys

sys.dont_write_bytecode = True
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
import probe_sixteen_cubic_coupled_gram as old
from probe_sixteen_cubic_anchored_prices import CERTIFICATES

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
P = 65537
Z = pow(3, (P - 1) // 16, P)
XS = [pow(Z, i, P) for i in range(16)]
ALL = 65535


def price(t):
    return Q((t - 4) * (t - 1) * (8 * t - 11), 48)


def rotate(mask, b):
    return ((mask << b) | (mask >> (16 - b))) & ALL


def reflect(mask):
    return sum(1 << (-i % 16) for i in range(16) if mask >> i & 1)


def representatives(k):
    reps = Counter()
    for t in combinations(range(16), k):
        mask = sum(1 << i for i in t)
        key = min(rotate(m, b) for m in (mask, reflect(mask)) for b in range(16))
        reps[key] += 1
    assert sum(reps.values()) == comb(16, k)
    return sorted(reps)


def eight_packings():
    """Every vertex of an eight-block triple packing has degree exactly three."""
    triples = list(combinations(range(8), 3))
    masks = {t: sum(1 << i for i in t) for t in triples}
    answer = set()

    def extend(family, degrees):
        if len(family) == 8:
            assert degrees == [3] * 8
            answer.add(tuple(sorted(family)))
            return
        i = next(j for j, d in enumerate(degrees) if d < 3)
        possible = [
            t
            for t in triples
            if i in t
            and all(degrees[j] < 3 for j in t)
            and all((masks[t] & s).bit_count() <= 1 for s in family)
        ]
        for more in combinations(possible, 3 - degrees[i]):
            if any((masks[a] & masks[b]).bit_count() > 1 for a, b in combinations(more, 2)):
                continue
            ds = degrees[:]
            for t in more:
                for j in t:
                    ds[j] += 1
            if max(ds) <= 3:
                extend(family + tuple(masks[t] for t in more), ds)

    extend((), [0] * 8)
    assert len(answer) == 840
    # Independent orbit construction gives the same 840 labeled configurations.
    base = min(answer)
    orbit = set()
    for perm in permutations(range(8)):
        orbit.add(tuple(sorted(sum(1 << perm[i] for i in range(8) if t >> i & 1) for t in base)))
    assert orbit == answer
    return sorted(answer)


PERMS4 = [
    (p, (-1) ** sum(p[i] > p[j] for i in range(4) for j in range(i + 1, 4)))
    for p in permutations(range(4))
]


def determinant4(rows):
    value = 0
    for p, sign in PERMS4:
        term = sign
        for i in range(4):
            term = term * rows[i][p[i]] % P
        value += term
    return value % P


def independent_minor(rows):
    """Find four independent original rows; verify their determinant independently."""
    basis = {}
    selected = []
    for row in rows:
        r = row[:]
        for i in range(4):
            if not r[i]:
                continue
            if i in basis:
                a = r[i]
                r = [(v - a * w) % P for v, w in zip(r, basis[i])]
            else:
                inv = pow(r[i], -1, P)
                basis[i] = [v * inv % P for v in r]
                selected.append(row)
                break
        if len(basis) == 4:
            assert determinant4(selected) != 0
            return
    raise AssertionError("A maximal packing has a noncubic kernel")


def exclude_eight_five_cores():
    families = eight_packings()
    reps = representatives(8)
    assert len(reps) == 440
    count = 0
    for support in reps:
        xs = [XS[i] for i in range(16) if support >> i & 1]
        rows = {}
        for t in combinations(range(8), 5):
            # Integral signed Vandermonde cofactors, restricted to the last four
            # sites after subtracting the cubic interpolant on the first four.
            row = [0] * 4
            for pos, i in enumerate(t):
                if i < 4:
                    continue
                others = [j for j in t if j != i]
                v = (-1) ** pos
                for a, b in combinations(others, 2):
                    v = v * (xs[b] - xs[a]) % P
                row[i - 4] = v
            rows[sum(1 << i for i in t)] = row
        for family in families:
            independent_minor([rows[255 ^ t] for t in family])
            count += 1
    assert count == 369600
    # Hadamard: four-root Vandermonde <=16, restricted row norm <=32,
    # four-row minor <=2^20 in each of the eight embeddings.
    assert (2**4 * 2) ** 4 == 2**20
    assert (2**20) ** 8 == 2**160
    print(
        "rank exclusion:840 packings x440 supports;369600 nonzero minors, two determinant methods"
    )


def perfect_matchings(items):
    if not items:
        yield ()
        return
    a = items[0]
    for j in range(1, len(items)):
        b = items[j]
        for tail in perfect_matchings(items[1:j] + items[j + 1 :]):
            yield ((a, b),) + tail


def matching_prices():
    ratios = {}
    for a, b in combinations(range(16), 2):
        ratios[a, b] = {}
        rr = {
            i: (XS[a] - XS[i]) * pow(XS[b] - XS[i], -1, P) % P for i in range(16) if i not in (a, b)
        }
        for t in combinations(rr, 3):
            value = 1
            for i in t:
                value = value * rr[i] % P
            ratios[a, b][sum(1 << i for i in t)] = value
    reps = representatives(6)
    assert len(reps) == 280
    matchings = list(perfect_matchings(tuple(range(10))))
    assert len(matchings) == 945
    hist = Counter()
    for core in reps:
        sites = [i for i in range(16) if core >> i & 1]
        exterior = [i for i in range(16) if not core >> i & 1]
        triples = [sum(1 << i for i in t) for t in combinations(sites, 3)]
        weights = {
            (i, j): max(Counter(ratios[exterior[i], exterior[j]][t] for t in triples).values())
            for i, j in combinations(range(10), 2)
        }

        @lru_cache(None)
        def dp(mask, s):
            if not s:
                return 0
            if mask.bit_count() < 2 * s:
                return -100
            bit = mask & -mask
            i = bit.bit_length() - 1
            rest = mask ^ bit
            return max(
                [dp(rest, s)]
                + [
                    weights[i, j] + dp(rest ^ (1 << j), s - 1)
                    for j in range(i + 1, 10)
                    if rest >> j & 1
                ]
            )

        values = tuple(dp(1023, s) for s in range(1, 6))
        direct = [0] * 5
        for matching in matchings:
            ws = sorted((weights[pair] for pair in matching), reverse=True)
            for s in range(1, 6):
                direct[s - 1] = max(direct[s - 1], sum(ws[:s]))
        assert values == tuple(direct)
        assert all(a <= b for a, b in zip(values, (4, 7, 10, 13, 15)))
        hist[values] += 1
    assert tuple(max(v[i] for v in hist) for i in range(5)) == (4, 7, 10, 13, 15)
    # A cross-multiplied collision difference has two products of six chords.
    assert (2 * 2**6) ** 8 == 2**56 < 2**80
    print("matching:280 cores; DP agrees with945 complete matchings each; maxima4,7,10,13,15")
    print("matching profile multiplicities", sorted(hist.items()))


def kernel_and_mass():
    old.price = price
    old.DIFF = [
        sum((-1) ** (j - i) * comb(j, i) * price(i) for i in range(j + 1)) for j in range(4)
    ]
    for t in range(9):
        assert price(t) == 1 + Q(1139, 156) * Q(t - 4, 4) + 14 * Q(
            15 * t * t - 120 * t + 224, 224
        ) + Q(112, 13) * Q((t - 4) * (13 * t * t - 104 * t + 168), 672)
    assert all(price(t) <= 0 for t in range(5))
    assert 0 < price(5) + 2 * price(3) < price(5) < price(6)
    assert price(8) + 14 * price(5) <= Q(533, 8)
    assert price(8) + 2 * price(6) + 8 * price(5) <= Q(533, 8)
    assert price(8) + 3 * price(6) + Q(13, 2) * price(5) == Q(279, 4)
    assert price(8) + 4 * price(6) + 6 * (price(5) + 2 * price(3)) == Q(279, 4)
    for m in (9, 10):
        loss = price(6) - old.averaged(8, m, 6)
        assert loss >= Q(2, 3) * (price(6) - price(5))
        assert price(8) + 3 * price(6) + Q(20, 3) * price(5) - loss <= Q(533, 8)
        assert price(8) + 3 * price(6) + 7 * price(5) - 2 * loss <= Q(533, 8)
    triples = [frozenset(t) for t in combinations(range(6), 3)]
    families = []

    def extend(fam, start):
        families.append(fam)
        for j in range(start, len(triples)):
            if all(len(triples[j] & t) <= 1 for t in fam):
                extend(fam + (triples[j],), j + 1)

    extend((), 0)
    assert len(families) == 271
    for m in (9, 10):
        q = m - 8
        local = Q(0)
        for fam in families:
            for colors in product(range(q + 1), repeat=len(fam)):
                if any(
                    colors[i] and colors[i] == colors[j] and fam[i] & fam[j]
                    for i in range(len(fam))
                    for j in range(i)
                ):
                    continue
                r = sum(bool(c) for c in colors)
                local = max(local, 3 * price(6) + (2 * len(fam) + r) * price(5))
        assert local <= 3 * price(6) + (m) * price(5)
        external = (16 + 2 * q) * price(5)
        assert old.averaged(m, m, m) + max(local, external) < 64
    for m in range(11, 17):
        assert old.averaged(m, m, m) + max(2 * price(6) + 8 * price(5), 16 * price(5)) < 64

    # Replay the eleven-core moment dual on every possible degree histogram.
    @lru_cache(None)
    def histograms(n, total, squares, start=0):
        if n == 0:
            return ((),) if total == squares == 0 else ()
        out = []
        for d in range(start, min(6, total // n) + 1):
            if d * d > squares or (total - d) ** 2 > (n - 1) * (squares - d * d):
                continue
            out.extend((d,) + tail for tail in histograms(n - 1, total - d, squares - d * d, d))
        return tuple(out)

    counts = []
    for e in range(7):
        hs = histograms(16, 66, 286 - 2 * e)
        counts.append(len(hs))
        for ds in hs:
            a = sum(11 - d for d in ds if d <= 3)
            f = ds.count(4)
            bound = min(a + 3 * (f // 2), (a + 7 * f) // 2) + 4 * e
            assert bound <= 48
            # Exact continuous dual, independent of histogram rounding.
            ns = Counter(ds)
            expression = Q(15, 16) * a + Q(7, 4) * f + 4 * e
            assert (
                Q(97, 2) - expression
                == Q(615, 16) * ns[0] + Q(173, 8) * ns[1] + Q(141, 16) * ns[2] + Q(9, 4) * ns[6]
            )
    assert counts == [8, 6, 5, 3, 2, 2, 1]
    assert 533 * 69 + 25 * 50 < 8 * 69**2
    for n in range(69, 201):
        assert 533 * n + 25 * 50 < 8 * n * n
    print("kernel: all full lengths8..16,271 local packings;27 incidence histograms;weak cap68")


THREE = (
    (1, 4, 4, 0, 3, 1, 1, 2),
    {
        (0, 2, 3, 0, 2, 1, 0, 0): 1603,
        (0, 3, 2, 0, 2, 0, 1, 0): 1603,
        (1, 2, 2, 0, 1, 1, 1, 0): 2295,
        (1, 2, 2, 0, 2, 0, 0, 1): 4350,
        (1, 2, 3, 0, 1, 1, 0, 0): 74,
        (1, 3, 2, 0, 1, 0, 1, 0): 74,
    },
    Q(17, 10),
)


def conditioners():
    lower = [Q(5813, 5000), Q(7, 5), Q(7, 5), Q(7, 5), Q(269, 200)]
    certificates = [(d, w, bound) for (d, w, _), bound in zip(old.NEW_CONDITIONERS[:5], lower)] + [
        THREE
    ]
    for d, weights, bound in certificates:
        es = old.admissible_types(d)
        assert set(weights) <= set(es)
        w = {e: Q(v, sum(weights.values())) for e, v in weights.items()}
        vals = {e: sum(v * old.orbit_kernel(d, e, f) for f, v in w.items()) for e in es}
        a = min(vals.values())
        b = sum(v * vals[e] for e, v in w.items())
        assert a > 0 and b > 0 and a * a >= bound * b
        cells = [i for i, n in enumerate(d) for _ in range(n)]
        literal = {e: [] for e in w}
        for s in combinations(range(16), 8):
            e = tuple(sum(cells[x] == i for x in s) for i in range(len(d)))
            if e in literal:
                literal[e].append(sum(1 << x for x in s))
        for e in es:
            mask = 0
            for i, n in enumerate(e):
                for x in [j for j, c in enumerate(cells) if c == i][:n]:
                    mask |= 1 << x
            for f, sets in literal.items():
                assert sum((price((mask & s).bit_count()) for s in sets), Q(0)) / len(
                    sets
                ) == old.orbit_kernel(d, e, f)
        print("conditioner", d, "a", a, "b", b, "ratio >=", bound)
    assert Q(5813, 5000) * 60 > Q(279, 4)
    assert Q(7, 5) * 50 > Q(279, 4)
    assert Q(269, 200) * 52 > Q(279, 4)
    assert Q(17, 10) * 42 > Q(279, 4)
    triples = [(d, w) for d, w in CERTIFICATES if len(d) == 8]
    assert len(triples) == 13
    maxima = []
    for d, w in triples:
        total = sum(v * old.prod(comb(n, k) for n, k in zip(d, a)) for a, v in w)
        outsiders = total // 10000
        edges = sum(
            sum(d[m] for m in range(8) if m >> i & 1 and m >> j & 1) == 3
            for i, j in combinations(range(3), 2)
        )
        if d == THREE[0]:
            outsiders = min(outsiders, 41)
        maxima.append(outsiders + 27 - min(edges, 2))
    assert max(maxima) == 68
    assert max(68, 59 + 9, 49 + 18, 51 + 17, max(maxima), 67, 66, 45, 19) == 68
    print("rich sectors:1,2,3 or more heads all <=68; thirteen stencil totals", maxima)


def characteristic_guard():
    expected = [2, 8, 8, 4, 4, 8, 8, 2]
    for residue, b in zip(range(1, 16, 2), expected):
        powers = {1}
        v = residue
        while v != 1:
            powers.add(v)
            v = v * residue % 16
        group = powers | {(-a) % 16 for a in powers}
        assert len(group) == b
        for degree in range(1, 8):
            if pow(residue, degree, 16) != 1:
                continue
            allowed = (
                degree == 1
                or (degree == 2 and residue in (7, 9))
                or (degree == 4 and residue in (3, 5, 11, 13))
            )
            assert (b == 2 * degree) if allowed else (b <= degree)
    assert 2**134 < 68 * 2**128 < 71 * 2**128 < 2**135
    assert 2**160 < 2**268 and 2**135 < 2**160
    print("guard:p^b>2^160;budget68..70 prime/quadratic/quartic residue types checked")


def main():
    assert all(P % d for d in range(2, 257))
    assert pow(Z, 16, P) == 1 and pow(Z, 8, P) == P - 1
    exclude_eight_five_cores()
    matching_prices()
    kernel_and_mass()
    conditioners()
    characteristic_guard()
    print(
        "PASS: written M8<=68 on smooth sixteen-site cosets, char0 or p^b>2^160; not end-to-end Lean"
    )


if __name__ == "__main__":
    main()
