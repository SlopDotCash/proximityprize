#!/usr/bin/env python3
"""Exact all-direction upper certificate for length 16, dimension 4, eight errors.

The proof is in sixteen-cubic-all-directions.md. No optimizer is needed.
Finite-field controls independently enumerate every four-anchor interpolant;
they test the accounting, not the universal quantifiers of the written proof.
"""

import sys

sys.dont_write_bytecode = True
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def capacity(c):
    assert 4 <= c <= 15
    return (16 - c) // max(1, 8 - c)


def stencil(a, b, c, p, q, r):
    """Total integer price of all four-subsets of this population profile."""
    return (
        5 * (a + b + c) * p * q * r
        + 4 * (b * c * p * q + a * c * p * r + a * b * q * r)
        + 2 * (comb(a, 2) * (b + c) * r + comb(b, 2) * (a + c) * q + comb(c, 2) * (a + b) * p)
        + 3 * a * b * c * (p + q + r)
    )


def quartet_certificate():
    # Three seven-cores: AB, AC, BC have three sites each; A,B,C each have one private.
    cores = ({0, 1, 2, 3, 4, 5, 9}, {0, 1, 2, 6, 7, 8, 10}, {3, 4, 5, 6, 7, 8, 11})

    def counts(s):
        return tuple(len(s & set(range(3 * i, 3 * i + 3))) for i in range(3)) + tuple(
            int(9 + i in s) for i in range(3)
        )

    prices = {frozenset(t): stencil(*counts(set(t))) for t in combinations(range(12), 4)}
    assert sum(prices.values()) == 504
    assert all(prices[t] == 0 for t in prices if any(t <= c for c in cores))
    histogram = {}
    for price in prices.values():
        histogram[price] = histogram.get(price, 0) + 1
    assert histogram == {0: 324, 2: 54, 3: 81, 4: 27, 5: 9}
    totals = {}
    for size in (5, 6):
        eligible = [
            frozenset(s)
            for s in combinations(range(12), size)
            if all(len(set(s) & c) <= 3 for c in cores)
        ]
        assert len(eligible) == {5: 252, 6: 27}[size]
        for s in eligible:
            direct = sum(prices[frozenset(t)] for t in combinations(s, 4))
            assert direct == stencil(*counts(set(s)))
            assert direct >= 10 * (size - 4)
        totals[size] = len(eligible)
    # Independently enumerate just the bounded population vectors, including impossible ones.
    checked = 0
    for a, b, c in product(range(4), repeat=3):
        for p, q, r in product(range(2), repeat=3):
            size = a + b + c + p + q + r
            if size in (5, 6) and max(a + b + p, a + c + q, b + c + r) <= 3:
                assert stencil(a, b, c, p, q, r) >= 10 * (size - 4)
                checked += 1
    assert 504 // 10 + 3 * 4 + 9 + 1 == 72
    print(
        "collinear-triple quartet: prices total 504, supports",
        totals,
        "population profiles",
        checked,
        "all-decoder cap 72",
    )
    print("all-triples-noncollinear quartet: four head caps 9 plus one outside cap 9 = 45")
    # Five incidences on distinct affine lines, each repeated at most three times.
    # Padded profiles include every partition of five; pairs on distinct lines cost >=6.
    for counts in product(range(4), repeat=5):
        if sum(counts) == 5:
            assert comb(5, 2) - sum(comb(c, 2) for c in counts) >= 6
    assert comb(13, 2) // 6 + (comb(13, 4) - 3 * comb(7, 4)) // 15 + 9 + 1 == 63
    assert (comb(14, 4) - 3 * comb(7, 4)) // 15 + 6 + 1 == 66
    print("three constant-direction rich heads: zero-set sizes 12..16 give 72,63,66,4,1")


def anchor_certificate():
    assert [capacity(c) for c in range(4, 16)] == [3, 3, 5, 9, 8, 7, 6, 5, 4, 3, 2, 1]
    ordinary = Q(64, 3)
    exceptional = Q(140, 9)
    assert Q(comb(7, 4), capacity(7)) + Q(comb(8, 4) - comb(7, 4), 3) == exceptional
    assert Q(comb(6, 4), capacity(6)) + Q(comb(8, 4) - comb(6, 4), 3) == ordinary
    assert Q(comb(8, 4), 3) > ordinary
    # Nine-hit cases: largest local fit 8, 7, or <=6.
    long_prices = [Q(70, 8) + Q(56, 3), Q(35, 9) + Q(91, 3), Q(126, 5)]
    assert min(long_prices) > ordinary
    assert all(Q(comb(a, 4), 9) > ordinary for a in range(10, 17))
    # All-collinear constant-direction heads: Cauchy and the cubic pair bound.
    bounds = []
    for union in range(13, 17):
        heads = (4 * union) // (49 - 3 * union)
        exceptional_labels = (16 - union) * heads + 1
        assert exceptional_labels <= 17
        bounds.append((union, heads, exceptional_labels))
    assert (9 * comb(16, 4) + 52 * 27) // 192 == 92
    assert (9 * comb(16, 4) + 52 * 17) // 192 == 89
    assert [(9 * comb(16, 4) + 52 * 9 * h) // 192 for h in range(4)] == [85, 87, 90, 92]
    print("four-anchor capacities", [capacity(c) for c in range(4, 16)])
    print("short witness prices: ordinary 64/3, seven-core 140/9; all longer witnesses cost more")
    print("constant direction (union, head cap, exceptional label cap)", bounds)
    print("global bound: 192 M <= 16380 + 52 Q; Q<=27 gives M<=92")


def nine_error_certificate():
    caps = {c: (16 - c) // max(1, 7 - c) for c in range(4, 16)}
    assert [caps[c] for c in (4, 5, 6, 7)] == [4, 5, 10, 9]
    assert Q(15, 10) + Q(20, 4) == Q(13, 2)
    for five_heads in range(4):
        assert Q(5 * five_heads, 5) + Q(35 - 5 * five_heads, 4) >= 8
    assert Q(35, 9) + Q(35, 4) >= 8
    assert Q(15, 10) + Q(55, 5) >= 8
    assert Q(70, 5) >= 8
    assert all(Q(comb(a, 4), 10) >= 8 for a in range(9, 17))
    assert (2 * comb(16, 4) + 3 * 10 * 21) // 16 == 266
    fibers = [0] * 16
    for sites in combinations(range(16), 6):
        fibers[sum(sites) % 16] += 1
    assert fibers == [497, 504] * 8
    assert (comb(16, 6) + comb(8, 3)) // 16 == 504
    assert 16 + 4 * comb(504, 2) == 507040 < 266 * 2**128
    assert 2**136 < 266 * 2**128 < 504 * 2**128 < 2**137
    print("nine errors: 16 M9 <= 3640+3 Q6, Q6<=210 gives M9<=266")
    print("ten-error product fibers:", fibers, "; exact first failure 10 for budgets 266..503")
    # The transfer guard p^b>2^160 in this q interval holds exactly for these degree/residue types.
    passing = []
    for degree in range(1, 9):
        for residue, b in zip((1, 3, 5, 7, 9, 11, 13, 15), (2, 8, 8, 4, 4, 8, 8, 2)):
            if pow(residue, degree, 16) != 1:
                continue
            if b == 2 * degree:
                passing.append((degree, residue))
            else:
                assert b <= degree  # Then p^b<=q<2^137, so the strict guard fails.
    assert passing == [(1, 1), (2, 7), (2, 9), (4, 3), (4, 5), (4, 11), (4, 13)]
    print("window guard: prime fields; degree 2 at residues 7,9; degree 4 at residues 3,5,11,13")


def census(p, xs, rows, name, constant_three=False):
    """Independent complete head enumeration, projective labels, and invoice check."""
    assert len(xs) == 16 and len(set(xs)) == 16
    anchors, heads, candidates = {}, {}, {}
    for T in combinations(range(16), 4):
        prediction = []
        for x in xs:
            value = [0, 0]
            for i in T:
                weight = 1
                for j in T:
                    if i != j:
                        weight = weight * (x - xs[j]) * pow(xs[i] - xs[j], -1, p) % p
                for k in range(2):
                    value[k] += weight * rows[i][k]
            prediction.append(tuple(v % p for v in value))
        prediction = tuple(prediction)
        anchors[T] = prediction
        if prediction in heads:
            continue
        core, groups = set(), {}
        for j in range(16):
            du, dv = ((rows[j][k] - prediction[j][k]) % p for k in range(2))
            if not du and not dv:
                core.add(j)
            else:
                label = -du * pow(dv, -1, p) % p if dv else p
                groups.setdefault(label, set()).add(j)
        heads[prediction] = core
        for label, fresh in groups.items():
            support = core | fresh
            if len(support) < 8:
                continue
            word = tuple((a + label * b) % p if label != p else b for a, b in prediction)
            record = (word, tuple(sorted(support)))
            if label not in candidates or record < candidates[label]:
                candidates[label] = record
    invoice, exceptional, usages = Q(0), 0, {}
    for label, (word, support) in candidates.items():
        local = Q(0)
        core_sizes = []
        for T in combinations(support, 4):
            prediction = anchors[T]
            core = heads[prediction]
            assert core <= set(support) and len(core) < len(support)
            assert tuple((a + label * b) % p if label != p else b for a, b in prediction) == word
            local += Q(1, capacity(len(core)))
            core_sizes.append(len(core))
            usages[T] = usages.get(T, 0) + 1
        is_exceptional = len(support) == 8 and max(core_sizes) == 7
        exceptional += is_exceptional
        assert local >= (Q(140, 9) if is_exceptional else Q(64, 3))
        invoice += local
    assert all(r <= capacity(len(heads[anchors[T]])) for T, r in usages.items())
    assert invoice <= comb(16, 4)
    assert 192 * len(candidates) <= 16380 + 52 * exceptional
    assert len(candidates) <= 92
    if constant_three:
        zeros = sum(v == 0 for u, v in rows)
        assert zeros >= 12
        if zeros < 16:
            assert sum(len(c) >= 7 for c in heads.values()) == 3
        assert len(candidates) <= {12: 72, 13: 63, 14: 66, 15: 4, 16: 1}[zeros]
    print(
        name,
        "projective bad labels",
        len(candidates),
        "exceptional chosen witnesses",
        exceptional,
        "invoice",
        str(invoice),
        "seven-cores",
        sum(len(c) == 7 for c in heads.values()),
    )
    return len(candidates)


def collinear_quartet_control(p):
    z = next(
        pow(a, (p - 1) // 16, p)
        for a in range(2, p)
        if pow(pow(a, (p - 1) // 16, p), 8, p) == p - 1
    )
    xs = [pow(z, j, p) for j in range(16)]
    I, J, K = ({j for j in range(16) if mask >> j & 1} for mask in (21, 24608, 32960))

    def locator(s, x):
        v = 1
        for j in s:
            v = v * (x - xs[j]) % p
        return v

    pivot = min(K)
    scale = locator(I, xs[pivot]) * pow(locator(J, xs[pivot]), -1, p) % p
    old = [(0, locator(I, x), scale * locator(J, x) % p) for x in xs]
    assert all(old[j][1] == old[j][2] for j in K)
    private = sorted(set(range(16)) - (I | J | K))[:3]
    union = I | J | K | set(private)
    h = {j: 0 for j in I | J}
    h.update({j: old[j][1] for j in K})
    h.update({j: old[j][i] for i, j in enumerate(private)})
    zeros = (min(I), min(K), private[2])

    def C(x):
        value = 0
        for i in zeros:
            term = h[i]
            for j in zeros:
                if i != j:
                    term = term * (x - xs[j]) * pow(xs[i] - xs[j], -1, p) % p
            value += term
        return value % p

    rows = [(h[j], 0) if j in union else (C(xs[j]), locator(zeros, xs[j])) for j in range(16)]
    assert all(sum(rows[j] == (old[j][i], 0) for j in range(16)) == 7 for i in range(3))
    assert sum(rows[j] == (C(xs[j]), locator(zeros, xs[j])) for j in range(16)) == 7
    assert census(p, xs, rows, "collinear-triple quartet F_" + str(p)) <= 72
    if p == 65537:
        exterior = sorted(set(range(16)) - union)
        for extra_zeros in range(5):
            rows = [
                (h[j], 0)
                if j in union
                else ((1000 + j**3 + j**5) % p, int(exterior.index(j) >= extra_zeros))
                for j in range(16)
            ]
            assert all(sum(rows[j] == (old[j][i], 0) for j in range(16)) == 7 for i in range(3))
            census(
                p,
                xs,
                rows,
                "constant triple, " + str(12 + extra_zeros) + " zero sites",
                constant_three=True,
            )


def controls():
    # Arbitrary domains and small characteristics are deliberately included.
    from random import Random

    random = Random(3105)
    for p in (17, 19, 97):
        xs = list(range(1, 17))
        rows = [(random.randrange(p), random.randrange(p)) for _ in xs]
        census(p, xs, rows, "random F_" + str(p))
        rows = [(0, 0)] * 9 + [(random.randrange(p), random.randrange(p)) for _ in range(7)]
        census(p, xs, rows, "nine-site core F_" + str(p))
    for p in (17, 97, 65537):
        collinear_quartet_control(p)
    # The previously certified lower example is a control for the global upper proof.
    import probe_sixteen_cubic_double_extra as old

    data = old.certificate()
    _, rows, _, _, _, D, X, Y, _ = data
    p = 2**128 - 159
    z = pow(5, (p - 1) // 16, p)

    def ev(a):
        return sum(c * pow(z, i, p) for i, c in enumerate(a)) % p

    uv = [tuple(ev(a) for a in row) for row in rows]
    uv[0] = (ev(X) * pow(ev(D), -1, p) % p, ev(Y) * pow(ev(D), -1, p) % p)
    assert census(p, [pow(z, j, p) for j in range(16)], uv, "29-label cyclotomic witness") == 29


if __name__ == "__main__":
    quartet_certificate()
    anchor_certificate()
    nine_error_certificate()
    controls()
