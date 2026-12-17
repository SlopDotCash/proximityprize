#!/usr/bin/env python3
"""Exact joint-matching certificate for written smooth-sixteen cubic M8 <= 67.

Same guard as the frozen 68 proof: characteristic zero or p^b > 2^160,
b = |<p,-1> mod 16|. No numerical optimizer or external certificate file.
The global geometric assembly is written, not an end-to-end Lean theorem.
"""

import sys

sys.dont_write_bytecode = True
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb
import probe_sixteen_cubic_matching_prices as previous

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

BASE = Q(4057, 60)  # per critical support, not per critical core
LIMIT = 5120  # joint excess in units of 1/120


def edge_weights(core):
    inside = [i for i in range(16) if core >> i & 1]
    outside = [i for i in range(16) if not core >> i & 1]
    weights = {}
    for a, b in combinations(outside, 2):
        ratios = {
            i: (previous.XS[a] - previous.XS[i])
            * pow(previous.XS[b] - previous.XS[i], -1, previous.P)
            % previous.P
            for i in inside
        }
        counts = Counter(
            ratios[i] * ratios[j] * ratios[k] % previous.P for i, j, k in combinations(inside, 3)
        )
        weights[(1 << a) | (1 << b)] = max(counts.values())
    return outside, weights


def matching_states(core):
    outside, weights = edge_weights(core)
    edges = list(weights)
    index = {e: i for i, e in enumerate(edges)}
    states = set()
    for matching in previous.perfect_matchings(tuple(outside)):
        es = [(1 << a) | (1 << b) for a, b in matching]
        mask = sum(1 << index[e] for e in es)
        total = sum(weights[e] for e in es)
        states.add((mask, 320 * total - 3520))
        for e in es:
            states.add((mask ^ (1 << index[e]), 580 * (total - weights[e]) - 6516))
    assert Counter(m.bit_count() for m, _ in states) == {4: 4725, 5: 945}
    return edges, weights, sorted(states, key=lambda item: (-item[1], item[0]))


def core_profiles():
    profiles = {}
    for core in previous.representatives(6):
        outside, weights = edge_weights(core)
        best = [0] * 5
        for matching in previous.perfect_matchings(tuple(outside)):
            ws = sorted((weights[(1 << a) | (1 << b)] for a, b in matching), reverse=True)
            for s in range(1, 6):
                best[s - 1] = max(best[s - 1], sum(ws[:s]))
        score = max(0, 580 * best[3] - 6516, 320 * best[4] - 3520)
        for m in (core, previous.reflect(core)):
            for shift in range(16):
                c = previous.rotate(m, shift)
                assert c not in profiles or profiles[c] == score
                profiles[c] = score
    assert len(profiles) == 8008
    assert Counter(profiles.values()) == {0: 7568, 320: 360, 960: 48, 1280: 32}
    return profiles


def joint_certificate(profiles, reverse=False):
    """Complete weighted clique enumeration with conditional matching prices.

    Forbidden edges accumulate from ALL chosen cores; charges are recomputed
    for old and new cores after every join. A proper coloring bounds any
    extension. Symmetry leaves five possible expensive distinguished cores.
    """
    nodes = sorted(
        (c for c, score in profiles.items() if score),
        key=lambda c: (profiles[c], c),
        reverse=reverse,
    )
    data = [matching_states(c) for c in nodes]
    assert len(nodes) == 440
    for c, (_, _, states) in zip(nodes, data):
        assert max(0, states[0][1]) == profiles[c]
    adjacent = [
        sum(1 << j for j, d in enumerate(nodes) if c != d and (c & d).bit_count() <= 2)
        for c in nodes
    ]
    forbidden = [
        [
            sum(
                1 << k
                for k, edge in enumerate(data[i][0])
                if (c & d).bit_count() == 2 and edge & d == edge
            )
            for d in nodes
        ]
        for i, c in enumerate(nodes)
    ]
    queries = 0
    dp_checks = 0

    def independent_dp(i, bad):
        edges, weights, _ = data[i]
        allowed = {edge: weights[edge] for k, edge in enumerate(edges) if not bad >> k & 1}
        outside = 65535 ^ nodes[i]

        @lru_cache(None)
        def solve(mask, s):
            if not s:
                return 0
            if mask.bit_count() < 2 * s:
                return -1000
            bit = mask & -mask
            rest = mask ^ bit
            candidates = [solve(rest, s)]
            tail = rest
            while tail:
                other = tail & -tail
                tail ^= other
                edge = bit | other
                if edge in allowed:
                    candidates.append(allowed[edge] + solve(rest ^ other, s - 1))
            return max(candidates)

        return max(0, 580 * solve(outside, 4) - 6516, 320 * solve(outside, 5) - 3520)

    @lru_cache(300000)
    def value(i, bad):
        nonlocal queries, dp_checks
        queries += 1
        answer = max(0, next((v for mask, v in data[i][2] if not mask & bad), -100000))
        # Independent recurrence on every unrestricted core and a deterministic
        # sample of restricted queries, in both complete search orderings.
        if not bad or queries % 997 == 0:
            assert answer == independent_dp(i, bad)
            dp_checks += 1
        return answer

    calls = 0

    def visit(candidates, chosen, bads):
        nonlocal calls
        calls += 1
        current = sum(value(i, bad) for i, bad in zip(chosen, bads))
        assert current <= LIMIT, (current, [nodes[i] for i in chosen])
        if len(chosen) == 11:
            return
        # Each part is independent in the compatibility graph. An extension
        # uses at most one member per part, whose present price only decreases.
        remaining = candidates
        order, bounds = [], []
        bound = 0
        while remaining:
            color = remaining
            part, maximum = [], 0
            color_mask = 0
            while color:
                i = color.bit_length() - 1
                bit = 1 << i
                bad = 0
                for j in chosen:
                    bad |= forbidden[i][j]
                assert not adjacent[i] & color_mask
                color_mask |= bit
                maximum = max(maximum, value(i, bad))
                part.append((i, bad))
                remaining ^= bit
                color ^= bit
                color &= ~adjacent[i]
            bound += maximum
            for item in part:
                order.append(item)
                bounds.append(bound)
        assert len(order) == candidates.bit_count()
        for (i, bad), upper in zip(reversed(order), reversed(bounds)):
            if current + upper <= LIMIT:
                return
            if value(i, bad):
                bs = [b | forbidden[j][i] for j, b in zip(chosen, bads)]
                visit(candidates & adjacent[i], chosen + [i], bs + [bad])
            candidates &= ~(1 << i)

    roots = [
        i
        for i, c in enumerate(nodes)
        if profiles[c] > 320
        and c == min(previous.rotate(m, b) for m in (c, previous.reflect(c)) for b in range(16))
    ]
    assert {nodes[i] for i in roots} == {1421, 2587, 4437, 1365, 5205}
    assert 11 * 320 < LIMIT
    for i in roots:
        visit(adjacent[i], [i], [0])
    # The finite relaxation really attains 5120; this is NOT a received-word witness.
    witness = [2842, 10348, 21525, 45472, 34498]
    assert all((c & d).bit_count() <= 2 for c, d in combinations(witness, 2))
    total = 0
    for c in witness:
        i = nodes.index(c)
        bad = 0
        for d in witness:
            if d != c:
                bad |= forbidden[i][nodes.index(d)]
        total += independent_dp(i, bad)
    assert total == LIMIT
    print(
        "joint matching",
        "reverse" if reverse else "forward",
        "calls",
        calls,
        "DP checks",
        dp_checks,
        "exact excess",
        LIMIT,
        flush=True,
    )


CONDITIONERS = [
    (
        (1, 4, 4, 0, 4, 0, 0, 3),
        {
            (0, 2, 3, 0, 3, 0, 0, 0): 7075,
            (0, 3, 2, 0, 3, 0, 0, 0): 7075,
            (0, 3, 3, 0, 2, 0, 0, 0): 7075,
            (1, 2, 2, 0, 2, 0, 0, 1): 78776,
        },
        Q(5, 3),
        41,
    ),
    (
        (1, 4, 3, 1, 3, 1, 2, 1),
        {
            (0, 2, 2, 1, 3, 0, 0, 0): 4414,
            (0, 2, 3, 0, 2, 1, 0, 0): 4414,
            (0, 3, 2, 0, 2, 0, 1, 0): 15082,
            (1, 1, 2, 1, 2, 1, 0, 0): 8189,
            (1, 2, 1, 1, 2, 0, 1, 0): 21689,
            (1, 2, 2, 0, 1, 1, 1, 0): 21689,
            (1, 2, 2, 0, 2, 0, 0, 1): 15772,
            (1, 3, 1, 0, 1, 0, 2, 0): 8751,
        },
        Q(7, 4),
        39,
    ),
]


def global_accounting():
    f, old = previous.price, previous.old
    v = Q(533, 8)
    assert BASE - v == Q(119, 120)
    for w in range(21):
        assert 120 * (4 * f(8) + 12 * f(6) + 2 * w * f(5) - 4 * BASE) == 580 * w - 6516
        assert 120 * (5 * f(8) + 20 * f(6) + 2 * w * (f(5) + 2 * f(3)) - 5 * BASE) == 320 * w - 3520
    excess = Q(119 * 50 + LIMIT, 120)
    assert excess == Q(369, 4)
    for n, factor in [(68, Q(1)), (59, Q(5813, 5000)), (51, Q(269, 200))]:
        assert factor * n * n > v * n + excess
        assert 2 * factor * n > v  # separation increases beyond the first failure
    assert 68**2 - v * 68 - excess == Q(5, 4)
    improved = {}
    for d, weights, lower, cap in CONDITIONERS:
        es = old.admissible_types(d)
        assert set(weights) <= set(es)
        w = {e: Q(c, sum(weights.values())) for e, c in weights.items()}
        vals = {e: sum(c * old.orbit_kernel(d, e, f) for f, c in w.items()) for e in es}
        a = min(vals.values())
        b = sum(c * vals[e] for e, c in w.items())
        assert a > 0 and b > 0 and a * a >= lower * b
        assert lower * (cap + 1) > Q(279, 4)
        cells = [i for i, n in enumerate(d) for _ in range(n)]
        literal = {e: [] for e in w}
        for s in combinations(range(16), 8):
            e = tuple(sum(cells[x] == i for x in s) for i in range(8))
            if e in literal:
                literal[e].append(sum(1 << x for x in s))
        for e in es:
            mask = sum(
                1 << x
                for i, n in enumerate(e)
                for x in [j for j, c in enumerate(cells) if c == i][:n]
            )
            for other, sets in literal.items():
                assert sum((f((mask & s).bit_count()) for s in sets), Q(0)) / len(
                    sets
                ) == old.orbit_kernel(d, e, other)
        improved[d] = cap
        print("new conditioner", d, "a", a, "b", b, "lower", lower)
    totals = []
    for d, w in previous.CERTIFICATES:
        if len(d) != 8:
            continue
        outsiders = sum(c * old.prod(comb(n, k) for n, k in zip(d, a)) for a, c in w) // 10000
        if d == previous.THREE[0]:
            outsiders = min(outsiders, 41)
        outsiders = min(outsiders, improved.get(d, outsiders))
        edges = sum(
            sum(d[m] for m in range(8) if m >> i & 1 and m >> j & 1) == 3
            for i, j in combinations(range(3), 2)
        )
        totals.append(outsiders + 27 - min(edges, 2))
    assert max(totals) == 67
    assert max(67, 58 + 9, 49 + 18, 50 + 17, max(totals), 67, 66, 45, 19) == 67
    print("all rich sectors <=67; thirteen triple totals", totals)


def seven_core_boundary():
    """A characteristic-uniform obstruction to replacing seven by six locally."""
    from probe_sixteen_cubic_triangle import ZERO, ONE, ROOTS, sub, norm
    from probe_sixteen_cubic_extra import scale
    from probe_sixteen_cubic_double_extra import interpolate_eight
    from sympy import Symbol, resultant

    sites = (0, 1, 2, 3, 4, 9, 10, 11)
    word = [ZERO] * 16
    word[9] = scale(-1, ROOTS[5])
    word[10] = sub(ROOTS[1], ROOTS[4])
    word[11] = ONE
    full, differences = set(), set()
    for anchors in combinations(sites, 4):
        values = interpolate_eight(word, anchors)
        hits = tuple(j for j in sites if values[j] == scale(8, word[j]))
        full.add(hits)
        for j in sites:
            diff = sub(values[j], scale(8, word[j]))
            if diff != ZERO:
                differences.add(diff)
    five = {s for s in full if len(s) == 5}
    assert max(map(len, full)) == 5 and len(five) == 7
    assert five == {
        (0, 1, 2, 3, 4),
        (0, 1, 4, 10, 11),
        (0, 2, 3, 10, 11),
        (0, 2, 4, 9, 11),
        (0, 3, 4, 9, 10),
        (1, 2, 3, 9, 11),
        (1, 2, 4, 9, 10),
    }
    x = Symbol("x")
    norms = set()
    for diff in differences:
        n = norm(diff)
        assert n == abs(int(resultant(sum(c * x**i for i, c in enumerate(diff)), x**8 + 1, x)))
        assert n > 0 and n & (n - 1) == 0
        norms.add(n)
    assert max(norms) == 2**32
    print("sharp local boundary: seven full five-cores, no six-core, every odd characteristic")


def main():
    previous.main()
    profiles = core_profiles()
    joint_certificate(profiles)
    joint_certificate(profiles, reverse=True)
    global_accounting()
    seven_core_boundary()
    print("PASS: written M8<=67, same char0 or p^b>2^160 guard; global assembly outside Lean")


if __name__ == "__main__":
    main()
