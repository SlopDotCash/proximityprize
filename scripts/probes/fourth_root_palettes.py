#!/usr/bin/env python3
"""Disjoint fourth-root palettes for the named first-prime eighth-rate list.

See docs/research/proximity-gap/fourth-root-palettes.md. All counts are
recomputed from tree rules. No stored histogram or compiled helper is used.
"""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from hashlib import sha256

import pole_overlap_refinement as prior
from quarter_fibre_reserve import (
    PRIMES,
    children,
    evaluate,
    expansion,
    locator,
    pole_census,
    quotient,
    samples,
)

N = 2**30
H = 2**22
GAIN = 38
K = H // GAIN
CUTOFF = 80


def tau(j):
    return (64 - j) % 256


def subsets(xs):
    for length in range(len(xs) + 1):
        for part in combinations(xs, length):
            yield set(part)


def descend(nodes):
    return {x for j in nodes for x in children(j, 256)}


def costs(nodes, selected):
    """The quartets plus/minus j, plus/minus j+128 lie within each component."""
    c = sum(256 - j not in selected for j in selected)
    C = sum(
        abs((j in selected) + (256 - j in selected) - (128 + j in selected) - (128 - j in selected))
        for j in nodes
        if 0 < j < 64
    )
    return C, c


def split_label(splits):
    return tuple(sorted(j for j in splits if tau(j) not in splits))


def component(a):
    """Classes within an orbit of depth-three nodes, with the choice of
    retracted depth-two nodes left as the mask at the join.
    """
    level3 = {(sgn * a + 64 * i) % 256 for i in range(4) for sgn in (-1, 1)}
    level2 = {(-2 * j) % 256 for j in level3}
    level4 = descend(level3)
    level5 = descend(level4)
    assert list(map(len, (level2, level3, level4, level5))) == [4, 8, 16, 32]
    assert all(tau(j) in level for level in (level3, level4, level5) for j in level)
    assert all(
        (j ^ 128) in level and 256 - j in level
        for level in (level2, level3, level4, level5)
        for j in level
    )
    # On the second side use the mate in the first component as the bit index.
    left = sorted(level2 if a == 8 else {tau(j) for j in level2})
    assert left == [16, 112, 144, 240]
    data = defaultdict(Counter)
    early = level2 | level3 | level4
    for retract in subsets(sorted(level2)):
        mask = sum(1 << left.index(j if a == 8 else tau(j)) for j in retract)
        free3 = level3 - descend(retract)
        for split3 in subsets(sorted(free3)):
            free4 = descend(split3)
            for split4 in subsets(sorted(free4)):
                size = len(split3) + len(split4) - len(retract)
                # The opposite component cannot have fewer than -4 net splits.
                if size > 24:
                    continue
                label = split_label(split3 | split4)
                free5 = descend(split4)
                pairs = [(j, tau(j)) for j in sorted(free5) if j < tau(j) and tau(j) in free5]
                C, c = costs(early, retract | (free3 - split3) | (free4 - split4))
                for k in range(min(len(pairs), (24 - size) // 2) + 1):
                    for picked in combinations(pairs, k):
                        split5 = {j for pair in picked for j in pair}
                        x, y = costs(level5, free5 - split5)
                        # Both children are chosen in the last generation, so its
                        # opposite cost is zero. Its pole cost is twice this count.
                        y += 2 * sum(256 - j not in split5 for j in split5)
                        asym = any((j ^ 128) not in split5 for j in split5)
                        data[label][mask, size + 2 * k, min(C + x, 7), min(c + y, 17), asym] += 1
    grouped = defaultdict(Counter)
    for label, rows in data.items():
        phase = (sum(label) - 32 * len(label)) % 256
        table = tuple(sorted((*key, count) for key, count in rows.items()))
        grouped[phase][table] += 1
    assert len(data) == 75527 and sum(map(len, grouped.values())) == 28064
    print("component", a, "labels", len(data), "tables", sum(map(len, grouped.values())), flush=True)
    return grouped


def index(table, reverse):
    """The two sides must agree on missing parents and sum to 20 net splits."""
    sub = defaultdict(list)
    for mask, sz, c, d, asym, n in table:
        sub[mask, 20 - sz if reverse else sz].append((c, d, asym, n))
    return {key: (sum(x[3] for x in entries), entries) for key, entries in sub.items()}


def join(a, b):
    """Discard a pair only if even its unfiltered mass is below the cutoff."""
    out = Counter()
    for p, u in a.items():
        v = [(index(t, True), m) for t, m in b[(-32 * 20 - p) % 256].items()]
        for t, m in u.items():
            lhs = index(t, False)
            keys = lhs.keys()
            for rhs, f in v:
                both = keys & rhs.keys()
                if sum(lhs[key][0] * rhs[key][0] for key in both) < CUTOFF:
                    continue
                all_count = asym = 0
                for key in both:
                    for c, d, as1, n in lhs[key][1]:
                        for r, s, as2, g in rhs[key][1]:
                            if c + r >= 7 and d + s >= 17:
                                all_count += n * g
                                if as1 or as2:
                                    asym += n * g
                if all_count >= CUTOFF:
                    out[all_count, 0] += m * f
                if asym >= CUTOFF:
                    out[asym, 1] += m * f
    return out


def fourth_roots():
    hist = join(component(8), component(24))
    assert sum(hist.values()) == 113160
    left = K
    mass = [0, 0]
    counts = [0, 0]
    for (n, t), f in sorted(hist.items(), reverse=True):
        k = min(left, f)
        left -= k
        mass[t] += n * k
        counts[t] += k
        if not left:
            break
    assert left == 0 and n == 80 and counts == [71812, 38564] and mass == [8792352, 4467008]
    print("fourth roots", counts, mass, "total", sum(mass), flush=True)
    return sum(mass)


def layer_examples():
    """Four distinct supports with a common fourth-root label, without DP."""
    roots = set(range(8, 256, 16))
    first = {232, 104, 24, 56, 88, 120, 152, 184}
    second = {100, 228, 36, 12, 76, 116, 52, 84}
    assert first <= roots and second <= descend(first)
    bases = (roots - first) | (descend(first) - second)
    for last in ({70, 90, 250, 230}, {90, 198, 230, 122}, {218, 250, 102, 70}, {218, 198, 102, 122}):
        assert last <= descend(second) and not split_label(last)
        assert any((j ^ 128) not in last for j in last)
        support = bases | (descend(second) - last) | descend(last)
        assert costs(range(1, 64), support) == (8, 32)
        assert sum(expansion(j) for j in support) % 256 == 0
        yield support


def controls():
    prior.direct_controls(avoid_both=True)
    common = list(layer_examples())
    inverse = [{256 - j for j in sites} for sites in common]
    opposite, poles = samples(0)
    # These example labels are used to test physical allocations, independently
    # of which opposite and pole classes eventually make the top-K list.
    by = {192: common, 64: inverse, 128: [row[0] for row in opposite], 0: [row[0] for row in poles]}
    sets = [T for batch in by.values() for T in batch]
    assert len(set(map(frozenset, sets))) == len(sets) == 12
    assert all(len(T) == 36 and not set(by) & T for T in sets)
    for p, gen in zip(PRIMES, (3, 37), strict=True):
        n, h, gain = 8192, 32, 3
        gamma = pow(gen, (p - 1) // n, p)
        assert pow(gamma, n // 2, p) == p - 1
        grid = [pow(gamma, i, p) for i in range(n)]
        roots = [pow(x, h, p) for x in grid[:256]]
        i = roots[64]

        def ratio(z):
            return (1 + z) * pow(z * (z + i), -1, p) % p

        for j in range(2, 256, 2):
            if j in (64, 128, 192):
                continue
            assert ratio(roots[j]) * ratio(roots[tau(j)]) % p == p - 1
        zeros = {64 + 256 * j for j in range(16, 32)} | {192 + 256 * j for j in range(17, 32)}
        H0 = locator((grid[j] for j in zeros), p)
        hv = [evaluate(H0, x, p) for x in grid]
        assert {j for j, v in enumerate(hv) if v == 0} == zeros
        R = [1, 1, 1, p - 2] + [0] * 32 + [1]
        receive = []
        for idx in range(n):
            y = roots[idx % 256]
            D = y * (y**3 - 1) % p
            receive.append(hv[idx] * evaluate(R, y, p) * pow(D, -1, p) % p if D else 0)
        words = []
        for anchor, batch in by.items():
            labels = {}
            for T in batch:
                L = locator((roots[j] for j in T), p)
                Q = quotient(R, L, p)
                z = evaluate(Q, roots[anchor], p)
                if z not in labels:
                    for j in range(gain * len(labels), gain * (len(labels) + 1)):
                        idx = anchor + 256 * j
                        assert idx not in zeros
                        receive[idx] = hv[idx] * z % p
                    labels[z] = True
                words.append((T, Q))
            if anchor in (64, 192):
                assert len(labels) == 1
        assert len(set(tuple(q) for _, q in words)) == 12
        for T, Q in words:
            values = [evaluate(Q, y, p) for y in roots]
            hits = {j for j, w in enumerate(receive) if hv[j] * values[j % 256] % p == w}
            assert zeros <= hits and all(j in hits for j in range(n) if j % 256 in T)
            assert len(hits) >= 37 * h - 1 + gain
    print("physical controls, 2 fields, 24 words, 8192 sites, 4 simultaneous fibres", flush=True)


def top(hist, k):
    """Ties of pole patterns have equal full masses and cost exactly k slots."""
    result = 0
    for size, count in sorted(hist.items(), reverse=True):
        used = min(count, k)
        result += size * used
        k -= used
        if not k:
            return result, size
    raise ArithmeticError("not enough labels")


def opposite(hist, marks, low):
    """Within each bin take at least its mean phase-zero, high-pole-cost mass."""
    assert hist and all(hist[w] > 0 and 0 <= low[w] <= marks[w] <= w * hist[w] for w in hist)
    left = K
    mass = 0
    for w in sorted(hist, key=lambda w: (Fraction(marks[w] - low[w], hist[w]), w), reverse=True):
        used = min(hist[w], left)
        mass += -((low[w] - marks[w]) * used // hist[w])
        left -= used
        if not left:
            print("opposite cutoff", w, "using", used, "of", hist[w], "mass", mass, flush=True)
            return mass
    raise ArithmeticError("not enough opposite labels")


def verify():
    fourth = fourth_roots()
    poles = Counter()
    for (cost, e), rows in pole_census(cutoff=0).items():
        if cost <= 16 and e == 0:
            poles.update(rows)
    pole, threshold = top(poles, K)
    assert (pole, threshold) == (228981476, 1074)
    print("pole mass", pole, "cutoff", threshold, flush=True)
    phase, hist, marks, low = next(prior.overlap_census(avoid_both=True))
    assert phase == 0 and sum(low.values()) == 35098438
    fingerprint = sorted((w, hist[w], marks[0][w], low[w]) for w in hist)
    assert sha256(repr(fingerprint).encode()).hexdigest() == (
        "fc9dbd7b5284359bac90889943e042b65dc8a5e08e723753d1bcb380b75eccda"
    )
    alt = opposite(hist, marks[0], low)
    assert alt == 832660206
    total = pole + alt + fourth
    errors = N - (37 * H - 1 + GAIN)
    assert K == 110376 and K * GAIN <= H and 3 * K * GAIN + H - 1 <= 4 * H
    assert total == 1074901042 > N and errors == 918552539
    print("P1 eighth rate, list at least", total, "excess", total - N, "errors", errors, flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--controls", action="store_true", help="quick physical and small-instance checks"
    )
    parser.add_argument("--fourth-only", action="store_true", help="add the two fourth-root counts")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    if args.controls and args.fourth_only:
        parser.error("choose one scope")
    controls()
    if args.fourth_only:
        fourth_roots()
    elif not args.controls:
        verify()
