#!/usr/bin/env python3
"""Check the 24 exceptional incidence patterns in six_exact.cpp.

A column is a site. Its six bits indicate the marked cubics using it.
Permuting equally labelled sites leaves the next extension unchanged.
Only Python's standard library is used.
"""
# SPDX-License-Identifier: MIT OR Apache-2.0

from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
from sys import argv
import re


def extensions(groups, remaining=6, picked=0):
    """Choose a number of sites from each current membership class."""
    if remaining == 0:
        yield picked
        return
    if not groups or sum(g.bit_count() for g in groups) < remaining:
        return
    block = groups[-1]
    for take in range(min(remaining, block.bit_count()) + 1):
        yield from extensions(groups[:-1], remaining - take, picked)
        picked |= block & -block
        block &= block - 1


def columns(supports):
    return tuple(sorted(sum(1 << j for j, mask in enumerate(supports) if mask >> i & 1)
                        for i in range(13)))


def no_eleven(supports):
    return all((a | b | c).bit_count() != 11 for a, b, c in combinations(supports, 3))


def census():
    result = set()
    sizes = Counter()

    def visit(sets, groups):
        sizes[len(sets)] += 1
        if len(sets) == 6:
            result.add(columns(sets))
            return
        pairs = tuple(a | b for a, b in combinations(sets, 2))
        for mask in extensions(groups):
            if any((a & mask).bit_count() > 3 for a in sets):
                continue
            if any((ab | mask).bit_count() == 11 for ab in pairs):
                continue
            parts = tuple(v for g in groups for v in (g & mask, g & ~mask) if v)
            visit((*sets, mask), parts)

    visit((), (8191,))
    profile = [sizes[i] for i in range(7)]
    assert profile == [1, 1, 4, 47, 865, 6046, 7910]
    assert len(result) == 7910
    print("Representatives before permuting the six labels", profile)
    return result


def verify():
    text = Path(__file__).with_name("six_exact.cpp").read_text(encoding="utf-8")
    body = text.split("constexpr Six examples[]", 1)[1].split("};", 1)[0]
    data = [tuple(map(int, row.split(","))) for row in re.findall(r"\{([\s\d,]+)\}", body)]
    assert len(data) == 24
    covered = set()
    counts = Counter()
    for row in data:
        assert len(row) == 6 and all(0 < x < 8192 and x.bit_count() == 6 for x in row)
        assert all((a & b).bit_count() <= 3 for a, b in combinations(row, 2))
        assert no_eleven(row)
        a, b, c = row[:3]
        assert (a & b).bit_count() == 3
        base = a | b | c
        assert base.bit_count() in (9, 10)
        later = [v & ~base for v in row[3:]]
        rest = later[0] | later[1] | later[2]
        assert (base | rest).bit_count() in (12, 13)
        assert all(t.bit_count() in (0, 2, 3) for t in later)
        assert all(t or (v & base).bit_count() == 6 for t, v in zip(later, row[3:], strict=True))
        common = rest
        for t in later:
            if t:
                common &= t
        assert common
        orbit = {columns(p) for p in permutations(row)}
        assert not covered.intersection(orbit)
        covered.update(orbit)
        counts[base.bit_count()] += 1
    assert covered == census()
    print("Verified exceptional patterns by size of the initial union", sorted(counts.items()))


def rank_certificate():
    """Bound the norms of complementary minors and the two-row bases."""
    if __package__:
        from .heights import height
    else:
        from heights import height
    from math import gcd
    from functools import lru_cache

    @lru_cache(None)
    def row(key):
        return height(key)

    def cost(s):
        # A cyclic translation multiplies the entries by roots of unity.
        key = min(tuple(sorted((j - i) % 16 for j in s)) for i in s)
        return row(key)

    sites = range(16)
    all_rows = max(map(cost, combinations(sites, 5)))
    assert all_rows == 1597696 and row.cache_info().currsize == 273
    second = max(sorted(map(cost, combinations(s, 5)))[1] for s in combinations(sites, 6))
    assert second == 255748
    assert all(cost(tuple(range(i, i + 5))) == 7556 for i in range(12))
    # Complement of the twelve retained columns. A root difference with
    # exponent gap j has absolute norm 2**gcd(j,16).
    v = sum(gcd(j - i, 16) for i, j in combinations(range(4), 2))
    assert v == 8
    assert 2**v * all_rows**12 < 16**16 * 2**192
    assert 2**v * second**12 < 16**16 * 2**160
    orders = {}
    for p in range(1, 16, 2):
        group = {sign * pow(p, i, 16) % 16 for i in range(8) for sign in (-1, 1)}
        assert all(a * b % 16 in group for a in group for b in group)
        orders[p] = len(group)
    assert list(orders.values()) == [2, 8, 8, 4, 4, 8, 8, 2]
    print("Five-row, two-row and complementary heights", all_rows, second, 2**v)
    print("Reduction multiplicities by residue", orders)


if __name__ == "__main__":
    if not __debug__ or len(argv) != 1:
        raise SystemExit("Run python3 -B six_patterns.py with no extra arguments.")
    rank_certificate()
    verify()
