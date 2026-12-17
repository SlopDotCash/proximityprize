#!/usr/bin/env python3
"""Test all profiles on 159 quotient sites by two symmetric tensor bounds.

Exact integers only. The exceptional rank loss is proved separately in
dual-shift-growth.md. This verifier runs with and without it.
"""

import argparse
from functools import cache
from itertools import accumulate
from math import comb

B = 154095187621958656428822154526901524485
SPECIAL = (1,) * 7 + (3, 3)
MAX_POWER = 8


@cache
def partitions(n, low=1):
    """Sorted positive parts of n, without leading zeroes."""
    if not n:
        return ((),)
    return tuple((j,) + rem for j in range(low, n + 1) for rem in partitions(n - j, j))


def gain(p):
    return sum(min(v, 3) for v in p)


@cache
def forward(r, p, w, v):
    """All positive message degrees use the relation weights.
    At degree zero use the true ambient dimension of the shifted locators.
    """
    s = 134 - r
    b = r - len(p)
    m = s + w + 3
    a = [comb(b + j, b) for j in range(m + 1)]
    for e in p:
        for j in range(1 + e, m + 1):
            a[j] += a[j - e - 1]
    return (a[m] - comb(b + m, b) + comb(b + s + 3 + v, b)) // comb(b + 3, 3)


def first_pass():
    """The preceding table gives k>=7, w>=13 and k+w<=22."""
    cases = set()
    candidates = 0
    pairs = 0
    for r in range(55, 80):
        s = 134 - r
        for k in range(7, 10):
            for w in range(13, 23 - k):
                for p in partitions(k):
                    for v in partitions(w):
                        pairs += 1
                        if comb(140 + gain(p), s) <= B * comb(s + 3, 3):
                            continue
                        if comb(137 + gain(v), r) <= B * comb(r + 3, 3):
                            continue
                        if forward(r, p, w, gain(v)) <= B:
                            continue
                        candidates += 1
                        cases.add((r, k, v))
    print(
        "pairs",
        pairs,
        "after forward",
        candidates,
        "distinct reverse tests",
        len(cases),
    )
    return sorted(cases)


@cache
def children(p, sharpen):
    """Possible excess degrees of a space after one more generic cut."""
    if len(p) == 1:
        return ()
    if p[0] == 0:
        return (p[1:],)
    bounds = list(accumulate(p[1:]))
    return tuple(
        q
        for q in partitions(sum(p))
        if len(q) + 1 == len(p)
        and all(x >= y for x, y in zip(accumulate(q), bounds))
        and not (sharpen and p == SPECIAL and q.count(1) > 5)
    )


@cache
def distributions(p):
    """Count multisets by cardinality and total degree, including repetitions."""
    if not p:
        return ({0: 1},) + tuple({} for _ in range(MAX_POWER))
    smaller = distributions(p[1:])
    out = [smaller[0]]
    shift = p[0] + 1
    for power in range(1, MAX_POWER + 1):
        row = smaller[power].copy()
        for weight, count in out[-1].items():
            row[weight + shift] = row.get(weight + shift, 0) + count
        out.append(row)
    return tuple(out)


@cache
def contribution(r, k, p):
    """Contribution for j polynomial slots and s-j free multiplier slots."""
    s = 134 - r
    j = s + 1 - len(p)
    m = r + k + 2
    assert 1 <= j <= s
    return tuple(
        comb(s - j + 3, 3)
        * sum(n * comb(m + j - weight, j) for weight, n in row.items() if weight <= m)
        for row in distributions(p)[1:]
    )


@cache
def worst_chain(r, k, p, sharpen):
    """Maximize the sum along a chain separately for each locator power."""
    a = contribution(r, k, p)
    if len(p) == 1:
        return a
    rest = children(p, sharpen)
    assert rest
    tails = [worst_chain(r, k, q, sharpen) for q in rest]
    return tuple(cost + max(options) for cost, options in zip(a, zip(*tails)))


def reverse(r, k, p, sharpen):
    s = 134 - r
    # The special transition can be used only where the accompanying proof applies.
    use = sharpen and (r, k, p) == (70, 9, SPECIAL)
    total = worst_chain(r, k, (0,) * (s - len(p)) + p, use)
    return min(
        (item // comb(s + 3, 3) + comb(s + b, b), b) for b, item in enumerate(total, 1)
    )


def direct(p, length):
    """Brute force monomial weights, independent of the recurrence."""
    from itertools import combinations_with_replacement
    from collections import Counter

    return Counter(
        sum(v + 1 for v in seq) for seq in combinations_with_replacement(p, length)
    )


def controls():
    assert comb(140, 70) < B * comb(72, 2)
    assert 21 * 4 > 77
    assert 65 + 10 == 75 and 65 + 2 + 7 + 2 * 2 == 78
    assert 65 + 65 - 75 == 55 and 68 + 65 - 78 == 55
    assert 65 - 3 == 7 + 55
    checked = 0
    for w in range(1, 10):
        for p in partitions(w):
            for z in range(3):
                v = (0,) * z + p
                for length in range(5):
                    assert distributions(v)[length] == direct(v, length)
                    checked += 1
            for q in partitions(w):
                if len(p) != len(q) + 1:
                    continue
                nullity_ok = all(
                    sum(max(j - e, 0) for e in q) <= sum(max(j - e, 0) for e in p[1:])
                    for j in range(w + 1)
                )
                assert (q in children(p, False)) == nullity_ok
    print("direct multiset checks", checked)


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    controls()
    cases = first_pass()
    assert {r for r, _, _ in cases} == {64, 67, 68, 69, 70, 71}
    raw = {case: reverse(*case, False) for case in cases}
    survivors = [case for case, (cap, _) in raw.items() if cap > B]
    assert survivors == [(70, 9, SPECIAL)]
    print("without the extra loss", survivors, raw[survivors[0]])
    sharp = {case: reverse(*case, True) for case in cases}
    assert all(cap <= B for cap, _ in sharp.values())
    for r in sorted({r for r, _, _ in cases}):
        row = [(sharp[c], c) for c in cases if c[0] == r]
        print("r", r, "profiles", len(row), "maximum", max(row))
    print("exceptional profile", sharp[survivors[0]])
    print("minimum margin", B - max(cap for cap, _ in sharp.values()))


if __name__ == "__main__":
    main()
