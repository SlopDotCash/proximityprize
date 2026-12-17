#!/usr/bin/env python3
"""Uniform list ceiling at combined dimension at most 133.

See combined-133-ceiling.md for the geometry. Each call to a previous probe
uses its counting function, with no assumption that its old cutoff applies.
"""

import argparse
from functools import cache
from math import comb
from unittest.mock import patch

import probe_cubic_locator_quotient as cubic
import probe_pp26_distinctfields as fields
import probe_pp26_dual_support as dual
import probe_pp26_sandwich as cut
import probe_pp26_secantgain as sec

CEILING = 150469827954098399851709981857327777419
LOW = 140457559935390841199589537827082032850
BUDGET = 154095187621958656428822154526901524485


@cache
def best(s, j, p, remaining, largest):
    """Maximum triangular loss at step p of the nonincreasing class sizes."""
    if remaining <= 0 or largest <= 0:
        return 0
    if p + j >= 9:
        copies, last = divmod(remaining, largest)
        return copies * dual.tri(largest) + dual.tri(last)
    limit = min(largest, remaining - dual.mu(p + j))
    return max(
        (dual.tri(x) + best(s, j, p + 1, remaining - x, x) for x in range(1, limit + 1)),
        default=0,
    )


def loss(s, largest, j):
    return best(s, j, 1, s, largest)


@cache
def independent(s, j, remaining, largest, p):
    """Literal recursion, including the unrestricted tail."""
    return max(
        (
            x * (x + 1) // 2 + independent(s, j, remaining - x, x, p + 1)
            for x in range(1, min(remaining, largest) + 1)
            if 3 * (remaining - x) >= 9 - j - p
        ),
        default=0,
    )


def check_loss():
    checks = 0
    for s in range(61, 73):
        for j in range(5):
            for u in range(0, s + 1):
                actual = loss(s, u, j)
                assert actual == independent(s, j, s, u, 1)
                assert actual <= dual.loss(s, u, j)
                if j:
                    assert actual >= loss(s, u, j - 1)
                if u:
                    assert actual >= loss(s, u - 1, j)
                checks += 1
        independent.cache_clear()
        best.cache_clear()
    print("two partition procedures", checks)


def low_and_outer():
    assert comb(130, 65) < LOW
    for total in (131, 132):
        for r in range(1, total):
            if comb(total, r) <= LOW:
                continue
            s = total - r
            assert max(sec.D // (r - 1), sec.E // s) < sec.G
            assert (
                max(comb(total + 4, r) // (r + 1), comb(total + 4, s) // (s + 1), cut.cap(r, s + 1))
                <= LOW
            )
    rows = []
    for r in range(1, 133):
        s = 133 - r
        if r < 57 or r > 76:
            rows.append((comb(133, r), r))
            continue
        assert max(sec.D // (r - 1), sec.E // s) < sec.G
        if r < 60 or r > 72:
            rows.append(
                (max(comb(137, r) // (r + 1), comb(137, s) // (s + 1), cut.cap(r, s + 1)), r)
            )
    assert max(rows) == (147791243809522453666053950464681636800, 73)
    print("outer", max(rows))


def restrict():
    rows = []
    for r in range(60, 73):
        s = 133 - r
        assert sec.A // sec.G == 43
        assert sec.E < (s // 2) * min(sec.A, 2 * sec.G)
        assert comb(135, r) // (r + 1 - 43) < CEILING
        for a in range(r // 3 + 1):
            h = (r + a) // 2 + 2
            slots = cubic.slots(r, h)
            assert slots > 0
            for x in range(1, h):
                width = min(x, h - x)
                q, rem = divmod(r - x, width)
                ordered = r * r - x * x - q * width * width - rem * rem
                assert 1 + r + ordered // 2 + ordered * (r - h) // 6 >= slots
            rows.append(((a + 1) * comb(136 - a, s) // (s + 1) + comb(144, r) // slots, r, a))
    assert max(rows)[0] == 143242989881147941275604432941714252694
    print("cubic", max(rows))
    assert comb(137, 73) // 74 < CEILING
    assert sec.graded(60, 4, 10, 74) == sec.path(60, 4, 10, 74) < CEILING
    assert 73 * 2**107 + LOW < CEILING
    assert 2 * 73 * 2121**73 < (CEILING - LOW) * 1024**72
    rows = []
    for r in range(61, 73):
        assert comb(130, r) + 73 * comb(73, 2) < CEILING
        rows.append((fields.path(r, 134 - r), r))
    assert max(rows) == (149321369887915407299655464012044066185, 67)
    print("different fields", max(rows))


def small_k():
    # Retain the original, more permissive bound for k<=3.
    rows = []
    for r in range(61, 73):
        s = 133 - r
        assert comb(136, s) // (s + 1) < CEILING
        assert comb(142, s) // comb(s + 2, 2) < CEILING
        for w in range(9, r - 49):
            for lo, hi in [(2, 2), (3, 6), (7, 12), (13, r // 2)]:
                rows.append(dual.cell(r, 3, w, lo, hi))
    assert max(rows)[0] == 108982728866675380672102408485111675691
    print("message defect at most three", max(rows))
    dual.baseline.cache_clear()
    try:
        with patch.object(dual, "loss", loss):
            for r in (65, 66, 67):
                rows = []
                for w in range(9, 11 if r == 65 else r - 49):
                    for lo, hi in [(2, 2), (3, 6), (7, 12), (13, r // 2)]:
                        rows.append(dual.cell(r, 4, w, lo, hi))
                print("all prefixes", max(rows))
                assert max(rows)[0] < CEILING
    finally:
        dual.baseline.cache_clear()


def secants():
    assert sec.E // (sec.G // 2) == 83 and sec.G % 2 == 0
    assert [sec.E // ((sec.G // 2) * p) + 1 for p in (5, 6)] == [17, 14]
    for k in range(4, 7):
        assert 2 * (2 * k + 1) <= 62 and k + 1 <= 9
    for P, Q, J in [(6, 10, 17), (6, 12, 17), (7, 10, 14), (8, 10, 0)]:
        rows = []
        for r in range(61, 73):
            if P == 6 and (r in (66, 67) or (r == 65) != (Q == 12)):
                continue
            m = 134 - r
            value = sec.path(r, P, Q, J or m)
            assert value == sec.graded(r, P, Q, J or m)
            rows.append((value, r))
        print("secant", P, Q, J or "unbounded", max(rows))
        assert max(rows)[0] <= CEILING
    assert sec.path(66, 7, 10, 14) == CEILING
    assert BUDGET - CEILING == 3625359667860256577112172669573747066
    print("ceiling", CEILING, "reserve", BUDGET - CEILING)


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run without -O or -OO to retain the integer checks.")
    check_loss()
    low_and_outer()
    restrict()
    small_k()
    secants()
