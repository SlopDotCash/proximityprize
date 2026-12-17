#!/usr/bin/env python3
"""Sample, collinearity, and seven-point incidence tests for the half-rate bound."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: probe_septic_all.py")

# SPDX-License-Identifier: MIT OR Apache-2.0
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations
from math import comb

S = 2**26
G = 2048
POINTS = 127
TRIPLES = [t for t in range(POINTS) if t.bit_count() == 3]


def sample_ratio():
    """Lower-bound e_r(y^2) on the one-variable slices from the minimum argument."""
    assert 16*G*1000 <= S
    assert 4 * 13000 * 800 < S
    ratios = []
    for r in range(1, 9):
        mass = r + F(1499, 1000)
        minimum = F(1)  # r or more saturated coordinates
        for u in range(r):
            # u ones, h equal coordinates, and a single remaining coordinate.
            h = 15 - u
            for j in range(64):
                x = F(j, 64)
                y = (mass - u - F(j+1, 64)) / h
                assert y >= 0
                bound = sum(comb(u, a) * comb(h, r-a-b) * x**(2*b) * y**(2*(r-a-b))
                            for a in range(u+1) for b in (0, 1) if 0 <= r-a-b <= h)
                minimum = min(minimum, bound)
        ratio = comb(16, r) / minimum
        assert ratio <= 13000
        ratios.append(round(float(ratio), 3))  # Display only
    print("Sample ratio bounds", ratios)


def collinear():
    for count in range(6, 41):
        # For count=40 this argument does not need collinearity.
        penalty = F(16*G*comb(count, 2), S)
        for d in range(8):
            a = 8 - d
            limit = 16 - a - (F(31, 2) + a) / (count - 1)
            assert limit >= d
            assert limit + 7 - d <= 15 - F(33, 2*(count-1))
        length = 15 if count == 40 else max(12, 15 - F(33, 2*(count-1)))
        extra = [1, 4, 6, 16]
        lo = min(int(length), 14)
        bonus = (lo+1-length)*extra[lo-12] + (length-lo)*extra[lo-11]
        assert F(48*count, 100) > bonus + penalty
    print("Covered-site inequalities for 6 through 40 words")


def six_on_a_line():
    survivors = []
    for a in range(8):
        for omissions in range(6*a, 8+a):
            required = F(6*246, 100) - 6*a + omissions
            for sizes in combinations_with_replacement(range(1, 7), 6):
                cost = sum(comb(u, 2) for u in sizes)
                if cost > 5*(omissions - 6*a):
                    continue
                top = sum(sizes[1:]) + F(54, 100)*sizes[0]
                if top < required:
                    continue
                assert cost == 5*(omissions - 6*a)
                assert sizes[0] >= 2 and top - required <= F(32, 100)
                assert F(246-32, 100) > 2
                assert sum(sizes) < 6*(3-a) + omissions
                survivors.append((a, omissions, sizes))
    assert survivors == [(0, 7, (2, 4, 4, 4, 4, 5))]
    print("Six on a line before checking omissions", survivors)


def geometries():
    """Every simple rank-three incidence system on seven points, modulo relabeling."""
    tables = [tuple(sum(1 << p[i] for i in range(7) if t >> i & 1)
                    for t in range(128)) for p in permutations(range(7))]
    eligible = [m for m in range(POINTS) if 3 <= m.bit_count() <= 5]
    seen = set()

    def extend(lines):
        yield lines
        # Two distinct maximal lines share at most one point.
        for line in eligible:
            if any((line & t).bit_count() >= 2 for t in lines):
                continue
            new = (*lines, line)
            key = min(tuple(sorted(table[t] for t in new)) for table in tables)
            if key not in seen:
                seen.add(key)
                yield from extend(key)

    yield from extend(())


def exceptional_sites(lines, bases):
    """Enumerate disjoint sets of affected bases, including the empty collection."""
    def on_line(m):
        return m.bit_count() <= 2 or any(m & t == m for t in lines)

    blocks = [m for m in range(POINTS) if m.bit_count() >= 2 and on_line(m)]
    bad = [(m, 0) for m in blocks if not on_line(POINTS ^ m)]
    bad.extend((a, b) for a, b in combinations(blocks, 2) if not a & b
               and on_line(POINTS ^ a) and on_line(POINTS ^ b))
    affected = [sum(1 << j for j, t in enumerate(bases)
                    if (a & t).bit_count() >= 2 or (b & t).bit_count() >= 2
                    or (not b and not t & a)) for a, b in bad]
    assert all(affected)

    def extend(start, used, sites):
        yield sites
        for j in range(start, len(bad)):
            if not used & affected[j]:
                yield from extend(j+1, used | affected[j], (*sites, bad[j]))

    yield from extend(0, 0, ())


def equations(bases, bad):
    """Find offsets q_i - q_0 forced by equal sums on bases."""
    w = {t: sum(max(1, (t & a).bit_count(), (t & b).bit_count()) for a, b in bad)
         for t in bases}
    diff = [0]
    for i in range(1, 7):
        choices = {w[t] - w[t ^ 1 ^ (1 << i)] for t in bases if t & 1 and not t >> i & 1
                   and t ^ 1 ^ (1 << i) in w}
        assert choices  # common extension by two points
        if len(choices) > 1:
            return None
        diff.append(choices.pop())
    const = {w[t] + sum(diff[i] for i in range(7) if t >> i & 1) for t in bases}
    return (diff, const.pop()) if len(const) == 1 else None


def too_many_memberships(line, q, bad, d):
    size = line.bit_count()
    if size < 4:
        return False
    total = sum(q[i] for i in range(7) if line >> i & 1)
    for a, b in bad:
        taken = max((line & a).bit_count(), (line & b).bit_count())
        if taken >= size-1:
            total += taken
    if size == 5:
        return 3*total > 20*d
    assert size == 4
    return total >= 4*(d+3)


def seven():
    exceptions = 16 * comb(7, 2) * G
    assert exceptions*1000 < 11*S
    assert 56*S + 200*exceptions < 59*S
    assert 4 * 1048*S > 100 * (40*S + 3*exceptions)
    assert 3 * 1048*S > 100 * (31*S + 2*exceptions)
    assert 7 * (1048-1046) * S >= 100 * 6 * exceptions
    counts = Counter()
    passed = set()
    for lines in geometries():
        counts["geometries"] += 1
        bases = [t for t in TRIPLES if all(t & u != t for u in lines)]
        for bad in exceptional_sites(lines, bases):
            counts["site patterns"] += 1
            system = equations(bases, bad)
            if not system:
                continue
            counts["consistent offsets"] += 1
            diff, const = system
            for d in range(8):
                for blanks in range(17-len(bad)):
                    base, rem = divmod(16-blanks+2*d-const, 3)
                    q = [base + a for a in diff]
                    if rem or min(q) < 0 or max(q) > 16 - blanks - len(bad):
                        continue
                    raw = sum(q) + blanks + sum(max(a.bit_count(), b.bit_count()) for a, b in bad)
                    if 100*(raw+6*(8-d)) < 7*1046:
                        continue
                    if any(too_many_memberships(t, q, bad, d) for t in lines):
                        continue
                    assert not bad and all(t.bit_count() <= 3 for t in lines)
                    assert len(set(q)) == 1
                    errors = 16 - blanks - q[0]
                    if 7*errors > 3*(16-blanks):
                        continue
                    assert errors == 6 and blanks + d == 7
                    counts["locator cases"] += 1
                    passed.add((d, blanks))
    assert counts == {"geometries": 22, "site patterns": 617,
                      "consistent offsets": 34, "locator cases": 42}
    assert passed == {(5, 2), (6, 1), (7, 0)}
    print("Seven-point checks", dict(counts))
    print("Remaining (degree, blank sites)", sorted(passed))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O")
    sample_ratio()
    collinear()
    six_on_a_line()
    seven()
