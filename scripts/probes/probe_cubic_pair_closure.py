#!/usr/bin/env python3
"""Exact finite checks for cubic-pair-closure.md.

The search is purely combinatorial. A row is a bit mask of sites. It
represents a full support, so common pairs force closure under a joint
line. No finite-field restriction or solver is used here.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def masks(n, k):
    for subset in combinations(range(n), k):
        yield sum(1 << i for i in subset)


def closed(a, b, c):
    """Three rows sharing two sites have the same pairwise intersections."""
    common = a & b & c
    return common.bit_count() < 2 or (a & b) == (a & c) == (b & c)


def compatible(a, b, earlier):
    if (a & b).bit_count() > 3:
        return False
    return all(closed(a, b, c) for c in earlier)


def extend(fixed, choices, target):
    """List completions when only fixed rows can share a four-line."""
    assert all(closed(a, b, c) for a, b, c in combinations(fixed, 3))
    rows = [a for a in choices if all((a & b).bit_count() <= 3 for b in fixed)
            and all(closed(a, b, c) for b, c in combinations(fixed, 2))]
    # Each new row has all its two-fixed-row tests. Precompute the
    # one-fixed-row tests. Recursion checks triples among the new rows.
    edges = [sum(1 << j for j, b in enumerate(rows[:i]) if compatible(a, b, fixed))
             for i, a in enumerate(rows)]

    def visit(taken, available):
        need = target-len(taken)
        if not need:
            yield fixed + taken
            return
        while available.bit_count() >= need:
            i = available.bit_length()-1
            available ^= 1 << i
            more = edges[i] & available
            if more.bit_count() < need-1:
                continue
            good = 0
            while more:
                j = more.bit_length()-1
                more ^= 1 << j
                if all(closed(rows[i], rows[j], a) for a in taken):
                    good |= 1 << j
            if good.bit_count() >= need-1:
                yield from visit(taken+[rows[i]], good)

    yield from visit([], (1 << len(rows))-1)


def histograms():
    """At a seven-use site, split the other 13 into doubles and singles."""
    for d in range(7):
        for doubles in combinations_with_replacement((1, 2, 3), d):
            for singles in combinations_with_replacement(range(4), 13-2*d):
                excess = 2*sum(doubles)+sum(singles)-35
                if not 0 <= excess <= 2 or sum(doubles) > 14+excess:
                    continue
                if sum(comb(r, 2) for r in doubles+singles) > 21:
                    continue
                yield doubles, singles


def place(doubles, singles):
    """Assign each class to its users among seven rows."""
    types = sorted([(r, 2) for r in doubles]+[(r, 1) for r in singles], reverse=True)
    subsets = [list(masks(7, r)) for r in range(4)]

    def rec(placed, totals, first):
        j = len(placed)
        if j == len(types):
            if min(totals) >= 5:
                yield tuple(sorted(placed))
            return
        r, weight = types[j]
        left = sum(s*w for s, w in types[j+1:])
        for idx, users in enumerate(subsets[r]):
            if idx < first or any((users & prev).bit_count() >= 2 for _, prev in placed):
                continue
            scores = [v+weight*((users >> i) & 1) for i, v in enumerate(totals)]
            if sum(max(0, 5-v) for v in scores) <= left:
                same = j+1 < len(types) and types[j] == types[j+1]
                yield from rec(placed+[(weight, users)], scores, idx if same else 0)
            if not j:
                break  # choose the first class by permuting the seven rows

    yield from rec([], [0]*7, 0)


def stars():
    # Remove exact duplicates under relabeling the seven users. The
    # weights distinguish the one-site and two-site classes.
    seen = set()
    hist = list(histograms())
    assert len(hist) == 15
    for doubles, singles in hist:
        for star in place(doubles, singles):
            if star in seen:
                continue
            for perm in permutations(range(7)):
                seen.add(tuple(sorted((w, sum(1 << perm[i] for i in range(7) if m >> i & 1))
                                      for w, m in star)))
            fixed = [1]*7
            double_masks = []
            start = 1
            for weight, users in star:
                if weight == 2:
                    double_masks.append(3 << start)
                for i in range(7):
                    if users >> i & 1:
                        fixed[i] |= ((1 << weight)-1) << start
                start += weight
            assert start == 14
            yield fixed, double_masks


# The conditions are invariant under complementing a 7-site marking.
# Take the half containing site 0 and index by the tested six-set.
MARKS = tuple(1+2*m for m in masks(13, 6))
COLORINGS = {}


def balanced(rows):
    """Can seven marks hit each row exactly three times?"""
    options = (1 << len(MARKS))-1
    for row in rows:
        if row not in COLORINGS:
            COLORINGS[row] = sum(1 << i for i, marks in enumerate(MARKS)
                                 if (marks & row).bit_count() == 3)
        options &= COLORINGS[row]
        if not options:
            return False
    return True


def no_four():
    counts = Counter()
    for fixed, doubles in stars():
        excess = sum(r.bit_count()-6 for r in fixed)
        counts[excess] += 1
        # All further rows avoid the center. Allow the entire remaining
        # excess for each one independently.
        choices = [2*m for k in range(6, 9-excess) for m in masks(13, k)
                   if all((2*m & pair) != pair for pair in doubles)]
        assert next(extend(fixed, choices, 9), None) is None
        if not excess:
            for rows in extend(fixed, (r for r in choices if r.bit_count() == 6), 8):
                lines = {a & b for a, b in combinations(rows, 2) if (a & b).bit_count() == 3}
                assert len(lines) == 16
                assert all(sum((a & line) == line for a in rows) == 3 for line in lines)
                assert not balanced(rows)
                counts['short'] += 1
    print('No four-line, seven-use stars by excess and 15-row completions', counts)
    assert counts == {0: 5, 1: 2, 2: 2, 'short': 264}


def one_four():
    # B = 0..3, T = 4..6. Three T users have disjoint triples off T.
    b = 15
    t = 112
    choices = [r for r in masks(14, 6) if (r & b).bit_count() <= 1 and (r & t).bit_count() <= 1]
    counts = Counter()
    for n in (2, 3):
        # n is the number of T users meeting B.
        users = [t+1+(3 << 7), t+2+(3 << 9), t+((7 << 11) if n == 2 else 4+(3 << 11))]
        for partners in combinations(range(7, 14), 3):
            first, *others = sorted(set(range(7, 14))-set(partners))
            for second in others:
                pairs = [(4+i, j) for i, j in enumerate(partners)]
                pairs += [(first, second), tuple(i for i in others if i != second)]
                fixed = users + [b+(1 << i)+(1 << j) for i, j in pairs]
                counts['seeds'] += 1
                for rows in extend(fixed, choices, 7):
                    assert sum((r & b).bit_count() for r in rows) == 5*4+8
                    assert not balanced(rows)
                    counts[n] += 1
    print('One four-line, matchings and completions by number of T users meeting B', counts)
    assert counts == {'seeds': 210, 2: 588}


def global_counts():
    assert 120*15//28 == 64 and 15*15//7 == 32 and 16*32 == 64*8
    assert 120*15-64*28 == 8
    assert (120-8)*16*3 > 64*8*10
    possible = []
    for d in range(4):
        for shared in range(11):
            if 138-2*d <= 120+d+shared:
                possible.append((d, shared))
    assert possible == [(3, 9), (3, 10)]

    # Marked pair inside a rich head, by first and second four-lines.
    assert 3*comb(9, 2)//comb(5, 2) == 10
    for marks, price in [(0, 5), (1, 3)]:
        assert price+3*comb(5+marks, 2)//6 <= 10
        for marks2, price2 in [(0, 5), (1, 3)]:
            assert price+price2+(3 if 1+marks+marks2 >= 3 else 0) <= 10

    assert 9+36*15//10 == 63
    assert 36*2 > 11*6
    assert 12*7 < 15*6 and 18+max(3*14, 3*15-2) <= 61
    assert 18+(6*15+2*20)//3 <= 61
    # Two heads with t=2 or 3. Price literal eligible eight-subsets.
    for t in (2, 3):
        a, b = set(range(7)), set(range(7-t, 14-t))
        exterior = set(range(16))-(a | b)
        for row in map(set, combinations(range(16), 8)):
            if max(len(row & a), len(row & b)) <= 3:
                x, y, z = len(row & (a-b)), len(row & (b-a)), len(row & exterior)
                assert 8*x*y+9*(x+y)*z+20*comb(z, 2) >= 200
        budget = 14*(8*(7-t)**2 + 18*(7-t)*(2+t)) + 300*comb(2+t, 2)
        assert budget//200 + (10 if t == 2 else 11) <= 61

    # Last three-head stencil. Partition the 9 singleton sites in threes.
    heads = [{0, 1, 2, 9, 10, 11, 12}, {3, 4, 5, 9, 10, 13, 14},
             {6, 7, 8, 11, 12, 13, 14}]
    for row in map(set, combinations(range(16), 8)):
        if max(len(row & h) for h in heads) <= 3:
            z = int(15 in row)
            sizes = [len(row & set(range(i, i+3))) for i in (0, 3, 6)]
            assert sum(sizes) >= 7-2*z
            assert sum(comb(v, 2) for v in sizes) >= 5-3*z
    assert max(s+(9*10-2*s)//5 for s in range(9*14//5+1)) == 33
    print('Weak and rich upper bounds 63, 62')


if __name__ == '__main__':
    no_four()
    one_four()
    global_counts()
