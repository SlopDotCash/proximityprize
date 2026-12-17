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
                if not 0 <= excess <= 4 or sum(doubles) > 14+excess:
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
    assert len(hist) == 16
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
    stars_by_excess = Counter()
    completions = Counter()
    for fixed, doubles in stars():
        excess = sum(r.bit_count()-6 for r in fixed)
        stars_by_excess[excess] += 1
        # The other rows avoid the center and use at most one per double.
        choices = [2*m for k in range(6, 14-len(doubles)) for m in masks(13, k)
                   if all((2*m & pair) != pair for pair in doubles)]
        if excess <= 2:
            # Even allowing each row the entire remaining excess fails.
            candidates = (r for r in choices if r.bit_count() <= 8-excess)
            assert next(extend(fixed, candidates, 9), None) is None
        for rows in extend(fixed, choices, 8):
            assert max(r.bit_count() for r in rows) <= 7
            long = sum(r.bit_count() == 7 for r in rows)
            lines = {a & b for a, b in combinations(rows, 2) if (a & b).bit_count() == 3}
            assert all(sum((a & line) == line for a in rows) == 3 for line in lines)
            if not long:
                for i in range(14):
                    degree = sum((r >> i) & 1 for r in rows)
                    assert sum((line >> i) & 1 for line in lines) == degree-3
                assert not balanced(rows)
            yield rows
            completions[long, len(lines)] += 1
    print('No four-line, seven-use stars by excess', stars_by_excess)
    print('15-row completions by long rows and three-site lines', completions)
    assert stars_by_excess == {0: 5, 1: 2, 2: 2, 4: 1}
    assert completions == {(0, 16): 264, (4, 22): 24, (8, 28): 16}


def one_four():
    # B = 0..3, T = 4..6. Three T users have disjoint sets off T.
    b = 15
    t = 112
    choices = [r for k in range(6, 10) for r in masks(14, k)
               if (r & b).bit_count() <= 1 and (r & t).bit_count() <= 1]
    counts = Counter()
    # Two T users hit B and two exterior sites. The third has three options.
    for last in (7 << 11, 4+(3 << 11), 4+(7 << 11)):
        users = [t+1+(3 << 7), t+2+(3 << 9), t+last]
        for partners in combinations(range(7, 14), 3):
            first, *others = sorted(set(range(7, 14))-set(partners))
            for second in others:
                pairs = [(4+i, j) for i, j in enumerate(partners)]
                pairs += [(first, second), tuple(i for i in others if i != second)]
                fixed = users + [b+(1 << i)+(1 << j) for i, j in pairs]
                counts['seeds'] += 1
                for rows in extend(fixed, choices, 7):
                    lengths = tuple(sorted(r.bit_count() for r in rows if r.bit_count() > 6))
                    if not lengths:
                        assert not balanced(rows)
                    hits = sum((r & b).bit_count() for r in rows)-20
                    yield rows
                    counts[lengths, hits] += 1
    print('One four-line, matchings and completions by long lengths and B hits', counts)
    assert counts == {'seeds': 315, ((), 8): 588, ((7, 7), 10): 72}


def two_four():
    # B = 0..3, A = 4..7, U = 8..13. Normalize B's fresh pairing.
    b, a = 15, 240
    choices = [r for k in range(6, 9) for r in masks(14, k)
               if (r & b).bit_count() <= 1 and (r & a).bit_count() <= 1]
    first = [b+(1 << (4+i))+(1 << (8+i)) for i in range(4)] + [b+(3 << 12)]
    counts = []
    for pair in ((12, 13), (11, 13), (10, 11)):
        others = sorted(set(range(8, 14))-set(pair))
        second = [a+(1 << i)+(1 << j) for i, j in enumerate(others)]
        second.append(a+sum(1 << i for i in pair))
        count = 0
        for rows in extend(first+second, choices, 5):
            assert all(r.bit_count() == 6 for r in rows)
            yield rows
            count += 1
        counts.append(count)
    print('Two four-lines, completions by the three pairings', counts)
    assert counts == [0, 21, 0]


def three_four():
    # A = 0..3, B = 4..7, C = 8..11; free sites 12,13.
    A, B, C = [tuple(range(4*j, 4*j+4)) for j in range(3)]

    def matches(left, right):
        for perm in permutations(right):
            yield tuple(zip(left, perm))+((12, 13),)
            for j in range(4):
                for u in (12, 13):
                    yield tuple((l, r) for i, (l, r) in enumerate(zip(left, perm))
                                if i != j)+((left[j], u), (perm[j], 25-u))

    def group(block, matching):
        mask = sum(1 << i for i in block)
        return [mask+(1 << i)+(1 << j) for i, j in matching]

    # Normalize A's fresh pairing by naming B,C and the two free sites.
    # In B's fresh pairing name A by the ascending order of its partners.
    first = [tuple(zip(B, C))+((12, 13),),
             tuple(zip(B[:3], C[:3]))+((B[3], 12), (C[3], 13))]
    second = [tuple(zip(A, C))+((12, 13),)]
    for omitted in C:
        for u in (12, 13):
            partners = sorted(set(C)-{omitted})+[u]
            second.append(tuple(zip(A, partners))+((omitted, 25-u),))
    assert len(first)*len(second)*sum(1 for _ in matches(A, B)) == 3888
    for m in first:
        for n in second:
            base = group(A, m)+group(B, n)
            for p in matches(A, B):
                fixed = base+group(C, p)
                if all(closed(*t) for t in combinations(fixed, 3)):
                    yield fixed


def isomorphic(rows, representative):
    """Test an actual bijection of sites, comparing projected row multisets."""
    sites = [1 << i for i in range(14)]
    degrees = {s: sum(bool(s & r) for r in rows) for s in sites}
    counts = Counter(degrees.values())
    order = sorted(sites, key=lambda s: counts[degrees[s]])
    targets = [sorted(sum(1 << j for j in range(i+1) if r & order[j]) for r in rows)
               for i in range(14)]

    def match(left, previous, i):
        if not left:
            return True
        for site in left:
            image = [p | (bool(r & site) << i) for p, r in zip(previous, representative)]
            if sorted(image) == targets[i] and match(left-{site}, image, i+1):
                return True
        return False

    return match(set(sites), [0]*len(rows), 0)


def representatives(configurations):
    buckets = {}
    for rows in configurations:
        # Only use intersection sizes to filter possible matches.
        signature = tuple(sorted(tuple(sorted((a & b).bit_count() for b in rows))
                                 for a in rows))
        bucket = buckets.setdefault(signature, [])
        if not any(isomorphic(rows, rep) for rep in bucket):
            bucket.append(rows)
    return [rep for bucket in buckets.values() for rep in bucket]


def neighbor_masks(rows):
    """Possible supports using the first anchor but missing the second."""
    lines = {a & b for a, b in combinations(rows, 2) if (a & b).bit_count() >= 3}
    choices = [s for s in range(1 << 14) if s.bit_count() >= 7
               and all((s & line).bit_count() < 3 for line in lines)
               and all((s & r).bit_count() <= 5 for r in rows)]

    def edge(s, t):
        pair = s & t
        if pair.bit_count() > 5:
            return False
        if pair.bit_count() < 3:
            return True
        for r in rows:
            common = r & pair
            if common.bit_count() >= 3 and not (common == pair == (r & s) == (r & t)):
                return False
        return True

    adj = [0]*len(choices)
    for i, s in enumerate(choices):
        for j, t in enumerate(choices[:i]):
            if edge(s, t):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def has_clique(adj, size):
    """Greedy coloring of each remaining prefix gives an integer upper bound."""
    def visit(candidates, need):
        if not need:
            return True
        if candidates.bit_count() < need:
            return False
        uncolored = candidates
        order = []
        color = 0
        while uncolored:
            color += 1
            free = uncolored
            while free:
                v = free & -free
                i = v.bit_length()-1
                order.append((i, color))
                uncolored ^= v
                free ^= v
                free &= ~adj[i]
        for i, bound in reversed(order):
            if bound < need:
                return False
            candidates ^= 1 << i
            if visit(candidates & adj[i], need-1):
                return True
        return False

    return visit((1 << len(adj))-1, size)


def extensions():
    for kind, generate, total, orbits in [
            (0, no_four, 304, 9), (1, one_four, 660, 10),
            (2, two_four, 21, 3), (3, three_four, 15, 4)]:
        cases = list(generate())
        assert len(cases) == total
        reps = representatives(cases)
        assert len(reps) == orbits
        marked = 0
        sizes = []
        for rows in reps:
            marks = [m for m in masks(14, 7) if all((m & r).bit_count() <= 3 for r in rows)]
            assert all((a & b).bit_count() != 2 for a, b in combinations(marks, 2))
            marked += bool(marks)
            adj = neighbor_masks(rows)
            sizes.append(len(adj))
            assert not has_clique(adj, 14 if marks or all(r.bit_count() == 6 for r in rows) else 16)
        print('Four-lines, orbits, markable, graph orders', kind, orbits, marked, sorted(sizes))
        assert marked == (0, 2, 3, 3)[kind]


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

    # A full pair on a long support must be shared with another long one,
    # and a six-site intersection of long supports contains no full pair.
    deficit = 120*15-63*28
    assert deficit == 36 and 5*8 > deficit
    for m in range(1, 5):
        assert comb(9, 2)-(m-1)*comb(5, 2) > deficit-8*m
    # A degree-32 site has a unique deficient partner. In a six-core
    # through it, that partner must be inside and at least three full
    # pairs must be shared with other six-cores through this site.
    assert 16*31 < 63*8 and 15*15-32*7 == 1
    for d in range(2):
        for h in range(6-d):
            if 2*(5*10-d-27) <= 8*5+d+h:
                assert d == 1 and h >= 3
    # Outside six-cores, summing the exact local identity over triples
    # gives a count that must be divisible by six.
    total = 32*comb(7, 2)-3*comb(15, 2)
    assert total == 357 and total % comb(4, 2) != 0

    # Alternative proof without six-cores using a linear charge.
    assert 3*16-(12*15-140) == 8
    assert 12*63*28-120*140+8*(120-deficit) == 63*80
    assert (12*14-140) % 3 != 0

    # Unmarked pair capacities before any deletion, or after deleting
    # one four-line with zero or one mark respectively.
    for u, s, m in [(9, 5, 10), (5, 4, 5), (6, 4, 7)]:
        slack = 3*comb(u, 2)-m*comb(s, 2)
        assert 3*(s-2) > u-2 and 0 <= slack < min(2*s, comb(s+2, 2)-comb(s, 2))
        upper = 2*m+2*(slack//s) if s == 5 else m
        assert upper < comb(u, 2)-slack
    assert 5+4 == 3+6 == 3+3+3 == 9

    # Degree bound from full pairs. Without a full partner, each of
    # the other 15 sites occurs at most 14 times with this one.
    assert 15*14//7 == 15+15 == 30
    assert 16*30 == 60*8 and 30*7 == 15*14
    assert 8*14//4 == 2*14 == 15+13 == 28
    assert 9+9*28//5 == 59 and 18+(3*28//2-1) == 59
    assert 12*(11*3//5)//6 == 12 and 2*comb(8, 2)//10 == 5 and 4+4+5 < 14
    assert 18+(6*14+2*20)//3 == 59
    assert 1+3*5+3*28//2 <= 59

    for t in (2, 3):
        a, b = set(range(7)), set(range(7-t, 14-t))
        exterior = set(range(16))-(a | b)
        for row in map(set, combinations(range(16), 8)):
            if max(len(row & a), len(row & b)) <= 3:
                x, y, z = len(row & (a-b)), len(row & (b-a)), len(row & exterior)
                assert (x+z)*(y+z) >= 25
        budget = 14*((7-t)**2+2*(7-t)*(2+t))+30*comb(2+t, 2)+28*(2+t)
        assert budget//25 == 48 and budget//25 + (10 if t == 2 else 11) <= 59

    three_heads()
    print('Pair closure bounds 60 weak before design exclusion and 59 rich')


def three_heads():
    """All thirteen patterns, without using the previous stencil prices."""
    counts = []
    for a, b, c in combinations_with_replacement(range(4), 3):
        for t in range(4-c):
            if a+b+c+2*t > 6:
                continue
            s1, s2, s3 = 7-a-b-t, 7-a-c-t, 7-b-c-t
            ext = 16-s1-s2-s3-a-b-c-t
            cells = (ext, s1, s2, a, s3, b, c, t)
            if min(cells) < 0:
                continue
            assert ext <= 1
            # Expand literal sites by their three membership bits.
            sites = [i for i, size in enumerate(cells) for _ in range(size)]
            groups = [{j for j, x in enumerate(sites) if x == bit} for bit in (1, 2, 4)]
            heads = [{j for j, x in enumerate(sites) if x & bit} for bit in (1, 2, 4)]
            exceptional = t == 3
            base, saving = (7, 4) if exceptional else (5, 3)
            for row in map(set, combinations(range(16), 8)):
                if max(len(row & h) for h in heads) <= 3:
                    z = sum(sites[j] == 0 for j in row)
                    assert sum(comb(len(row & g), 2) for g in groups) >= base-saving*z
            rich = (27, 20, 16, 16)[sum(x+t == 3 for x in (a, b, c))]
            price = 9*sum(comb(len(g), 2) for g in groups)
            zcap = min(28, 14*(s1+s2+s3)//5)
            counts.append(rich + (price+zcap*ext*saving)//base)
    assert len(counts) == 13 and max(counts) == 59
    print('Three-head pattern bounds', counts)


if __name__ == '__main__':
    extensions()
    global_counts()
