"""Rule out a weak 2-(16,8,14) design with full-support pair closure.

Run after probe_cubic_pair_closure.py. See cubic-design.md for the proof.
"""

from collections import Counter
from itertools import combinations, permutations
from math import comb

if __package__:
    from .probe_cubic_pair_closure import closed, extend, has_clique, isomorphic, masks, stars
else:
    from probe_cubic_pair_closure import closed, extend, has_clique, isomorphic, masks, stars

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def no_six():
    """Seven users of a fixed triple, without any six-core."""
    for fixed, doubles in stars():
        if all(r.bit_count() == 6 for r in fixed):
            choices = [2*m for m in masks(13, 6)
                       if all((2*m & pair) != pair for pair in doubles)]
            yield from extend(fixed, choices, 7)


def seeds(r):
    """Fix 0..3 as the four-line and 0 as the third anchor."""
    fixed = [15+(3 << (4+2*i)) for i in range(r)]
    choices = [1+(s << 4) for s in masks(10, 5)]
    seen = set()
    for rows in extend(fixed, choices, 7-r):
        if tuple(sorted(rows[r:])) in seen:
            continue
        # Permute the r matched pairs and independently flip each pair.
        # For r=4 also allow flipping the two uncovered sites.
        for perm in permutations(range(r)):
            for flips in range(32):
                images = [1 << i for i in range(4)]
                for i, j in enumerate(perm+tuple(range(r, 5))):
                    for side in (0, 1):
                        images.append(1 << (4+2*j+(side ^ ((flips >> i) & 1))))
                seen.add(tuple(sorted(sum(images[i] for i in range(14) if row >> i & 1)
                                      for row in rows[r:])))
        yield rows


def edge(a, b, earlier, threshold):
    """Two new rows and one earlier row, with 4-threshold sites anchored."""
    common = a & b
    if common.bit_count() > threshold+2:
        return False
    if common.bit_count() < threshold:
        return True
    for r in earlier:
        triple = common & r
        if triple.bit_count() >= threshold and not (triple == common == (a & r) == (b & r)):
            return False
    return True


def graph(choices, fixed, threshold):
    adj = [0]*len(choices)
    for i, a in enumerate(choices):
        for j, b in enumerate(choices[:i]):
            if edge(a, b, fixed, threshold):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return adj


def complete(fixed, choices, threshold, target):
    """Extend with full triple closure. Color prefixes only on large searches."""
    adj = graph(choices, fixed, threshold)

    def order(available):
        if threshold == 2:
            while available:
                i = available.bit_length()-1
                yield i, available.bit_count()
                available ^= 1 << i
            return
        prefix = []
        color = 0
        while available:
            free = available
            color += 1
            while free:
                bit = free & -free
                i = bit.bit_length()-1
                available ^= bit
                free ^= bit
                free &= ~adj[i]
                prefix.append((i, color))
        yield from reversed(prefix)

    def visit(available, taken):
        need = target-len(taken)
        if not need:
            yield fixed+taken
            return
        for i, bound in order(available):
            if bound < need:
                return
            available ^= 1 << i
            more = available & adj[i]
            if more.bit_count() < need-1:
                continue
            good = 0
            while more:
                bit = more & -more
                more ^= bit
                if edge(choices[i], choices[bit.bit_length()-1], taken, threshold):
                    good |= bit
            if good.bit_count() >= need-1:
                yield from visit(good, taken+[choices[i]])

    yield from visit((1 << len(choices))-1, [])


def with_six():
    for r in (4, 5):
        patterns = list(seeds(r))
        assert len(patterns) == (12 if r == 4 else 11)
        for fixed in patterns:
            choices = [s for s in masks(14, 6) if (s & 15).bit_count() <= 1
                       and all((s & a).bit_count() <= 4 for a in fixed)
                       and all(closed(s, a, b) for a, b in combinations(fixed, 2))]
            for rows in complete(fixed, choices, 2, 7):
                lines = {a & b for a, b in combinations(rows, 2) if (a & b).bit_count() == 4}
                if any(a & b for a, b in combinations(lines, 2)):
                    continue
                if all(sum((a & line) == line for a in rows) >= 4 for line in lines):
                    yield rows


def representatives(generate, expected):
    buckets = {}
    count = 0
    for rows in generate():
        count += 1
        degrees = [sum((r >> i) & 1 for r in rows) for i in range(14)]
        key = tuple(sorted((tuple(sorted(degrees[i] for i in range(14) if r >> i & 1)),
                            tuple(sorted((r & s).bit_count() for s in rows))) for r in rows))
        group = buckets.setdefault(key, [])
        if not any(isomorphic(rows, rep) for rep in group):
            group.append(rows)
    reps = [rep for group in buckets.values() for rep in group]
    print(generate.__name__, count, 'patterns,', len(reps), 'orbits', flush=True)
    assert (count, len(reps)) == expected
    return reps


def candidates(rows, threshold):
    # The new rows omit one old anchor. Sharing enough residual sites
    # with two fixed rows would force that omitted anchor back in.
    lines = {a & b for a, b in combinations(rows, 2) if (a & b).bit_count() >= threshold}
    return [s for s in masks(11+threshold, 4+threshold)
            if all((s & l).bit_count() < threshold for l in lines)
            and all((s & r).bit_count() <= threshold+2 for r in rows)]


def check(generate, expected, sizes):
    found = Counter()
    for fixed in representatives(generate, expected):
        for rows in complete(fixed, candidates(fixed, 3), 3, 16):
            if not all(sum((r >> i) & 1 for r in rows) == 14 for i in range(14)):
                continue
            # Restore site b as bit 14. Only the first 14 rows used it.
            users = [r+(1 << 14) for r in fixed]+rows[14:]
            possible = candidates(users, 4)
            found[len(possible)] += 1
            assert not has_clique(graph(possible, users, 4), 30)
    print('Root completions by graph order', found, flush=True)
    assert found == sizes


def arithmetic():
    # Six-core outsider moments.
    for r in range(1, 6):
        lower = 2*15*(14-r)-6*(30-r)
        assert lower > 15*(14-r) or (r >= 4 and 20*r*3+lower > 120*3)

    # In the 3-design case solve the triangular four moment equations.
    patterns = set()
    for n5 in range(17):
        for n4 in range(60):
            n3 = 280-10*n5-4*n4
            n2 = 364-10*n5-6*n4-3*n3
            n1 = 232-5*n5-4*n4-3*n3-2*n2
            n0 = 59-n5-n4-n3-n2-n1
            if 0 <= n0 <= 1 and min(n1, n2, n3) >= 0:
                patterns.add((n0, n1, n2, n3, n4, n5))
    assert patterns == {(0, 1, 6, 2, 37, 13), (0, 2, 2, 8, 33, 14), (1, 0, 0, 16, 26, 16)}
    assert 60*comb(8, 3) == 6*comb(16, 3)


if __name__ == '__main__':
    arithmetic()
    check(no_six, (2720, 28), {160: 1})
    check(with_six, (61296, 148), {110: 3, 120: 1})
    print('No weak 2-(16,8,14) design with pair closure')
