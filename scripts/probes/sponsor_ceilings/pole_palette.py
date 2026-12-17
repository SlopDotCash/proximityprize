#!/usr/bin/env python3
"""Exact list counts with a pole at 1 and a partially used opposite fibre.

The proof and the recurrence are in docs/research/proximity-gap/pole-palette.md.
Run this script with no arguments. Only the Python standard library is used.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: pole_palette.py")

from collections import Counter, defaultdict
from itertools import combinations
from math import prod

W = (1, 2, 1)
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513


def choices(diff):
    for a in range(max(0, diff), min(2, diff + 2) + 1):
        b = a - diff
        yield a, b, W[a] * W[b]


def merge(left, right, diff):
    """Table below a node, excluding that node, for one signed difference field."""
    out = Counter()
    by_path = defaultdict(list)
    for v, t, z in right:
        by_path[v].append((t, z))
    for a, b, mult in choices(diff):
        for u, s, w in left:
            for t, z in by_path.get(u+a-b, ()):
                out[u+a, s+t+a+b] += mult*w*z
    return tuple(sorted((u, s, w) for (u, s), w in out.items()))


def join(states, radius):
    groups = defaultdict(list)
    for (cost, tab), frequency in states.items():
        groups[cost].append((tab, frequency))
    for (i, left), x in states.items():
        for j in range(radius-i+1):
            remaining = min(2, radius-i-j)
            for right, y in groups[j]:
                for d in range(-remaining, remaining+1):
                    yield left, right, d, i+j+abs(d), x*y


def histogram(depth, radius, size, target):
    """How many distinct difference fields yield each nonzero population?"""
    states = {(0, ((0, 0, 1),)): 1}
    for _ in range(depth-1):
        nxt = Counter()
        for left, right, d, cost, freq in join(states, radius):
            tab = merge(left, right, d)
            if tab:
                nxt[cost, tab] += freq
        states = nxt
    # At the root we only need a single coefficient, so use a dot product.
    indexed = {tab: {(u, s): w for u, s, w in tab} for _, tab in states}
    hist = Counter()
    for left, right, d, _, freq in join(states, radius):
        count = 0
        for a, b, mult in choices(d):
            for u, s, w in left:
                root = target-u-a
                if 0 <= root <= 2:
                    z = indexed[right].get((target-root-b, size-root-s-a-b), 0)
                    count += W[root]*mult*w*z
        if count:
            hist[count] += freq
    return hist


def best(hist, needed):
    """Select whole fields, breaking ties arbitrarily. Strictly exceed needed."""
    used = total = 0
    for w, count in sorted(hist.items(), reverse=True):
        take = min(count, (needed-total)//w + 1)
        total += take*w
        used += take
        if total > needed:
            return used, total
    raise ValueError('insufficient population')


def small_control():
    # Exhaust all 8-subsets of the 14 ordinary sites in mu_16 over F_97.
    p, s = 97, 16
    z = pow(5, 6, p)
    assert pow(z, s//2, p) == p-1
    by_diff = Counter()
    by_label = defaultdict(set)
    palette = defaultdict(set)
    for subset in combinations([x for x in range(1, s) if x != s//2], 8):
        x = Counter(min(a, s-a) for a in subset)
        paths = [x[4]+x[2]+x[1], x[4]+x[2]+x[7],
                 x[4]+x[6]+x[3], x[4]+x[6]+x[5]]
        if paths != [3]*4:
            continue
        diff = (x[2]-x[6], x[1]-x[7], x[3]-x[5])
        by_diff[diff] += 1
        label = sum(subset) % s
        assert label % 2 == 0

        def value(a):
            return prod(a-pow(z, i, p) for i in subset) % p

        by_label[label].add(value(1))
        palette[label, diff].add(value(-1))
    assert by_diff and Counter(by_diff.values()) == histogram(2, 4, 8, 3)
    assert max(map(len, by_label.values())) <= 2
    assert max(map(len, palette.values())) <= 2
    print('mu_16 histogram and field evaluations passed')


def check_words(p):
    """Construct every list in the order-16 example and check it pointwise."""
    from simultaneous_poles import evaluate, locator

    s, h = 16, 16
    base = next(x for x in range(2, p) if pow(x, (p-1)//2, p) == p-1)
    g = pow(base, (p-1)//(s*h), p)
    assert pow(g, s*h//2, p) == p-1
    grid = [[pow(g, i+s*j, p) for j in range(h)] for i in range(s)]
    roots = [pow(row[0], h, p) for row in grid]
    groups = defaultdict(list)
    for support in combinations([i for i in range(1, s) if i != s//2], 10):
        loc = locator([roots[i] for i in support], p)
        groups[loc[0], evaluate(loc, 1, p)].append((support, loc))
    H = locator(grid[0][:-1], p)
    checked = largest = 0
    for family in groups.values():
        R = family[0][1]
        labels = sorted({evaluate(loc, -1, p) for _, loc in family})
        gain = h//len(labels)
        if not gain:
            continue
        centre = {}
        for i, (y, row) in enumerate(zip(roots, grid)):
            for j, x in enumerate(row):
                v = labels[j % len(labels)] if i == s//2 else 0
                centre[x] = (evaluate(H, x, p) * (evaluate(R, y, p) - v)
                             * pow(y*(y-1), -1, p) % p) if i else 0
        words = set()
        for support, loc in family:
            diff = [(a-b) % p for a, b in zip(R, loc)]
            q = []
            for a in diff[1:-2]:
                q.append(((q[-1] if q else 0) - a) % p)
            assert diff[0] == diff[-1] == 0 and q[-1] == diff[-2]
            assert len(H)-1 + (len(q)-1)*h < s*h//2
            word = tuple(evaluate(H, x, p)*evaluate(q, pow(x, h, p), p) % p
                         for x in centre)
            assert sum(a == b for a, b in zip(word, centre.values())) >= 11*h-1+gain
            for i in range(s):
                if i not in (0, s//2):
                    assert all((word[i*h+j] == centre[x]) == (i in support)
                               for j, x in enumerate(grid[i]))
            words.add(word)
        assert len(words) == len(family)
        checked += len(words)
        largest = max(largest, len(words))
    assert checked == 1001 and largest > 1
    print('p', p, 'checked', checked, 'words at length 256, largest list', largest)


if __name__ == '__main__':
    small_control()
    for prime in (257, 12289, BLS):
        check_words(prime)
    counts = histogram(6, 5, 130, 7)
    assert sum(counts.values()) == 8213445
    assert len(counts) == 11306
    for label, budget, expected_fields, expected_count in (
            ('256 bits', 2**128-1, 61317, 87112606077639998267872047239013005823736),
            ('255 bits', 2**127-1, 18159, 43556919749971017611979878806767308601976),
            ('BLS', BLS//2**128, 15981, 39450243506692381201180188937362166646904)):

        fields, total = best(counts, 256*budget)
        assert (fields, total) == (expected_fields, expected_count)
        gain = 2**22//(2*fields)
        assert (total+255)//256 > budget
        print(label, 'fields', fields, 'population', total,
              'list at least', (total+255)//256, 'gain', gain,
              'first failure at most', 125*2**22+1-gain)
