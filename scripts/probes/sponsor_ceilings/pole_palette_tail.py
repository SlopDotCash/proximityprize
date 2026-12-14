#!/usr/bin/env python3
"""Verify the whole-vector and individual-sign optima for the fixed pole palette.

Run from this directory or from the repository root with Python 3.
See docs/research/proximity-gap/pole-palette.md for the scope of the bound.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: pole_palette_tail.py")

from collections import Counter, defaultdict

from pole_palette import BLS, W, best, choices, histogram, merge


def merge_occupancies(left, right, d):
    """As in merge, counting each occupancy once irrespective of orientation."""
    out = Counter()
    by_path = defaultdict(list)
    for v, t, z in right:
        by_path[v].append((t, z))
    for a, b, _ in choices(d):
        for u, s, w in left:
            for t, z in by_path.get(u+a-b, ()):
                out[u+a, s+t+a+b] += w*z
    return ((u, s, w) for (u, s), w in out.items())


def population_caps(depth, size, target, saturation=8, *, oriented=True):
    """Upper bounds per single vector, grouped by capped sum of absolute entries."""
    combine = merge if oriented else merge_occupancies
    weight = W if oriented else (1, 1, 1)
    # A leaf has no descendants or differences.
    states = {0: ((0, 0, 1),)}
    for _ in range(depth):
        maxima = [Counter() for _ in range(saturation+1)]
        for i, left in states.items():
            for j, right in states.items():
                # Exchanging ordered children handles negative differences.
                for d in range(3):
                    entries = maxima[min(saturation, i+j+d)]
                    # First sum the contributions for this particular merge.
                    # Only then take the maximum separately at each table entry.
                    for u, s, w in combine(left, right, d):
                        entries[u, s] = max(entries[u, s], w)
        states = {i: tuple((u, s, w) for (u, s), w in tab.items())
                  for i, tab in enumerate(maxima) if tab}

    return {i: sum(weight[x]*w for u, s, w in tab
                   for x in range(3) if (u+x, s+x) == (target, size))
            for i, tab in states.items()}


def sign_control():
    """A single zero-difference pattern requires every phase and both signs."""
    occupancy = {a: 1 for a in range(1, 128)}
    for a in (64, 10, 118):
        occupancy[a] = 0
    for a in (32, 96, 5, 123, 59, 69):
        occupancy[a] = 2
    assert sum(occupancy.values()) == 130
    assert all(occupancy[b] == occupancy[128-b] for b in range(1, 64))
    for leaf in range(1, 128, 2):
        path = leaf
        weight = 0
        while path != 128:
            weight += occupancy[path]
            path = min(2*path, 256-2*path)
        assert weight == 7

    # Flipping site a changes the exponents of L(1) and L(-1) by
    # 128-a and -a. The change at 0 is twice the first one modulo 256.
    phases = {(0, 0)}
    for a, count in occupancy.items():
        if count == 1:
            phases |= {((u+128-a) % 256, (v-a) % 256) for u, v in phases}
    assert phases == {(u, (u+sign) % 256) for u in range(256) for sign in (0, 128)}
    print('zero difference vector: all 256 phases with both signs')


def check():
    sign_control()
    caps = population_caps(6, 130, 7)
    tail = max(caps[i] for i in (6, 7, 8))
    assert tail == 372530555104058235897641154300542976
    print('upper caps at costs 6, 7, >=8:', caps[6], caps[7], caps[8])

    profiles = max(population_caps(6, 130, 7, oriented=False).values())
    assert profiles == 159868837758
    print('occupancy profiles per vector at most', profiles)
    hist = histogram(6, 5, 130, 7)
    for name, budget, expected in (('256 bits', 2**128-1, 61317),
                                   ('255 bits', 2**127-1, 18159),
                                   ('BLS', BLS//2**128, 15981)):
        k, total = best(hist, 256*budget)
        assert k == expected
        remaining = k
        for weight, count in sorted(hist.items(), reverse=True):
            if remaining <= count:
                assert tail < weight
                assert total-weight <= 256*budget < total
                print(name, 'minimum vectors', k, 'last population', weight)
                # Each vector supplies two signed labels. The largest 2*k
                # weights sum to 2*total. Every removed label costs at least
                # weight before applying the per-label Fourier error bound.
                gain = 2**22 // (2*k)
                slots = 2**22 // (gain+1)
                assert slots < 2*k
                mass = 2*total - (2*k-slots)*weight
                bound = mass//512 + slots*profiles*2**64
                assert bound <= budget
                print('  gain', gain+1, 'allows', slots, 'labels with at most', bound, 'words')
                break
            remaining -= count
        else:
            raise AssertionError('the selected rank must occur in the histogram')


if __name__ == '__main__':
    check()
