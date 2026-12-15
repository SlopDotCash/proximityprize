#!/usr/bin/env python3
"""One extra physical agreement at rate 1/4 in the 255-bit MCA range.

The proof, mode orbits, and overlap inequalities are in quarter-padded-anchor.md.
Only Python standard-library integers are needed.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from itertools import combinations, product

N, T = 256, 66
M = 2**22
SLOTS = 3 * M // 8
# Before the final convolution a subtree uses at most 126 distinct sites.
# Consequently each coefficient (including those in a partial sum) fits in 128 bits.
WIDTH = 128
LIMIT = (1 << (WIDTH * (T + 1))) - 1
DIGIT = (1 << WIDTH) - 1
CHOICES = (1, 2, 1)
TARGET = 23545569754920010404929479305832097093932


def join(left, right):
    """Multiply child counts, paying for the parent occupancy."""
    return tuple(
        sum((left[h+x] * right[h+x] * CHOICES[x]) << (WIDTH*x)
            for x in range(3) if h+x < 5) & LIMIT
        for h in range(5)
    )


def block(l, r, mode):
    """A height-two subtree, with leaf levels (l,l,r,r).

    The raw polynomial counts all orientations. 'opp' and 'quad' impose
    necessary conditions for a second selected mode at -1 and i, respectively.
    """
    out = []
    for h in range(5):
        poly = 0
        for z, x, y in product(range(3), repeat=3):
            a, b = l - x - z - h, r - y - z - h
            if min(a, b) < 0 or max(a, b) > 2:
                continue
            if mode == "opp" and abs(l - r - 2 * (x - y)) > 1:
                continue
            orientations = CHOICES[x] * CHOICES[y] * CHOICES[z]
            orientations *= (CHOICES[a] * CHOICES[b]) ** (1 if mode == "quad" else 2)
            poly += orientations << (WIDTH * (2*(a+b) + x + y + z))
        out.append(poly & LIMIT)
    return tuple(out)


def unordered_pairs(states):
    for i, (p, w) in enumerate(states):
        for j, (q, v) in enumerate(states[:i+1]):
            yield p, q, w * v * (1 + (i != j))


def unpack(poly):
    return [(poly >> (WIDTH * i)) & DIGIT for i in range(T + 1)]


def census():
    """One representative per orbit under swapping children, with orbit weight."""
    modes = ("raw", "opp", "quad")
    states = [(tuple(block(l, r, mode) for mode in modes), 1 + (l != r))
              for l in (3, 4) for r in range(3, l+1)]
    for _ in range(3):
        states = [(tuple(join(a, b) for a, b in zip(p, q)), w)
                  for p, q, w in unordered_pairs(states)]
    # The root pair {64,192} is omitted. No occupancy shift occurs there.
    states = [(tuple(unpack(a[0]) for a in p), w) for p, w in states]
    results = []
    for p, q, w in unordered_pairs(states):
        raw, opp, quad = (sum(x * y for x, y in zip(a, reversed(b))) for a, b in zip(p, q))
        assert 0 <= max(opp, quad) <= raw
        results.append((4*raw - 2*opp - 4*quad, w, raw, opp, quad))
    assert len(results) == 26796 and sum(w for _, w, *_ in results) == 2**32
    return sorted(results, reverse=True)


def small_control():
    """Check sibling cuts and their multiplicities against all masks at order 32."""
    # At order 32 each child of the omitted root is one height-two block.
    # Opposite-anchor sibling tests respect this split. Quarter-turn tests
    # on the lowest siblings respect it after relabelling the leaf pairs.
    n = 32
    children = (4, 2, 14, 1, 15, 7, 9)
    sites = [j for x in children for j in (x, n-x)]
    observed = {}
    for size in range(len(sites)+1):
        for sel in combinations(sites, size):
            s = set(sel)
            z, x, y, a, aa, b, bb = [int(j in s) + int(n-j in s) for j in children]
            if a != aa or b != bb:
                continue
            l, r = z + x + a, z + y + b
            opposite = abs((z + y + aa) - (z + x + bb)) <= 1
            quarter = all((j in s) == ((j+n//2) % n in s) for j in sites if j % 2)
            for mode, ok in zip(("raw", "opp", "quad"), (True, opposite, quarter)):
                if ok:
                    key = l, r, mode
                    observed[key] = observed.get(key, 0) + (1 << (WIDTH*size))
    for l, r, mode in product((3, 4), (3, 4), ("raw", "opp", "quad")):
        for h, value in enumerate(block(l, r, mode)):
            assert value == observed.get((l-h, r-h, mode), 0)


def main():
    small_control()
    left = SLOTS
    total = raw_total = opp_total = quad_total = 0
    for value, w, raw, opp, quad in census():
        num = min(left, w)
        total += num * value
        raw_total += num * raw
        opp_total += num * opp
        quad_total += num * quad
        left -= num
        if not left:
            break
    assert not left and total == TARGET
    assert 4 * (M-2*SLOTS) >= M-1 and 2*SLOTS <= M
    # Worst possible budget, with a 1/32 margin to pay for evaluation collisions.
    B = 2**127
    assert total > 128 * (B + B//32)
    assert (N - T - 1)*M == 792723456
    print("modes per anchor", SLOTS, "raw", raw_total, "opp", opp_total, "quad", quad_total)
    print("union lower bound", total, "largest product class at least", (total + 127)//128)
    print("quarter-rate MCA first failure at most", (N-T-1)*M)


if __name__ == "__main__":
    main()
