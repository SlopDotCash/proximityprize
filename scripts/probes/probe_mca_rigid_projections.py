#!/usr/bin/env python3
"""Arithmetic and orientation certificates for mca-rigid-projections.md.

Run with python3 <this script>.
"""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import isqrt

from probe_mu64_unit_lattice import require
from probe_padded_deep_mca import BLS

M = 2**22


def products(shifted):
    """Check a set of multiplicative switches directly."""
    z = pow(7, (BLS - 1) // 256, BLS)
    root = pow(z, 32 if shifted else 64, BLS)
    values = {1}
    for j in range(1, 32, 2):
        ratio = (root - pow(z, -j, BLS)) * pow(root - pow(z, j, BLS), -1, BLS) % BLS
        values |= {a * ratio % BLS for a in values}
    require(len(values) == 2**16, "subset products")


def singles(a, b, shifted):
    """Two pairs of empty nodes have their four children doubled."""
    excluded = {32 if shifted else 64}
    for t in (a, b):
        excluded.update((2 * t, 128 - 2 * t, t, 128 - t, 64 - t, 64 + t))
    result = [j for j in range(1, 128) if j not in excluded]
    require(len(result) == 114, "overlapping switches")
    return result


def cover(indices):
    """One reversing subset per phase and parity."""
    reps = {(0, 0): set()}
    for j in indices:
        for (t, b), subset in list(reps.items()):
            reps.setdefault(((t + j) % 256, 1 - b), subset | {j})
        if len(reps) == 512:
            break
    require(len(reps) == 512, "incomplete phases")
    return reps.values()


def rigidity(shifted):
    indices = singles(1, 3, shifted)
    for retain, missing in ((1, {6, 122}), (3, {2, 126})):
        new = singles(retain, 5, shifted)
        require(missing.issubset(new), "missing switches")
        cover([x for x in new if x not in missing])
    max_edges = 0
    for flips in cover(indices):
        signed = [-j if j in flips else j for j in indices]
        pairs = defaultdict(list)
        for a, b in combinations(signed, 2):
            pairs[(a + b) % 256].append((a, b))
        anchor = signed[75]
        edges = set()
        for a in signed:
            if a == anchor:
                continue
            for b, c in pairs[(-a - anchor) % 256]:
                if len({a, b, c, anchor}) == 4:
                    edges.add(tuple(sorted((a, b, c, anchor))))
                    break
            else:
                raise ArithmeticError("incomplete star")
        require(all(sum(e) % 256 == 0 and anchor in e for e in edges), "four flips")
        max_edges = max(max_edges, len(edges))
    require(max_edges <= 81, "too many edges")
    print(f"All 512 phases, at most {max_edges} four-flip edges and five other masks")


@lru_cache(None)
def occupancy(h, t):
    """Count by half-size and number of orientations available before freezing."""
    if h == 0:
        return Counter({(0, 0): 1}) if t == 0 else Counter()
    out = Counter()
    for e in range(3):
        below = occupancy(h - 1, t - e)
        for (a, b), x in below.items():
            for (c, d), y in below.items():
                out[a + c + e, b + d + 2 * (e == 1)] += x * y
    return out


def graph_bound(bits):
    """Multiplicative and additive coordinates on a common affine line."""
    return min(2**a + isqrt(2 * 2**a * 3 ** (bits - a)) for a in range(bits + 1))


@lru_cache(None)
def fixed_product(j, t, shifted):
    """Count all choices except the sixteen odd orientations in products()."""
    if j % 2:
        return Counter({0: 1}) if t == 0 else Counter()
    out = Counter()
    for c in range(2 if shifted and j == 64 else 3):
        left = fixed_product(j // 2, t - c, shifted)
        right = fixed_product(128 - j // 2, t - c, shifted)
        weight = 1
        if c == 1:
            restricted = (shifted and j == 64) or j // 2 in range(1, 32, 2)
            weight = 2 if restricted else 4
        if shifted and j == 64:
            weight *= 2
        for a, x in left.items():
            for b, y in right.items():
                out[a + b + c] += weight * x * y
    return out


def capacity():
    counts = occupancy(6, 6)
    patterns = sum(x for (s, b), x in counts.items() if s == 65)
    # Allow a free root orientation and all top choices even in the shifted case.
    joint = sum(x * graph_bound(b + 1) for (s, b), x in counts.items() if s == 65)
    require(patterns < 2**37 and joint < 2**86, "graph count")
    print(f"Patterns {patterns}, graph bound {joint}")
    for shifted in (False, True):
        rigidity(shifted)
        products(shifted)
        size = fixed_product(64, 6, shifted)[65]
        require(size < 2**110, "fixed product")
        print(f"Shifted {shifted}, fixed product admits at most {size} masks")
    require(2 * 5**16 * 3**31 < 2003302677179528193446423423, "variable-root lines")


if __name__ == "__main__":
    capacity()
