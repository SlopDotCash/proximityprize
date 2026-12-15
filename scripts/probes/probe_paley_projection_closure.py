#!/usr/bin/env python3
"""Check the closure test on mod-two ranks of small two-level arrangements."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import combinations, product

from probe_paley_projection_contraction import eliminate, intersection
from probe_paley_shift_multiplicities import require


def cohomology(points, p):
    """Use independent words and the boundaries of concurrent circuits."""
    forms = [(*x, 1, j) for x in points for j in (0, 1)]
    letters = range(len(forms))
    top = len(points[0])+1
    betti, maps, previous = [], [], {(): 0}
    for q in range(1, top+1):
        basis, relations = {}, []
        for term in combinations(letters, q):
            flat = intersection([forms[i] for i in term], p)
            if flat is not None and len(flat) == q:
                basis[term] = len(basis)
        for term in combinations(letters, q+1):
            if len({i//2 for i in term}) < q+1:
                continue
            flat = intersection([forms[i] for i in term], p)
            if flat is not None and len(flat) == q:
                relations.append(sum(1 << basis[sub] for sub in combinations(term, q)
                                     if sub in basis))
        images = [0]*len(previous)
        for term, index in basis.items():
            for sub in combinations(term, q-1):
                images[previous[sub]] |= 1 << index
        rank = eliminate(relations)
        betti.append(len(basis)-rank)
        maps.append(eliminate(relations+images)-rank)
        previous = basis
    return [a-b-c for a, b, c in zip(betti, maps, maps[1:])]


def generates(points, p, q):
    sites = range(len(points))

    def rank(term):
        return len(intersection([(*points[i], 1, 0) for i in term], p))

    def binary(term):
        for colors in product((0, 1), repeat=len(term)):
            if sum(colors) in (0, len(term)):
                continue
            forms = [(*points[i], 1, j) for i, j in zip(term, colors)]
            if intersection(forms, p) is not None:
                return True
        return False

    edges = []
    for k in range(3, q+3):
        for term in combinations(sites, k):
            if rank(term) != k-1:
                continue
            if any(rank(t) != k-1 for t in combinations(term, k-1)):
                continue
            if k <= q+1 or binary(term):
                edges.append(set(term))
    for seed in combinations(sites, q):
        if rank(seed) != q:
            continue
        seen = set(seed)
        while True:
            old = len(seen)
            for edge in edges:
                if len(edge-seen) <= 2:
                    seen.update(edge)
            if len(seen) == len(points):
                return True
            if old == len(seen):
                break
    return False


def check(points, p, counts):
    h = cohomology(points, p)
    require(h[0] == 0 and min(h) >= 0, "lower ranks")
    for q in range(2, len(h)+1):
        full = generates(points, p, q)
        require(full or not h[q-1], "a nonzero class requires a generating seed")
        counts[q, full, h[q-1] > 0] += 1


if __name__ == "__main__":
    stats = Counter()
    for n in (4, 6):
        for pts in combinations(product(range(3), repeat=2), n):
            check(pts, 3, stats)
    for pts in combinations(product(range(2), repeat=3), 6):
        check(pts, 5, stats)
    for pts in [
        [(i, 0, 0) for i in range(6)],
        [(i, j, 0) for i in range(3) for j in range(2)],
        [(i, i*i % 7, i**3 % 7) for i in range(6)],
        [(1, 0, 0), (6, 0, 0), (0, 1, 0), (0, 6, 0), (0, 0, 1), (0, 0, 6)],
    ]:
        check(pts, 7, stats)
    require(stats[2, True, False] > 0, "converse fails")
    require(stats[2, True, True] > 0 and stats[3, False, False] > 0, "nonvacuous")
    for (degree, full, nonzero), count in sorted(stats.items()):
        print(f"q={degree} generating={full} nonzero={nonzero} count={count}")
