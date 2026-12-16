#!/usr/bin/env python3
"""Independent recomputation of signed-mode populations and the selected incidence totals
for the ten-fiber eighth-rate witness (staggered-locator-anchors.md).
Written from the note's description, not from the repository verifier."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: indep_populations.py")
    if not __debug__:
        _sys.exit("Run with assertions enabled")

from functools import lru_cache
from collections import defaultdict
import sys

M = 128
SIZE = 17
ROOTSUM = 8
H = 2**30 // M

def leaves_under(node):
    # DFS order of leaves under node, children node//2 then (M-node)//2 (as in the note: i/2 and (M-i)/2)
    if node % 2:
        return [node]
    return leaves_under(node // 2) + leaves_under((M - node) // 2)

LEAVES = leaves_under(M // 4)
assert len(LEAVES) == 32 and sorted(LEAVES) == list(range(1, 64, 2))

def make_counter(banned_rel):
    banned = frozenset(banned_rel)
    @lru_cache(None)
    def orient(node):
        return tuple(s for s in (node, M - node) if s not in banned)
    @lru_cache(None)
    def rec(node, rem):
        # rem: tuple of remaining leaf values for leaves under node (DFS order)
        out = defaultdict(int)
        opts = orient(node)
        maxocc = min(len(opts), min(rem))
        for occ in range(0, maxocc + 1):
            # sums contributed by this node's occupancy
            if occ == 0:
                contrib = [(0, 0)]
            elif occ == 1:
                contrib = [(1, s) for s in opts]
            else:
                contrib = [(2, sum(opts))]
            if node % 2:  # leaf
                if rem[0] != occ:
                    continue
                for c, s in contrib:
                    out[(c, s % (2 * M))] += 1
                continue
            r2 = tuple(x - occ for x in rem)
            half = len(r2) // 2
            left = rec(node // 2, r2[:half])
            right = rec((M - node) // 2, r2[half:])
            if not left or not right:
                continue
            for (c, s) in contrib:
                for (sz1, e1), w1 in left.items():
                    if c + sz1 > SIZE:
                        continue
                    for (sz2, e2), w2 in right.items():
                        sz = c + sz1 + sz2
                        if sz > SIZE:
                            continue
                        out[(sz, (s + e1 + e2) % (2 * M))] += w1 * w2
        return dict(out)
    def count(vector):
        res = rec(M // 4, tuple(vector))
        return {e: w for (sz, e), w in res.items() if sz == SIZE}
    return count

def primary_vectors():
    out = {(1,) * 32}
    for length in (4, 8):
        for start in range(0, 32, length):
            out.add(tuple(2 if start <= i < start + length else 1 for i in range(32)))
    return out

def extra_vectors():
    out = {(1,) * 32, (2,) * 32}
    for start in range(0, 32, 2):
        out.add(tuple(1 if start <= i < start + 2 else 2 for i in range(32)))
    return out

def main():
    regular = list(range(0, M, 16))
    extra = [8, 72]
    anchors = sorted(regular + extra)
    rows = {}
    for a in anchors:
        banned = {(s - a) % M for s in anchors}
        cnt = make_counter(banned)
        residue = (ROOTSUM - SIZE * a) % M
        vecs = extra_vectors() if a in extra else primary_vectors()
        ranked = []
        for v in vecs:
            hist = cnt(v)
            for e in (residue, residue + M):
                ranked.append((hist.get(e, 0), v, e, a))
            # sanity: no other exponents
            pass
        ranked.sort(reverse=True)
        rows[a] = ranked
        print(a, [r[0] for r in ranked[:12]], flush=True)
    for label, gain, slots, expect in (('P1', 1935832, 39, 1079356632), ('P2', 920700, 82, 2160447288)):
        cap = H // gain
        pool = []
        for a in anchors:
            pool.extend(rows[a][:cap])
        pool.sort(reverse=True)
        sel = pool[:slots]
        total = sum(w for w, *_ in sel)
        per = defaultdict(int)
        for w, v, e, a in sel:
            per[a] += 1
        ok_cap = all(per[a] * gain <= H for a in anchors) and slots * gain + H - 1 <= 10 * H
        weights = sorted({(a in extra, sum(v)) for _, v, _, a in sel})
        print(label, 'cap', cap, 'total', total, 'expected', expect, total == expect, 'capacities', ok_cap, 'per-anchor', dict(per), 'weights', weights)
        agree = 18 * H - 1 + gain
        print(label, 'errors', 2**30 - agree)

if __name__ == '__main__':
    main()
