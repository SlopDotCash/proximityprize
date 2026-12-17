#!/usr/bin/env python3
"""Independent recomputation of the mixed-pair counts (146, 106, 85) and the discarded
all-twos incidence bounds (87,840 / 87,952) of staggered-locator-anchors.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: indep_mixed.py")

import sys
sys.path.insert(0, '/tmp/claude-1000/-home-shaw-Work-proximityprize/9f99de5c-9ef9-41ce-a1ab-8576d47d5ad2/scratchpad/audit/le8/tools')
from collections import defaultdict, Counter
from itertools import combinations, product
from math import gcd
import indep_populations as ip

M = 128
def leaves_under(node):
    if node % 2:
        return [node]
    return leaves_under(node // 2) + leaves_under((M - node) // 2)
LEAF_INDEX = {l: i for i, l in enumerate(leaves_under(M // 4))}
def leaf_vec(s):
    """Leaf-count vector (as tuple index list) covered by relative exponent s (s != 0, 64)."""
    node = min(s % M, (-s) % M)
    return [LEAF_INDEX[l] for l in leaves_under(node)]

def configs_exact_cover(root):
    """All oriented subsets of the subtree at `root` (at anchor 0) covering each leaf exactly once."""
    if root % 2:
        return [(root,), (M - root,)]
    out = [(root,), (M - root,)]
    for left in configs_exact_cover(root // 2):
        for right in configs_exact_cover((M - root) // 2):
            out.append(left + right)
    return out

def half_table(roots, shift, cap_vec=None, max_entry=1):
    """Combine subtrees; key = (vector at anchor `shift` as tuple, size, sum mod 128)."""
    table = Counter({(tuple([0] * 32), 0, 0): 1})
    for r in roots:
        local = Counter()
        for cfg in configs_exact_cover(r):
            vec = [0] * 32
            ok = True
            for s in cfg:
                for i in leaf_vec(s - shift):
                    vec[i] += 1
                    if vec[i] > max_entry:
                        ok = False
            if ok:
                local[(tuple(vec), len(cfg), sum(cfg) % M)] += 1
        new = Counter()
        for (v1, z1, e1), w1 in table.items():
            for (v2, z2, e2), w2 in local.items():
                v = tuple(a + b for a, b in zip(v1, v2))
                if max(v) > max_entry:
                    continue
                new[(v, z1 + z2, (e1 + e2) % M)] += w1 * w2
        table = new
    return table

def join(left, right, size, residue, target):
    idx = defaultdict(int)
    for (v, z, e), w in right.items():
        idx[(v, z, e)] += w
    total = 0
    for (v, z, e), w in left.items():
        need = tuple(t - a for t, a in zip(target, v))
        if min(need) < 0:
            continue
        total += w * idx.get((need, size - z, (residue - e) % M), 0)
    return total

roots = list(range(4, 64, 8))
# Use a different split from the repository verifier: alternate subtrees.
A, B = roots[0::2], roots[1::2]
ones = tuple([1] * 32)
L1, R1 = half_table(A, 8, max_entry=1), half_table(B, 8, max_entry=1)
c0 = join(L1, R1, 17, 0, ones); c64 = join(L1, R1, 17, 64, ones)
print('all-ones mixed counts (residue 0, 64):', c0, c64, '(note: 146, 106)')

L2, R2 = half_table(A, 8, max_entry=2), half_table(B, 8, max_entry=2)
blocks = [tuple(1 if j <= i < j + 8 else 0 for i in range(32)) for j in range(0, 32, 8)]
best = 0
for D in blocks:
    for J in blocks:
        target = tuple(1 + d - j for d, j in zip(D, J))
        for res in (32, 96):
            best = max(best, join(L2, R2, 16, res, target))
print('max sixteen-root count over (D,J,residue):', best, '(note: 85)')

# Discarded all-twos incidences at the extra anchors.
special = (16, 32, 48, 80, 96, 112)
counter_cache = {}
def counter_for(size):
    if size not in counter_cache:
        ip.SIZE = size
        counter_cache[size] = ip.make_counter(set(range(0, M, 8)))
    return counter_cache[size]
def sig(roots_):
    v = [0] * 32
    for s in roots_:
        for i in leaf_vec(s):
            v[i] += 1
    return v
for anchor in (8, 72):
    residue = (8 - 17 * anchor) % M
    lost = 0
    for size in (1, 2, 3, 4, 5, 6):
        for Z in combinations(special, size):
            delta = sum(gcd(x, 128) - 8 for x in Z)
            if not (delta == 32 or (delta == 24 and size == 3)):
                continue
            rem = [2 - x for x in sig(Z)]
            if min(rem) < 0:
                continue
            cnt = counter_for(17 - size)
            hist = cnt(tuple(rem))
            for e in (residue, residue + M):
                lost += hist.get((e - sum(Z)) % 256, 0)
    print('anchor', anchor, 'discarded all-twos incidences (both signs):', lost)
print('(note: 87,840 at 8 and 87,952 at 72)')
