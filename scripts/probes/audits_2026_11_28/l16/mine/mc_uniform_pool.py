# Monte Carlo sanity check (independent code) of the C++ census at production order M=128:
# uniform unsigned pool = all even-weight leaf vectors with raw score > 9504 at each of the
# 15 serving anchors; the note reports bins=517954, incidences=1551671296, unique=1132216224
# over the product-one ordinary nine-sets.  We estimate incidences/N and unique/N by sampling.
import random, sys
from itertools import product
from math import comb, sqrt
M = 128
ordinary = [j for j in range(1, M) if j % 8]
def cls(j): return min(j % M, (-j) % M)
leaves = sorted({cls(j) for j in range(1, M, 2)})
lidx = {l: i for i, l in enumerate(leaves)}
# node classes: odd (leaves), 2*odd, 4*odd ; parent of class c is cls(2c)
def path_leaves(c):
    """leaves below node class c"""
    out = []
    for l in leaves:
        x = l
        while True:
            if cls(x) == c:
                out.append(l); break
            x = (2 * x) % M
            if x % 8 == 0: break
    return out
node_classes = sorted({cls(j) for j in ordinary})
assert len(node_classes) == 56
below = {c: path_leaves(c) for c in node_classes}
# trees: roots are classes 4*odd
roots = [c for c in node_classes if c % 4 == 0]
assert len(roots) == 8
tree_of_leaf = {}
for ti, rt in enumerate(roots):
    for l in below[rt]:
        tree_of_leaf[l] = ti
tree_nodes = [[c for c in node_classes if below[c][0] in below[rt]] for rt in roots]
tree_leaves = [sorted(below[rt]) for rt in roots]
assert all(len(x) == 7 for x in tree_nodes) and all(len(x) == 4 for x in tree_leaves)
# per-tree enumerator: leaf-sum tuple -> polynomial coefficients (degree <= 14)
tree_poly = []
for ti in range(8):
    table = {}
    nodes = tree_nodes[ti]
    for occ in product(range(3), repeat=7):
        sums = tuple(sum(o for c, o in zip(nodes, occ) if l in below[c]) for l in tree_leaves[ti])
        deg = sum(occ)
        w = 1
        for o in occ: w *= comb(2, o)
        poly = table.setdefault(sums, [0] * 15)
        poly[deg] += w
    tree_poly.append(table)
def score(vec_by_tree):
    poly = [1] + [0] * 9
    for ti in range(8):
        q = tree_poly[ti][vec_by_tree[ti]]
        new = [0] * 10
        for i, a in enumerate(poly):
            if a:
                for j in range(0, 10 - i):
                    if q[j]: new[i + j] += a * q[j]
        poly = new
    return poly[9]
def vector(R):
    occ = {}
    for r in R:
        c = cls(r); occ[c] = occ.get(c, 0) + 1
    out = []
    for ti in range(8):
        out.append(tuple(sum(occ.get(c, 0) for c in tree_nodes[ti] if l in below[c])
                         for l in tree_leaves[ti]))
    return tuple(out)
# exact number of product-one nine-sets
dp = [[0] * M for _ in range(10)]
dp[0][0] = 1
for j in ordinary:
    for sz in range(8, -1, -1):
        row, nxt = dp[sz], dp[sz + 1]
        for sm in range(M):
            if row[sm]: nxt[(sm + j) % M] += row[sm]
Ntot = dp[9][0]
print('product-one nine-sets:', Ntot, ' C(112,9)/128 =', comb(112, 9) / 128)
cache = {}
def sc(v):
    if v not in cache: cache[v] = score(v)
    return cache[v]
if len(sys.argv) > 3:
    sys.exit("usage: mc_uniform_pool.py [SEED [SAMPLES]]")
try:
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    samples = int(sys.argv[2]) if len(sys.argv) > 2 else 100000
except ValueError:
    sys.exit("usage: mc_uniform_pool.py [SEED [SAMPLES]]")
if samples < 1:
    sys.exit("usage: mc_uniform_pool.py [SEED [SAMPLES]]")
random.seed(seed)
thr = 9504
anchors = list(range(8, M, 8))
hits = inc = got = 0
ordset = set(ordinary)
while got < samples:
    first = random.sample(ordinary, 8)
    last = (-sum(first)) % M
    if last not in ordset or last in first:
        continue
    T = first + [last]
    got += 1
    k = 0
    for a in anchors:
        R = [(j - a) % M for j in T]
        if sc(vector(R)) > thr:
            k += 1
    inc += k
    hits += (k > 0)
fu, fi = hits / samples, inc / samples
print('samples', samples, 'unique fraction %.5f +- %.5f' % (fu, sqrt(fu * (1 - fu) / samples)),
      ' census unique/N = %.5f' % (1132216224 / Ntot))
print('mean incidences %.5f' % fi, ' census incidences/N = %.5f' % (1551671296 / Ntot))
