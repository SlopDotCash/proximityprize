#!/usr/bin/env python3
"""Best 'product class + j anchors' centre at agreement k+r: start from the product centre of the largest
class, choose an anchor set J, hill-climb only on the coordinates in J.  Lower bounds for the anchored family.
Usage: inv_anchored_search.py n k r restarts seed"""
import sys, random
import numpy as np
from inv_census_lib import Census
if len(sys.argv) != 6:
    sys.exit("usage: inv_anchored_search.py n k r restarts seed")
try:
    n, k, r, restarts, seed = map(int, sys.argv[1:6])
except ValueError:
    sys.exit("usage: inv_anchored_search.py n k r restarts seed")
if n < 2 or not 1 <= k < n or r < 1 or k + r > n or restarts < 1:
    sys.exit("usage: inv_anchored_search.py n k r restarts seed")
C = Census(n, k); P = C.p; t = k + r
rng = random.Random(seed)
# product centres for every product value; keep the class-maximising one(s)
cands = []
for c in range(n):
    cc = pow(C.pts[1], c, P)
    w0 = [(pow(x, k, P) + cc * pow(x, P - 2, P)) % P for x in C.pts]
    cands.append((C.list_size(w0, k + 1), w0))
cands.sort(key=lambda z: -z[0])
best = {}
for it in range(restarts):
    j = 1 + it % min(12, n // 2)
    w = list(cands[rng.randrange(3)][1])
    J = rng.sample(range(n), j)
    cur = C.list_size(w, t)
    for step in range(60):
        Vu, agree = C.list_profile(w)
        cnt = agree.sum(axis=1)
        mv = (cur, None, None)
        for x in J:
            cx = cnt - agree[:, x]
            base = int((cx >= t).sum())
            cand = Vu[cx == t - 1, x]
            if len(cand) == 0: continue
            vals, cc = np.unique(cand, return_counts=True)
            i = int(np.argmax(cc))
            if base + int(cc[i]) > mv[0]:
                mv = (base + int(cc[i]), x, int(vals[i]))
        if mv[1] is None: break
        w[mv[1]] = mv[2]; cur = mv[0]
    ap = C.apolar(w, r)
    if cur > best.get(j, (0,))[0]:
        best[j] = (cur, ap['d1'], ap['b'], ap['G_split'], len(ap['G_roots']))
print(f"n={n} k={k} agreement k+{r}: best product+j anchors (L, d1, b, G-split, #G-roots) by j:", {j: v for j, v in sorted(best.items())})
