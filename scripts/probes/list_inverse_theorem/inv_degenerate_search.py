#!/usr/bin/env python3
"""Targeted search over degenerate centres at (n,k,r=1): received words of weight w <= e-1 (a codeword,
here 0, within distance e-1).  Hill-climb only inside the support W (zeros kept), so the centre stays
degenerate.  Reports the largest list (agreement >= k+1, codeword 0 included) found per weight.
Evidence only (search), used for the uncertified degenerate part of the (16,4) cell."""
import sys, random
import numpy as np
from inv_census_lib import Census
# Refuse a search that cannot run: restarts <= 0 printed {} and
# exited 0, extra arguments were dropped, and a weight window with
# max(2, k+1) >= e = n-k-1 tracebacked inside randrange.
if len(sys.argv) != 5:
    sys.exit("usage: inv_degenerate_search.py n k restarts seed")
if not all(x.isascii() and x.isdigit() for x in sys.argv[1:5]):
    sys.exit("usage: inv_degenerate_search.py n k restarts seed")
try:
    n, k, restarts, seed = map(int, sys.argv[1:5])
except ValueError:
    sys.exit(f"n, k, restarts and seed must be integers, got {sys.argv[1:]!r}")
if n < 2 or n & (n - 1) or n > 2 ** 27:
    sys.exit(f"n must be a power of two in [2, 2^27], got {n}")
if restarts < 1:
    sys.exit(f"restarts must be positive, got {restarts}")
if k < 1 or max(2, k + 1) >= n - k - 1:
    sys.exit(f"need k >= 1 and max(2, k+1) < n-k-1 for a non-empty weight "
             f"window, got n={n} k={k}")
C = Census(n, k); P = C.p; t = k + 1; e = n - k - 1
rng = random.Random(seed)
best = {}
for it in range(restarts):
    w_ = rng.randrange(max(2, k + 1), e)          # weight between k+1 and e-1
    W = rng.sample(range(n), w_)
    w = [0] * n
    for y in W: w[y] = rng.randrange(1, P)
    cur = C.list_size(w, t)
    for step in range(150):
        Vu, agree = C.list_profile(w)
        cnt = agree.sum(axis=1)
        bestmove = (cur, None, None)
        for x in W:
            cx = cnt - agree[:, x]
            base = int((cx >= t).sum())
            cand = Vu[cx == t - 1, x]
            cand = cand[cand != 0]
            if len(cand) == 0: continue
            vals, c = np.unique(cand, return_counts=True)
            i = int(np.argmax(c))
            if base + int(c[i]) > bestmove[0]:
                bestmove = (base + int(c[i]), x, int(vals[i]))
        if bestmove[1] is None: break
        w[bestmove[1]] = bestmove[2]; cur = bestmove[0]
    if cur > best.get(w_, (0,))[0]:
        best[w_] = (cur, list(w))
print({wt: v[0] for wt, v in sorted(best.items())})
