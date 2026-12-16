"""Sweep generic Lagrange vertex designs (planar noncollinear heads) on mu_M, M in {4,8,16},
for the second-prime budget B = 2n at rates 1/2, 1/4, 1/8 (n = 2^30).
For each design we test one LP at e = incumbent - 1 (does the design already exceed B?)
and, for the best designs, compute the exact threshold.  Output: best threshold per (rate, M).
Designs: V vertex sites, blocks = (D+1)-subsets of the vertices; we try (i) all block
subsets when C(V,D+1) <= 10 and j <= 12, (ii) random subsets otherwise.
"""
import itertools, random, sys
from math import comb

# Validate the budget before importing the LP machinery: a budget of 0
# (or less) tried no design yet printed "done; number of beating
# designs: 0" and exited 0, and extra arguments were silently dropped.
if len(sys.argv) > 2:
    sys.exit("usage: design_sweep.py [BUDGET]")
if len(sys.argv) > 1 and not (sys.argv[1].isascii() and sys.argv[1].isdigit()):
    sys.exit("usage: design_sweep.py [BUDGET]")
try:
    budget_designs = int(sys.argv[1]) if len(sys.argv) > 1 else 400
except ValueError:
    sys.exit(f"BUDGET must be an integer, got {sys.argv[1]!r}")
if budget_designs <= 0:
    sys.exit("BUDGET must be positive: a non-positive budget sweeps no designs")
from design_search import design_sites
from head_lp import lp_capacity, first_failure

n = 2 ** 30
B = 2 * n
INC = {2: 380283564, 4: 553648129, 8: 679477248}
rng = random.Random(12345)

def threshold(M, D, verts, blocks, k):
    sites = design_sites(M, D, verts, blocks, rng)
    s = n // M
    Rmax = k - 2 - D * s
    if Rmax < 0:
        return None
    return first_failure(len(blocks), sites, M, n, k, B, Rmax=Rmax, lo=n // 4)

def beats(M, D, verts, blocks, k, einc):
    sites = design_sites(M, D, verts, blocks, rng)
    s = n // M
    Rmax = k - 2 - D * s
    if Rmax < 0:
        return False
    v = lp_capacity(len(blocks), sites, s, n, Rmax, n - (einc - 1) - 1)
    return v is not None and v > B

results = []
for c, einc in INC.items():
    k = n // c
    for M in (4, 8, 16):
        Dmax = max(D for D in range(0, M) if D * (n // M) <= k - 2) if any(D * (n // M) <= k - 2 for D in range(M)) else -1
        best = None
        tried = 0
        for D in range(1, Dmax + 1):
            for V in range(D + 2, M + 1):
                allb = list(itertools.combinations(range(V), D + 1))
                for j in range(4, 13):
                    if j > len(allb):
                        break
                    # label bound: need j(e+1) > B at e = einc - 1
                    if j * einc <= B:
                        continue
                    if comb(len(allb), j) <= 30:
                        cand = list(itertools.combinations(allb, j))
                    else:
                        cand = [tuple(rng.sample(allb, j)) for _ in range(6)]
                    for blocks in cand:
                        tried += 1
                        if tried > budget_designs:
                            break
                        verts = list(range(V))
                        if beats(M, D, verts, blocks, k, einc):
                            e = threshold(M, D, verts, blocks, k)
                            results.append((c, M, D, V, j, blocks, e))
                            print('BEATS', c, M, D, V, j, blocks, e, flush=True)
        print(f'rate 1/{c} M={M} Dmax={Dmax}: tried {tried} designs', flush=True)
print('done; number of beating designs:', len(results))
