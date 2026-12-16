#!/usr/bin/env python3
"""Heuristic scan (NOT a proof): m = 2D-1 unit vectors in R^D with pairwise inner products >= -beta.
Minimise the largest inner product gamma.  This is the vector relaxation of the fourth-moment
list problem at budget 2n (D = n+1).  Used only to judge how far a purely combinatorial
(spectral) argument could possibly reach."""
import sys
if not all(a.isascii() and a.isdigit() for a in sys.argv[1:]):
    sys.exit("usage: vector_relaxation_scan.py D [D ...]")
try:
    _dimensions = [int(a) for a in sys.argv[1:]]
except ValueError:
    sys.exit("usage: vector_relaxation_scan.py D [D ...]")
if not _dimensions:
    sys.exit("usage: vector_relaxation_scan.py D [D ...]")
if any(D < 2 for D in _dimensions):
    sys.exit("D must be at least 2: D=1 has no vector pairs to scan")
if len(set(_dimensions)) != len(_dimensions):
    sys.exit("D values must not repeat an earlier dimension")
import numpy as np
rng = np.random.default_rng(1)
beta = 0.4142
def run(D, m, iters=4000, restarts=6):
    best = 9.0
    for _ in range(restarts):
        W = rng.standard_normal((D, m)); W /= np.linalg.norm(W, axis=0)
        p = 20.0; lr = 0.05
        for it in range(iters):
            G = W.T @ W
            np.fill_diagonal(G, -10.0)
            iu = np.triu_indices(m, 1)
            g = G[iu]
            # soft max of upper entries
            z = p*(g - g.max()); w = np.exp(z); w /= w.sum()
            # penalty for g < -beta
            pen = np.minimum(g + beta, 0.0)
            coef = w + 50.0*2*pen  # gradient wrt g of softmax + penalty
            C = np.zeros((m, m)); C[iu] = coef; C = C + C.T
            grad = W @ C
            W -= lr*grad
            W /= np.linalg.norm(W, axis=0)
            if it % 500 == 499: p *= 1.6; lr *= 0.7
        G = W.T @ W; np.fill_diagonal(G, -10.0)
        gam = G.max(); low = G[np.triu_indices(m,1)].min()
        if low >= -beta - 1e-3: best = min(best, gam)
    return best
for D in _dimensions:
    m = 2*D - 1
    g = run(D, m)
    print(D, m, round(g, 4), "gamma*sqrt(D)=", round(g*np.sqrt(D), 3), "gamma*D^0.75=", round(g*D**0.75, 3), "gamma*D=", round(g*D, 3), flush=True)
