#!/usr/bin/env python3
"""For given n and degrees m, find the largest r = a+b+c such that some fibre profile (a>=b>=c, all <= m)
admits a labelling passing the circle-walk condition (cw_cnf.encode).  Usage: cw_rmax.py n m1 [m2 ...]"""
import sys
from pysat.solvers import Solver
from cw_cnf import encode

def passes(n, m, prof):
    a = prof[0]
    for s in range(0, 8):
        if (n >> s) < a or a < 2 and s > 0:
            break
        cnf, pool, _, _ = encode(n, m, prof, True, norm_s=(s if a >= 2 else None))
        with Solver(name="cd15", bootstrap_with=cnf.clauses) as S:
            if S.solve():
                model = set(l for l in S.get_model() if l > 0)
                return "".join("ACB."[[k for k in range(4) if pool.id(("x", t, k)) in model][0]] for t in range(n))
    return None

n = int(sys.argv[1])
for m in map(int, sys.argv[2:]):
    profs = sorted({(a, b, c) for a in range(1, m + 1) for b in range(a + 1) for c in range(b + 1) if a + b + c <= n},
                   key=lambda p: (-sum(p), p))
    best = None
    for p in profs:
        w = passes(n, m, p)
        if w:
            best = (sum(p), p, w); break
    print(f"n={n} m={m} R_cw={best}", flush=True)
