#!/usr/bin/env python3
"""CP-SAT model of the circle-walk condition using the minimised DFA (AddAutomaton) per unit word.

Usage: cw_cpsat.py n m a c b [--s S] [--nocrit] [--tl T] [--workers W] [--enum]
--enum: enumerate walk-feasible labellings with rank-core blocking (as cw_dfa.py --enum).
"""
import sys, argparse, time
from ortools.sat.python import cp_model
from cw_cnf import build_nfa, minimize
from cw_dfa import determinize_min, rank_core, affine_images
from cw_enum import prim_root, orbit


def build(n, m, sizes, use_crit, norm_s):
    bud = tuple(m - s for s in sizes)
    init, trans, finals, nst = build_nfa(bud, 2 * m - 2, use_crit, m, True, True)
    trans, good = minimize(trans, finals, nst)
    q0, D, F, NS = determinize_min(init, trans, finals)
    M = cp_model.CpModel()
    lab = [M.NewIntVar(0, 3, f"l{t}") for t in range(n)]
    ind = [[M.NewBoolVar(f"x{t}_{k}") for k in range(4)] for t in range(n)]
    for t in range(n):
        M.AddExactlyOne(ind[t])
        M.Add(lab[t] == sum(k * ind[t][k] for k in range(4)))
    for k in range(3):
        M.Add(sum(ind[t][k] for t in range(n)) == sizes[k])
    M.Add(lab[0] == 0)
    if norm_s is not None:
        M.Add(lab[1 << norm_s] == 0)
        for t in range(n):
            if t % (1 << norm_s):
                M.Add(lab[t] != 0)
    tr = [(q, l, r) for (q, l), r in D.items()]
    for u in range(1, n // 2, 2):
        M.AddAutomaton([lab[(u * j) % n] for j in range(n)], q0, sorted(F), tr)
    return M, lab, ind, NS


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for k in ("n", "m", "a", "c", "b"):
        ap.add_argument(k, type=int)
    ap.add_argument("--s", type=int, default=None)
    ap.add_argument("--nocrit", action="store_true")
    ap.add_argument("--tl", type=float, default=3600)
    ap.add_argument("--workers", type=int, default=8)
    ap.add_argument("--enum", action="store_true")
    ap.add_argument("--p", type=int, default=2013265921)
    a = ap.parse_args()
    n, m = a.n, a.m
    t0 = time.time()
    M, lab, ind, NS = build(n, m, (a.a, a.c, a.b), not a.nocrit, a.s)
    print(f"# n={n} m={m} sizes(A,C,B)={a.a, a.c, a.b} s={a.s} crit={not a.nocrit} dfa_states={NS}", flush=True)
    z = prim_root(a.p, n)
    nb = ncand = 0
    while True:
        S = cp_model.CpSolver()
        S.parameters.max_time_in_seconds = a.tl
        S.parameters.num_workers = a.workers
        st = S.Solve(M)
        name = S.StatusName(st)
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            print(f"{'DONE' if a.enum else name} status={name} blocked={nb} candidates={ncand} {time.time()-t0:.1f}s", flush=True)
            return
        L = "".join("ACB."[S.Value(lab[t])] for t in range(n))
        if not a.enum:
            print("SAT", L, f"{time.time()-t0:.1f}s", flush=True); return
        nb += 1
        nul, core = rank_core(L, n, m, a.p, z)
        if nul:
            ncand += 1
            print("CANDIDATE", L, "nullity", nul, flush=True)
            for img in orbit(L, n):
                M.AddBoolOr([ind[t]["ACB.".index(ch)].Not() for t, ch in enumerate(img)])
        else:
            part = {j: L[j] for j in core}
            for img in affine_images(part, n):
                M.AddBoolOr([ind[t]["ACB.".index(ch)].Not() for t, ch in img.items()])
        print(f"# blocked {nb} ({'cand' if nul else 'core'}) {L} {time.time()-t0:.1f}s", flush=True)

if __name__ == "__main__":
    main()
