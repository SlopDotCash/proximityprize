#!/usr/bin/env python3
"""Circle-walk CNF plus lazily added twist inequalities (cubic-benefit survey 4.2).

Usage: cw_cegar.py n m a c b [--s S] [--maxit N]
For every affine alpha: j -> t j + c (t odd), either alpha fixes each fibre set, or
sum_i |S_i cap alpha S_i| <= 2m.  Constraints are added only for alphas violated by a candidate.
Prints UNSAT, or SAT with a labelling that passes both conditions.
"""
import sys, argparse
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from cw_cnf import encode
from twist import twist_violations


def add_twist(S, pool, n, m, t, c):
    X = lambda j, k: pool.id(("x", j, k))
    inv = pool.id(("inv", t, c))
    # inv -> labelling invariant under alpha
    for j in range(n):
        aj = (t * j + c) % n
        for k in range(4):
            S.add_clause([-inv, -X(j, k), X(aj, k)])
    # e_j >= [l(j) = l(alpha^-1 j) in {A,C,B}]  (j in S_i and j in alpha S_i)
    es = []
    tinv = pow(t, -1, n)
    for j in range(n):
        bj = (tinv * (j - c)) % n
        e = pool.id(("e", t, c, j))
        es.append(e)
        for k in range(3):
            S.add_clause([-X(j, k), -X(bj, k), e])
    card = CardEnc.atmost(lits=es, bound=2 * m, vpool=pool, encoding=EncType.seqcounter)
    for cl in card.clauses:
        S.add_clause(cl + [inv])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for k in ("n", "m", "a", "c", "b"):
        ap.add_argument(k, type=int)
    ap.add_argument("--s", type=int, default=None)
    ap.add_argument("--maxit", type=int, default=100000)
    args = ap.parse_args()
    n, m = args.n, args.m
    cnf, pool, ns, nt = encode(n, m, (args.a, args.c, args.b), True, norm_s=args.s)
    print(f"# n={n} m={m} sizes={args.a, args.c, args.b} s={args.s} clauses={len(cnf.clauses)}", flush=True)
    added = 0
    with Solver(name="cd15", bootstrap_with=cnf.clauses) as S:
        for it in range(args.maxit):
            if not S.solve():
                print(f"UNSAT after {added} twist constraints", flush=True)
                return
            model = set(l for l in S.get_model() if l > 0)
            lab = "".join("ACB."[[k for k in range(4) if pool.id(("x", t, k)) in model][0]] for t in range(n))
            viol = twist_violations(lab, n, m)
            if not viol:
                print("SAT", lab, f"after {added} twist constraints", flush=True)
                return
            for (t, c, tot) in viol[:8]:
                add_twist(S, pool, n, m, t, c)
                added += 1
    print("MAXIT", flush=True)

if __name__ == "__main__":
    main()
