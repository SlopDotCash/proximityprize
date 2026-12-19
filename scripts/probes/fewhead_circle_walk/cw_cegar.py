#!/usr/bin/env python3
"""Circle-walk CNF plus lazily added twist inequalities (cubic-benefit survey 4.2).

Usage: cw_cegar.py n m a c b [--s S] [--maxit N]
For every affine alpha: j -> t j + c (t odd), either alpha fixes each fibre set, or
sum_i |S_i cap alpha S_i| <= 2m.  Constraints are added only for alphas violated by a candidate.
Prints UNSAT, or SAT with a labelling that passes both conditions.
"""
import argparse


def add_twist(S, pool, n, m, t, c):
    from pysat.card import CardEnc, EncType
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
    ap = argparse.ArgumentParser(description=__doc__, allow_abbrev=False, formatter_class=argparse.RawDescriptionHelpFormatter)
    for k in ("n", "m", "a", "c", "b"):
        ap.add_argument(k, type=int)
    ap.add_argument("--s", type=int, default=None)
    ap.add_argument("--maxit", type=int, default=100000)
    args = ap.parse_args()
    n, m = args.n, args.m
    # Out-of-domain values used to exit 0 without solving: --maxit <= 0
    # skipped the loop and printed MAXIT, and sizes/s outside the labelling
    # domain made the encoding meaningless.  n = 2^nu, fibre sizes <= m.
    sizes = (args.a, args.c, args.b)
    if n < 2 or n & (n - 1):
        ap.error("n must be a power of two at least 2 (n = 2^nu)")
    if m < 1:
        ap.error("m must be positive (the degree bound)")
    if args.a < 1 or any(not 0 <= s <= m for s in sizes) or sum(sizes) > n:
        ap.error("sizes a, c, b must satisfy 1 <= a, 0 <= a, c, b <= m "
                 "and a + c + b <= n")
    if args.s is not None and not 0 <= args.s < n.bit_length() - 1:
        ap.error("--s must satisfy 0 <= s and 2**s < n")
    if args.maxit < 1:
        ap.error("--maxit must be positive")
    from pysat.solvers import Solver
    from cw_cnf import encode
    from twist import twist_violations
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
