#!/usr/bin/env python3
"""DFA-based CNF encoding of the circle-walk condition (same condition as cw_cnf.py, stronger encoding).

The NFA of cw_cnf.build_nfa is determinised and minimised; each unit word gets exactly-one state
variables per position and functional transition clauses, so unit propagation runs both ways.

Usage: cw_dfa.py n m a c b [--s S] [--nocrit] [--dimacs FILE] [--enum] [--p P]
  default: solve once (pysat cadical) and print SAT/UNSAT
  --enum : enumerate walk-feasible labellings, block affine orbits, rank-test each mod p
"""
import sys, argparse, time
from collections import defaultdict
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from cw_cnf import build_nfa, minimize


def determinize_min(n_init, trans, finals):
    delta = defaultdict(set)
    for a, l, b in trans:
        delta[(a, l)].add(b)
    finals = set(finals)
    start = frozenset([n_init])
    ids = {start: 0}; todo = [start]; D = {}; F = set()
    while todo:
        S = todo.pop()
        i = ids[S]
        if S & finals:
            F.add(i)
        for l in range(4):
            T = frozenset(set().union(*[delta.get((s, l), set()) for s in S])) if S else frozenset()
            if not T:
                continue
            if T not in ids:
                ids[T] = len(ids); todo.append(T)
            D[(i, l)] = ids[T]
    N = len(ids)
    # Moore minimisation (dead state implicit)
    part = [1 if q in F else 0 for q in range(N)]
    while True:
        sig = {}
        newpart = []
        for q in range(N):
            key = (part[q],) + tuple(part[D[(q, l)]] if (q, l) in D else -1 for l in range(4))
            if key not in sig:
                sig[key] = len(sig)
            newpart.append(sig[key])
        if len(set(newpart)) == len(set(part)):
            part = newpart
            break
        part = newpart
    M = {}
    for (q, l), r in D.items():
        M[(part[q], l)] = part[r]
    return part[0], M, {part[q] for q in F}, len(set(part))


def encode_dfa(n, m, sizes, use_crit=True, norm_s=None, units=None):
    bud = tuple(m - s for s in sizes)
    init, trans, finals, nst = build_nfa(bud, 2 * m - 2, use_crit, m, True, True)
    trans, good = minimize(trans, finals, nst)
    q0, D, F, NS = determinize_min(init, trans, finals)
    pool = IDPool()
    X = lambda t, k: pool.id(("x", t, k))
    cnf = CNF()
    for t in range(n):
        cnf.append([X(t, k) for k in range(4)])
        for k1 in range(4):
            for k2 in range(k1 + 1, 4):
                cnf.append([-X(t, k1), -X(t, k2)])
    cnf.append([X(0, 0)])
    if norm_s is not None:
        cnf.append([X(1 << norm_s, 0)])
        for t in range(n):
            if t % (1 << norm_s):
                cnf.append([-X(t, 0)])
    for k in range(3):
        enc = CardEnc.equals(lits=[X(t, k) for t in range(n)], bound=sizes[k], vpool=pool, encoding=EncType.seqcounter)
        cnf.extend(enc.clauses)
    if units is None:
        units = list(range(1, n // 2, 2))
    for u in units:
        S = lambda j, q: pool.id(("s", u, j, q))
        cnf.append([S(0, q0)])
        for j in range(n + 1):
            cnf.append([S(j, q) for q in range(NS)])
            if NS <= 12:
                for q1 in range(NS):
                    for q2 in range(q1 + 1, NS):
                        cnf.append([-S(j, q1), -S(j, q2)])
            else:
                cnf.extend(CardEnc.atmost(lits=[S(j, q) for q in range(NS)], bound=1, vpool=pool,
                                          encoding=EncType.ladder).clauses)
        for j in range(n):
            t = (u * j) % n
            for q in range(NS):
                for l in range(4):
                    if (q, l) in D:
                        cnf.append([-S(j, q), -X(t, l), S(j + 1, D[(q, l)])])
                    else:
                        cnf.append([-S(j, q), -X(t, l)])
        for q in range(NS):
            if q not in F:
                cnf.append([-S(n, q)])
    return cnf, pool, NS


def rank_core(lab, n, m, p, z):
    """Return (nullity, core) where core is a list of labelled positions whose rows already have
    full column rank 2m+2 (if nullity == 0), chosen greedily; else core = None."""
    ncol = 2 * m + 2
    basis = []   # reduced rows with pivot columns
    piv = []
    core = []
    order = [j for j, ch in enumerate(lab) if ch != "."]
    for j in order:
        ch = lab[j]
        x = pow(z, j, p)
        pw = [pow(x, i, p) for i in range(m + 1)]
        if ch == "A":
            row = pw + [0] * (m + 1)
        elif ch == "B":
            row = [0] * (m + 1) + pw
        else:
            row = pw + [(-v) % p for v in pw]
        for b, c in zip(basis, piv):
            if row[c]:
                f = row[c]
                row = [(a - f * bb) % p for a, bb in zip(row, b)]
        c = next((i for i in range(ncol) if row[i]), None)
        if c is None:
            continue
        inv = pow(row[c], p - 2, p)
        row = [(v * inv) % p for v in row]
        basis.append(row); piv.append(c); core.append(j)
        if len(basis) == ncol:
            return 0, core
    return ncol - len(basis), None


def affine_images(partial, n):
    """partial: dict pos -> letter. Yield all images under j -> t j + c."""
    for t in range(1, n, 2):
        for c in range(n):
            yield {(t * j + c) % n: ch for j, ch in partial.items()}


def main():
    from cw_enum import nullity_mod_p, orbit, prim_root
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for k in ("n", "m", "a", "c", "b"):
        ap.add_argument(k, type=int)
    ap.add_argument("--s", type=int, default=None)
    ap.add_argument("--nocrit", action="store_true")
    ap.add_argument("--dimacs", default=None)
    ap.add_argument("--enum", action="store_true")
    ap.add_argument("--p", type=int, default=2013265921)
    args = ap.parse_args()
    n, m = args.n, args.m
    t0 = time.time()
    cnf, pool, NS = encode_dfa(n, m, (args.a, args.c, args.b), not args.nocrit, args.s)
    print(f"# n={n} m={m} sizes(A,C,B)={args.a, args.c, args.b} s={args.s} crit={not args.nocrit} "
          f"dfa_states={NS} vars={pool.top} clauses={len(cnf.clauses)}", flush=True)
    if args.dimacs:
        cnf.to_file(args.dimacs); return
    X = lambda t, k: pool.id(("x", t, k))
    z = prim_root(args.p, n)
    norb = ncand = 0
    with Solver(name="cd15", bootstrap_with=cnf.clauses) as Sv:
        while Sv.solve():
            model = set(l for l in Sv.get_model() if l > 0)
            lab = "".join("ACB."[[k for k in range(4) if X(t, k) in model][0]] for t in range(n))
            if not args.enum:
                print("SAT", lab, f"{time.time()-t0:.1f}s", flush=True); return
            norb += 1
            nul, core = rank_core(lab, n, m, args.p, z)
            if nul:
                ncand += 1
                print("CANDIDATE", lab, "nullity", nul, flush=True)
                for img in orbit(lab, n):
                    Sv.add_clause([-X(t, "ACB.".index(ch)) for t, ch in enumerate(img)])
            else:
                # every labelling agreeing with lab on the core positions has nullity 0 mod p
                part = {j: lab[j] for j in core}
                for img in affine_images(part, n):
                    Sv.add_clause([-X(t, "ACB.".index(ch)) for t, ch in img.items()])
            if norb % 50 == 0:
                print(f"# {norb} walk-feasible labellings blocked, {ncand} candidates {time.time()-t0:.0f}s", flush=True)
    if args.enum:
        print(f"DONE orbits={norb} candidates={ncand} {time.time()-t0:.1f}s", flush=True)
    else:
        print(f"UNSAT {time.time()-t0:.1f}s", flush=True)

if __name__ == "__main__":
    main()
