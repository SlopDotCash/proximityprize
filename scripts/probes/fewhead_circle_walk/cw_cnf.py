#!/usr/bin/env python3
"""CNF encoding of the circle-walk condition (see circwalk.py) for a fibre profile on mu_n.

Usage: cw_cnf.py n m a c b [--solver cd15] [--dimacs FILE] [--nocrit] [--units LIST]
Letters 0=A (value 0, size a), 1=C (value 1, size c), 2=B (value oo, size b), 3 unused.
Exponent 0 is labelled A.  For every odd u < n/2 the word j -> label(u*j mod n), j=0..n-1, must
be accepted by the circle-walk NFA (extra multiplicity budget m - |X| per fibre, at most 2m-2
critical points).  The NFA run is encoded with forward state variables.
Prints SAT + witness labelling, or UNSAT.
"""
import sys, argparse
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver


def build_nfa(bud, critmax, use_crit, m=0, wind=True, parity=True):
    """Lifted walk on the six signed directions of (p,q) (Z/6; letter = position mod 3).
    wind=True: the lift must close at 3m mod 6 (winding d == m mod 2, (p,q) anti-periodic for odd m)."""
    """Return (init_state, trans list (q,l,q'), finals set, nstates). Letter 0 must come first."""
    states = {}
    def sid(key):
        if key not in states:
            states[key] = len(states) + 1
        return states[key]
    trans, finals = [], set()
    def closure(Y, d, ex, crit):
        # keyed by (pos, side, extras, crit parity) -> least crit (parity must be kept apart)
        res = {(Y, d, ex, crit % 2): crit}
        frontier = [((Y, d, ex, crit % 2), crit)]
        while frontier:
            nf = []
            for (Y1, d1, ex1, _p), c1 in frontier:
                for Z, tc in ((Y1, 1), ((Y1 + d1) % 6, 0)):
                    s = d1 if Z == Y1 else -d1
                    for mult in (1, 2):
                        e = list(ex1); e[Z % 3] += mult
                        if e[Z % 3] > bud[Z % 3]:
                            continue
                        nd = -s if mult % 2 else s
                        nc = c1 + tc + mult - 1; k = (Z, nd, tuple(e), nc % 2)
                        if use_crit and nc > critmax:
                            continue
                        if nc < res.get(k, 10**9):
                            res[k] = nc; nf.append((k, nc))
            frontier = nf
        return res
    starts = []
    for d0 in (1, -1):
        for mult0 in (1, 2):
            e = [0, 0, 0]; e[0] += mult0 - 1
            if e[0] > bud[0]:
                continue
            key = (0, d0, tuple(e), (mult0 - 1) if use_crit else (mult0 - 1) % 2, d0, mult0 % 2)
            trans.append((0, 0, sid(key))); starts.append(key)
    todo = list(starts); seen = set(starts)
    while todo:
        key = todo.pop()
        Y, d, ex, crit, d0, par0 = key
        s_id = sid(key)
        trans.append((s_id, 3, s_id))
        for (Y1, d1, ex1, _par), c1 in closure(Y, d, ex, crit).items():
            for Z, tc in ((Y1, 1), ((Y1 + d1) % 6, 0)):
                s = d1 if Z == Y1 else -d1
                if (Z == (3 * m) % 6) if wind else (Z % 3 == 0):
                    nd = -s if par0 else s
                    ok = nd == d0 and (not use_crit or c1 + tc <= critmax)
                    if parity:
                        # on-circle fibre multiplicity == m (mod 2); on-circle critical count even
                        ok = ok and all((ex1[X] - bud[X]) % 2 == 0 for X in range(3)) and (c1 + tc) % 2 == 0
                    if ok:
                        finals.add(s_id)
                for mult in (1, 2):
                    e = list(ex1); e[Z % 3] += mult - 1
                    if e[Z % 3] > bud[Z % 3]:
                        continue
                    nd = -s if mult % 2 else s
                    nc = c1 + tc + mult - 1
                    if use_crit and nc > critmax:
                        continue
                    nk = (Z, nd, tuple(e), nc if use_crit else nc % 2, d0, par0)
                    trans.append((s_id, Z % 3, sid(nk)))
                    if nk not in seen:
                        seen.add(nk); todo.append(nk)
    return 0, sorted(set(trans)), finals, len(states) + 1


def minimize(trans, finals, nst):
    """Prune states that cannot reach a final state (backward reachability)."""
    from collections import defaultdict
    rev = defaultdict(set)
    for a, l, b in trans:
        rev[b].add(a)
    good = set(finals); todo = list(finals)
    while todo:
        b = todo.pop()
        for a in rev[b]:
            if a not in good:
                good.add(a); todo.append(a)
    trans = [(a, l, b) for a, l, b in trans if a in good and b in good]
    return trans, good


def encode(n, m, sizes, use_crit=True, units=None, norm_s=None, wind=True, parity=True):
    bud = tuple(m - s for s in sizes)
    init, trans, finals, nst = build_nfa(bud, 2 * m - 2, use_crit, m, wind, parity)
    trans, good = minimize(trans, finals, nst)
    from collections import defaultdict
    delta = defaultdict(list)
    for a, l, b in trans:
        delta[(a, l)].append(b)
    states = sorted(good | {init})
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
        cnf.append([S(0, init)])
        for j in range(n):
            t = (u * j) % n
            for q in states:
                for l in range(4):
                    succ = delta.get((q, l), [])
                    cl = [-S(j, q), -X(t, l)] + [S(j + 1, q2) for q2 in succ]
                    cnf.append(cl)
        for q in states:
            if q not in finals:
                cnf.append([-S(n, q)])
    return cnf, pool, len(states), len(trans)


_NFA_CACHE = {}


def check_labelling(n, m, lab, use_crit=True, wind=True, parity=True):
    """Run the NFA on every unit word of a labelling string; rotate so position 0 is an A.
    Returns list of failing units (empty = passes)."""
    i0 = lab.index("A")
    lab = lab[i0:] + lab[:i0]
    sizes = tuple(lab.count(ch) for ch in "ACB")
    bud = tuple(m - s for s in sizes)
    if min(bud) < 0:
        return "fibre larger than m"
    key = (bud, m, use_crit, wind, parity)
    if key not in _NFA_CACHE:
        init, trans, finals, nst = build_nfa(bud, 2 * m - 2, use_crit, m, wind, parity)
        from collections import defaultdict
        delta = defaultdict(set)
        for a, l, b in trans:
            delta[(a, l)].add(b)
        _NFA_CACHE[key] = (init, delta, set(finals))
    init, delta, finals = _NFA_CACHE[key]
    bad = []
    for u in range(1, n // 2, 2):
        cur = {init}
        for j in range(n):
            l = "ACB.".index(lab[(u * j) % n])
            cur = set().union(*[delta.get((q, l), set()) for q in cur]) if cur else set()
        if not (cur & set(finals)):
            bad.append(u)
    return bad


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for k in ("n", "m", "a", "c", "b"):
        ap.add_argument(k, type=int)
    ap.add_argument("--solver", default="cd15")
    ap.add_argument("--dimacs", default=None)
    ap.add_argument("--nocrit", action="store_true")
    ap.add_argument("--nowind", action="store_true")
    ap.add_argument("--noparity", action="store_true", help="drop the reflection-pair parities")
    ap.add_argument("--check", default=None, help="only test this labelling string (A,C,B,.) against the NFA for all units")
    ap.add_argument("--all", action="store_true", help="enumerate all solutions (blocking clauses)")
    ap.add_argument("--s", type=int, default=None, help="normalise: 0 and 2^s in A, A inside 2^s Z")
    args = ap.parse_args()
    n, m = args.n, args.m
    sizes = (args.a, args.c, args.b)
    if args.check:
        print(check_labelling(n, m, args.check, not args.nocrit, not args.nowind, not args.noparity))
        return
    cnf, pool, ns, nt = encode(n, m, sizes, not args.nocrit, norm_s=args.s, wind=not args.nowind,
                               parity=not args.noparity)
    print(f"# n={n} m={m} sizes(A,C,B)={sizes} nfa_states={ns} trans={nt} vars={pool.top} clauses={len(cnf.clauses)}", flush=True)
    if args.dimacs:
        cnf.to_file(args.dimacs)
        return
    cnt = 0
    with Solver(name=args.solver, bootstrap_with=cnf.clauses) as s:
        while s.solve():
            model = set(l for l in s.get_model() if l > 0)
            lab = "".join("ACB."[[k for k in range(4) if pool.id(("x", t, k)) in model][0]] for t in range(n))
            print("SAT", lab, flush=True)
            cnt += 1
            if not args.all:
                return
            s.add_clause([-pool.id(("x", t, "ACB.".index(ch))) for t, ch in enumerate(lab)])
        print("UNSAT" if cnt == 0 else f"DONE {cnt}", flush=True)

if __name__ == "__main__":
    main()
