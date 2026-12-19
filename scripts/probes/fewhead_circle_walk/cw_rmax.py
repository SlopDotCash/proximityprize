#!/usr/bin/env python3
"""For given n and degrees m, find the largest r = a+b+c such that some fibre profile (a>=b>=c, all <= m)
admits a labelling passing the circle-walk condition (cw_cnf.encode).  Usage: cw_rmax.py n m1 [m2 ...]"""
import argparse

def passes(n, m, prof):
    from pysat.solvers import Solver
    from cw_cnf import encode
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

def main():
    ap = argparse.ArgumentParser(description=__doc__, allow_abbrev=False,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("n", type=int)
    ap.add_argument("m", type=int, nargs="+")
    args = ap.parse_args()
    n = args.n
    # Out-of-domain values used to certify nothing: no m printed no rows at
    # all, m <= 0 enumerated no profiles yet printed R_cw=None, and a
    # non-power-of-two n is outside the n = 2^nu labelling domain.
    if n < 2 or n & (n - 1):
        ap.error("n must be a power of two at least 2 (n = 2^nu)")
    if any(m < 1 for m in args.m):
        ap.error("each m must be positive (the degree bound)")
    if len(set(args.m)) != len(args.m):
        ap.error("duplicate m values would repeat the same scan")
    for m in args.m:
        profs = sorted({(a, b, c) for a in range(1, m + 1) for b in range(a + 1) for c in range(b + 1) if a + b + c <= n},
                       key=lambda p: (-sum(p), p))
        best = None
        for p in profs:
            w = passes(n, m, p)
            if w:
                best = (sum(p), p, w); break
        print(f"n={n} m={m} R_cw={best}", flush=True)


if __name__ == "__main__":
    main()
