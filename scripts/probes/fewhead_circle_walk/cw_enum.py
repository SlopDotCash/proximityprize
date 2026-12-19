#!/usr/bin/env python3
"""Enumerate all labellings passing the circle-walk condition (up to the affine group j -> t j + c),
and decide each by an exact rank test modulo a prime p = 1 (mod n).

Usage: cw_enum.py n m a c b --s S [--nocrit] [--p P] [--max K]
For each walk-feasible labelling: build the linear system  P = 0 on A, Q = 0 on C... (letters:
A -> value 0 (P), B -> value oo (Q), C -> value 1 (P - Q)), deg P, deg Q <= m, over F_p with a
primitive n-th root of unity.  Nullity 0 mod p  ==>  no solution over C (nullity mod p >= nullity in
characteristic 0 for the reduction at a prime above p).  Labellings with nullity > 0 are printed as
CANDIDATE for further analysis.  The whole affine orbit of each found labelling is blocked.
"""
import sys, argparse, time

P_LIMIT = 1 << 64

def is_prime(p):
    # Deterministic Miller-Rabin; these bases are exact for p < 3.3 * 10**24.
    if p < 2:
        return False
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    if p in bases:
        return True
    if any(p % q == 0 for q in bases):
        return False
    d, r = p - 1, 0
    while d % 2 == 0:
        d, r = d // 2, r + 1
    for q in bases:
        x = pow(q, d, p)
        if x in (1, p - 1):
            continue
        for _ in range(r - 1):
            x = x * x % p
            if x == p - 1:
                break
        else:
            return False
    return True

def prim_root(p, n):
    # find element of exact order n in F_p^*
    for g in range(2, p):
        z = pow(g, (p - 1) // n, p)
        if pow(z, n // 2, p) != 1:
            return z
    raise ValueError

def nullity_mod_p(lab, n, m, p, z):
    rows = []
    for j, ch in enumerate(lab):
        if ch == ".":
            continue
        x = pow(z, j, p)
        pw = [pow(x, i, p) for i in range(m + 1)]
        if ch == "A":
            rows.append(pw + [0] * (m + 1))
        elif ch == "B":
            rows.append([0] * (m + 1) + pw)
        else:
            rows.append(pw + [(-v) % p for v in pw])
    ncol = 2 * m + 2
    # gaussian elimination mod p
    rank = 0
    M = [r[:] for r in rows]
    for col in range(ncol):
        piv = None
        for i in range(rank, len(M)):
            if M[i][col]:
                piv = i; break
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        inv = pow(M[rank][col], p - 2, p)
        M[rank] = [(v * inv) % p for v in M[rank]]
        for i in range(len(M)):
            if i != rank and M[i][col]:
                f = M[i][col]
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[rank])]
        rank += 1
    return ncol - rank

def orbit(lab, n):
    out = set()
    for t in range(1, n, 2):
        for c in range(n):
            s = ["."] * n
            for j, ch in enumerate(lab):
                s[(t * j + c) % n] = ch
            out.add("".join(s))
    return out

def main():
    ap = argparse.ArgumentParser(description=__doc__, allow_abbrev=False, formatter_class=argparse.RawDescriptionHelpFormatter)
    for k in ("n", "m", "a", "c", "b"):
        ap.add_argument(k, type=int)
    ap.add_argument("--s", type=int, default=None)
    ap.add_argument("--nocrit", action="store_true")
    ap.add_argument("--p", type=int, default=2013265921)
    ap.add_argument("--max", type=int, default=10**9)
    args = ap.parse_args()
    n, m = args.n, args.m
    # Out-of-domain values used to certify an empty enumeration: --max <= 0
    # never entered the loop yet printed "DONE orbits=0 candidates=0", an
    # --s with 2**s >= n constrained a variable outside the labelling, and
    # a composite --p (or p not 1 mod n, previously only an assert, so
    # silent under -O) made the rank test meaningless.  n = 2^nu and the
    # fibre sizes are bounded by m (budgets m - size in cw_cnf.encode),
    # with exponent 0 labelled A.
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
    # norm_s forces A at 0 and 2**s and allows A only on multiples of 2**s.
    if args.s is not None and not 2 <= args.a <= n >> args.s:
        ap.error("--s requires 2 <= a <= n / 2**s")
    if args.max < 1:
        ap.error("--max must be positive")
    if not n < args.p < P_LIMIT or (args.p - 1) % n or not is_prime(args.p):
        ap.error("--p must be a prime p == 1 (mod n) with n < p < 2**64")
    from pysat.solvers import Solver
    from cw_cnf import encode

    z = prim_root(args.p, n)
    cnf, pool, ns, nt = encode(n, m, (args.a, args.c, args.b), not args.nocrit, norm_s=args.s)
    X = lambda t, k: pool.id(("x", t, k))
    print(f"# n={n} m={m} sizes(A,C,B)={args.a, args.c, args.b} s={args.s} p={args.p}", flush=True)
    norbits = ncand = 0
    t0 = time.time()
    with Solver(name="cd15", bootstrap_with=cnf.clauses) as S:
        while norbits < args.max and S.solve():
            model = set(l for l in S.get_model() if l > 0)
            lab = "".join("ACB."[[k for k in range(4) if X(t, k) in model][0]] for t in range(n))
            nul = nullity_mod_p(lab, n, m, args.p, z)
            norbits += 1
            if nul > 0:
                ncand += 1
                print("CANDIDATE", lab, "nullity", nul, flush=True)
            if norbits % 100 == 0:
                print(f"# {norbits} orbits, {ncand} candidates, {time.time()-t0:.0f}s", flush=True)
            for img in orbit(lab, n):
                S.add_clause([-X(t, "ACB.".index(ch)) for t, ch in enumerate(img)])
    print(f"DONE orbits={norbits} candidates={ncand} time={time.time()-t0:.0f}s", flush=True)

if __name__ == "__main__":
    main()
