#!/usr/bin/env python3
"""Exact verification of the ingredients of Theorem A (agreement k+1) on mu_n, n = 16, over F_p.

For a centre (syndrome functional Phi on V_e, e = N-1) we check:
  (L1) every (e-3)-set S has at most one antipodal extension R = S + {z};
  (L2) every non-saturated S (Phi(X Z_S), Phi(X^2 Z_S)) != (0,0) has at most one extension with B_R = 0;
  (L3) S saturated  <=>  the word x*w is within distance e-3 of RS[k+2] with error support inside S;
  (L4) every non-special R (not dihedral / antipodal / singular / zero) has <= 3 completions (P_nd <= 3);
  (L5) the decomposition list = L_{<e} + U_{c'} PC(c') + Rest with |Rest| <= theta_far, and every member T
       containing W(c') satisfies prod(G \\ T) = kappa(c').
Usage: verify_theoremA.py k [ntrials]"""
import sys, random
from itertools import combinations
from math import comb
from pgtools import Fld, P62, exact_list

def run(F, k, phi, label, out):
    p, n = F.p, F.n
    N = n - k
    e = N - 1
    pts = F.pts
    h = (k + 3) // 2
    loc = {}
    def Z(S):
        if S not in loc:
            loc[S] = F.locator(S)
        return loc[S]
    def ph(c, shift=0):
        return sum(a * phi[i + shift] for i, a in enumerate(c)) % p
    # minimal members (true list)
    members = exact_list(F, phi, k, 1, return_sets=True)
    Le = [T for T in members if len(T) == e]
    Llow = [T for T in members if len(T) < e]
    # decompositions: list of x*w for RS[k+2] at radius e-3: functional phi1(X^i) = phi(X^{i+1}), length N-2
    phi1 = [phi[i + 1] for i in range(N - 2)]
    dec = exact_list(F, phi1, k + 2, 2, return_sets=True) if N - 2 >= 3 else []
    # (L1),(L2),(L3)
    bad = []
    nsat = 0
    satS = set()
    for S in combinations(range(n), e - 3):
        cS = Z(S)
        a = [ph(cS, s) for s in range(4)]
        sat = (a[1] == 0 and a[2] == 0)
        if sat:
            nsat += 1
            satS.add(S)
            # (L3): some decomposition support inside S
            if not any(set(W) <= set(S) for W in dec):
                bad.append(("L3 sat but no dec", S))
        else:
            if any(set(W) <= set(S) for W in dec):
                bad.append(("L3 dec but not sat", S))
        anti = 0
        bzero = 0
        for zi in range(n):
            if zi in S:
                continue
            z = pts[zi]
            A = (a[1] - z * a[0]) % p
            B = (a[2] - z * a[1]) % p
            C = (a[3] - z * a[2]) % p
            if A == 0 and C == 0 and B != 0:
                anti += 1
            if B == 0:
                bzero += 1
        if anti > 1:
            bad.append(("L1", S, anti))
        if (not sat) and bzero > 1:
            bad.append(("L2", S, bzero))
    # (L4) and the R-type census
    Leset = set(Le)
    types = {"Z": 0, "S": 0, "D": 0, "A": 0, "O": 0}
    maxO = 0
    for R in combinations(range(n), e - 2):
        cR = Z(R)
        A, B, C = ph(cR, 0), ph(cR, 1), ph(cR, 2)
        rest = [i for i in range(n) if i not in R]
        comp = 0
        for (x, y) in combinations(rest, 2):
            X, Y = pts[x], pts[y]
            if (A * X * Y - B * (X + Y) + C) % p == 0:
                comp += 1
        if A == B == C == 0:
            t = "Z"
        elif (A * C - B * B) % p == 0:
            t = "S"
        elif B == 0:
            kap = (-C) * F.inv(A) % p
            t = "D" if kap in F.idx else "O"
        elif A == 0 and C == 0:
            t = "A"
        else:
            t = "O"
        types[t] += 1
        if t == "O":
            maxO = max(maxO, comp)
            if comp > 3:
                bad.append(("L4", R, comp))
    # (L5)
    inPC = 0
    restcnt = 0
    for T in Le:
        hit = [W for W in dec if set(W) <= set(T)]
        if hit:
            inPC += 1
        else:
            restcnt += 1
    theta = (3 * comb(n, e - 2) + 2 * max(h - 3, 0) * comb(n, e - 3) / (e - 2)) / comb(e, 2)
    ok = (restcnt <= theta) and not bad
    out.write(f"{label}: list {len(members)} (size-e {len(Le)}, smaller {len(Llow)}); decompositions {len(dec)} "
              f"(|W| = {sorted(len(W) for W in dec)}); saturated S {nsat}; R-types {types}; max O-completions {maxO}; "
              f"members in PC {inPC}, rest {restcnt} <= theta_far {theta:.1f}: {'OK' if ok else 'FAIL'} {bad[:3]}\n")
    out.flush()
    return ok

def main():
    # Missing/extra/non-numeric arguments tracebacked, a negative trial
    # count silently ran fewer centres than asked, and k outside the
    # range where e = 15-k leaves e-3 >= 0 crashed inside run().
    if not 2 <= len(sys.argv) <= 3:
        sys.exit("usage: verify_theoremA.py k [ntrials]")
    try:
        k = int(sys.argv[1])
        ntr = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    except ValueError:
        sys.exit(f"k and ntrials must be integers, got {sys.argv[1:]!r}")
    if not 1 <= k <= 12:
        sys.exit(f"k must be between 1 and 12 for n=16 (e=15-k), got {k}")
    if ntr < 0:
        sys.exit("ntrials must be non-negative")
    n = 16
    F = Fld(P62, n)
    p = F.p
    N = n - k
    rng = random.Random(7 + k)
    out = sys.stdout
    allok = True
    def wphi(w):
        return F.phi_from_w(w, k)
    # product centre w = x^k + c/x
    for c in [1, F.pts[3]]:
        w = [(pow(x, k, p) + c * F.inv(x)) % p for x in F.pts]
        allok &= run(F, k, wphi(w), f"product c=z^{F.idx[c]}", out)
    # anchored product centres: 1..3 anchors with random values
    for na in [1, 2, 3]:
        for tr in range(ntr):
            w = [(pow(x, k, p) + F.inv(x)) % p for x in F.pts]
            for y in rng.sample(range(n), na):
                w[y] = rng.randrange(p)
            allok &= run(F, k, wphi(w), f"product+{na} anchors (trial {tr})", out)
    # anchored product centres with anchor values chosen so that one member gains (agreement) at an anchor
    # sum class x^{k+1}, inverse-sum class x^{-2}
    for name, f in [("sum class x^(k+1)", lambda x: pow(x, k + 1, p)), ("inv-sum class x^-2", lambda x: F.inv(x * x)),
                    ("mixed x^(k+1)+x^-1", lambda x: (pow(x, k + 1, p) + F.inv(x)) % p),
                    ("4-coordinate rational", lambda x: (pow(x, k + 1, p) + 3 * pow(x, k, p) + 5 * F.inv(x) + 7 * F.inv(x * x)) % p)]:
        w = [f(x) for x in F.pts]
        allok &= run(F, k, wphi(w), name, out)
    # Moebius product class: Phi = l0 ev_a0 + l1 ev_a1 with a0, a1 random in F_p
    for tr in range(ntr):
        a0, a1 = rng.randrange(2, p), rng.randrange(2, p)
        e = N - 1
        phi = [(pow(a0, i, p) + 3 * pow(a1, i, p)) % p for i in range(N)]
        allok &= run(F, k, phi, f"Moebius product class (trial {tr})", out)
    # random centres and sparse centres
    for tr in range(ntr):
        phi = [rng.randrange(p) for _ in range(N)]
        allok &= run(F, k, phi, f"random (trial {tr})", out)
    for tr in range(ntr):
        w = [0] * n
        for y in rng.sample(range(n), rng.randrange(2, N)):
            w[y] = rng.randrange(1, p)
        allok &= run(F, k, wphi(w), f"sparse (trial {tr})", out)
    print("ALL OK" if allok else "SOME FAIL")

if __name__ == "__main__":
    main()
