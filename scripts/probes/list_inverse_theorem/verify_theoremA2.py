#!/usr/bin/env python3
"""Second battery for Theorem A: centres tuned to the most popular class of
  (a) Moebius product classes Phi = ev_{a0} + lam ev_{a1} (a0,a1 random / a0*a1 in G / a1 = -a0 / a0 in G),
  (b) sum-type classes Phi = ev_a + lam ev'_a (double root a; a random, a = 0, a = infinity, a^2 in G),
  (c) product + anchors where anchor values are set to make some members gain (r=2-type tuning).
Usage: verify_theoremA2.py k"""

import sys as _sys

if __name__ == "__main__":
    if len(_sys.argv) != 2:
        _sys.exit("usage: verify_theoremA2.py K")
    try:
        if not 1 <= int(_sys.argv[1]) < 16:
            raise ValueError
    except ValueError:
        _sys.exit("usage: verify_theoremA2.py K")

import sys, random
from itertools import combinations
from collections import Counter
from pgtools import Fld, P62
from verify_theoremA import run

def main():
    k = int(sys.argv[1]); n = 16
    F = Fld(P62, n); p = F.p; N = n - k; e = N - 1
    rng = random.Random(100 + k)
    out = sys.stdout; allok = True
    Ts = list(combinations(range(n), e))
    Zs = {T: F.locator(T) for T in Ts}
    def ev(a, d):   # ev_a on V_d as coefficient vector of length N (Phi(X^i) = a^i)
        return [pow(a, i, p) for i in range(N)]
    def evinf():
        v = [0] * N; v[e] = 1; return v
    def evd(a):     # derivative at a: Phi(X^i) = i a^{i-1}
        return [(i * pow(a, i - 1, p)) % p if i else 0 for i in range(N)]
    def best_b0(v0, v1, name):
        # Phi = v0 + lam v1 ; member iff v0(Z_T) + lam v1(Z_T) = 0 -> lam = -v0/v1
        cnt = Counter()
        for T in Ts:
            z = Zs[T]
            a = sum(c * v0[i] for i, c in enumerate(z)) % p
            b = sum(c * v1[i] for i, c in enumerate(z)) % p
            if b:
                cnt[(-a) * F.inv(b) % p] += 1
        lam, m = cnt.most_common(1)[0]
        phi = [(x + lam * y) % p for x, y in zip(v0, v1)]
        return run(F, k, phi, f"{name}: best class (pred {m})", out)
    for tr in range(2):
        a0, a1 = rng.randrange(2, p), rng.randrange(2, p)
        allok &= best_b0(ev(a0, e), ev(a1, e), f"Moebius random a0,a1 #{tr}")
        a0 = rng.randrange(2, p); a1 = F.pts[5] * F.inv(a0) % p
        allok &= best_b0(ev(a0, e), ev(a1, e), f"Moebius a0*a1=z^5 #{tr}")
        a0 = rng.randrange(2, p); a1 = (-a0) % p
        allok &= best_b0(ev(a0, e), ev(a1, e), f"Moebius a1=-a0 #{tr}")
        a0 = F.pts[rng.randrange(n)]; a1 = rng.randrange(2, p)
        allok &= best_b0(ev(a0, e), ev(a1, e), f"Moebius a0 in G #{tr}")
        a = rng.randrange(2, p)
        allok &= best_b0(ev(a, e), evd(a), f"sum-type double root random #{tr}")
    allok &= best_b0(ev(0, e), evd(0), "inverse-sum class (double root 0)")
    v = [0] * N; v[e - 1] = 1
    allok &= best_b0(evinf(), v, "sum class (double root inf)")
    a = pow(F.z, 1, p)  # a^2 = z^2 in G but a in G; use a square root of z (in mu_32 if available)
    if (p - 1) % 32 == 0:
        g = 3
        while True:
            z32 = pow(g, (p - 1) // 32, p)
            if pow(z32, 16, p) != 1: break
            g += 1
        allok &= best_b0(ev(z32, e), evd(z32), "sum-type double root a in mu_32 \\ mu_16")
        allok &= best_b0(ev(z32, e), ev(pow(z32, 3, p), e), "Moebius a0,a1 in mu_32 \\ mu_16 (a0 a1 in G)")
    # product + anchors tuned: choose anchor y and set w(y) to the most popular member value there
    w0 = [(pow(x, k, p) + F.inv(x)) % p for x in F.pts]
    for na in [1, 2]:
        w = list(w0)
        ys = rng.sample(range(n), na)
        for y in ys:
            # member codewords of the product class: c_A = (x^{k+1} + Z_A(0) - Z_A(x))/x with prod... use value histogram
            vals = Counter()
            for A in combinations([i for i in range(n) if i != y], k + 1):
                ZA = F.locator(A)
                if ZA[0] != (-1) % p * 0 + ZA[0]: pass
                # product-class membership: w0 = x^k + 1/x, member iff Z_A(0) = -1 * (-1)^{?}: test via value formula
                c0 = ZA[0]
                # codeword c_A(x) = (x^{k+1} + c0 - Z_A(x)) / x  is a member iff it has degree < k, i.e. c0 matches
                xv = F.pts[y]
                val = (pow(xv, k + 1, p) + c0 - F.evalp(ZA, xv)) * F.inv(xv) % p
                if (pow(xv, k, p) + F.inv(xv)) % p == 0: pass
                vals[(c0, val)] += 1
            # restrict to the class c0 = -1 (members of w0 have Z_A(0) = ? ): pick most popular (c0,val) with c0 = Z_A(0) of members
            # members of w0 = x^k + 1/x: x^{k+1}+1 - x c_A vanishes on A -> Z_A = x^{k+1} + 1 - x c_A -> Z_A(0) = 1
            best = max(((v, m) for (c0, v), m in vals.items() if c0 == 1), key=lambda t: t[1])
            w[y] = best[0]
        allok &= run(F, k, F.phi_from_w(w, k), f"product + {na} tuned anchors {ys}", out)
    print("ALL OK" if allok else "SOME FAIL")

if __name__ == "__main__":
    main()
