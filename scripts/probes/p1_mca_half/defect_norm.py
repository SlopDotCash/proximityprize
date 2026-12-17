#!/usr/bin/env python3
"""Cyclotomic pencil-defect norm for a three-fibre configuration on mu_n.

For disjoint exponent sets Z,P,V of mu_n, the monic degree-m locators L_Z,L_P,L_V have
coefficients in Z[zeta_n].  The three-fibre pencil condition is rank(2x(m) matrix with rows
L_Z-L_P and L_V-L_P) <= 1, i.e. every 2x2 minor delta_{ij} in Z[zeta_n] vanishes.  Over C the
minors are not all zero (char-0 exclusion for odd part > 3).  A prime p admits the configuration
iff a prime above p divides every minor, hence p | gcd_ij N(delta_ij).  This script computes that
gcd of integer norms and factors it: its prime divisors are exactly the primes (p = 1 mod n) that
could admit THIS configuration.  Run with -I.

usage: defect_norm.py n  Z... / P... / V...
"""
import sys
from sympy import symbols, Poly, resultant, cyclotomic_poly, gcd, factorint, ZZ

def main():
    args = sys.argv[1:]
    n = int(args[0])
    groups, cur = [], []
    for t in args[1:]:
        if t == "/":
            groups.append(cur); cur = []
        else:
            cur.append(int(t))
    groups.append(cur)
    Z, P, V = groups
    x, z = symbols("x z")
    phi = Poly(cyclotomic_poly(n, z), z)  # minimal polynomial of zeta_n

    def zpow(k):
        # zeta^k reduced mod phi(z), as a Poly in z
        return Poly(z, z) ** (k % n) % phi

    def locator(S):
        # product over s in S of (x - zeta^s), coefficients reduced in Z[z]/phi
        res = Poly(1, x, domain=phi.domain if False else "QQ")
        coeffs = [Poly(1, z)]  # coefficient list (in z) of the x-polynomial, low to high
        for s in S:
            zs = zpow(s)
            new = [Poly(0, z) for _ in range(len(coeffs) + 1)]
            for i, c in enumerate(coeffs):
                new[i] = (new[i] - (c * zs) % phi) % phi
                new[i + 1] = (new[i + 1] + c) % phi
            coeffs = new
        return coeffs  # length m+1, monic (top coeff 1)

    m = len(Z)
    LZ, LP, LV = (locator(S) for S in (Z, P, V))
    d1 = [(LZ[i] - LP[i]) % phi for i in range(m + 1)]   # degree-m leading cancels -> index m is 0
    d2 = [(LV[i] - LP[i]) % phi for i in range(m + 1)]

    def norm(elt):
        # norm to Q of an element of Z[zeta_n], elt a Poly in z of degree < deg(phi)
        if elt == 0 or elt.is_zero:
            return 0
        r = resultant(phi.as_expr(), elt.as_expr(), z)
        return int(r)

    norms = []
    for i in range(m + 1):
        for j in range(i + 1, m + 1):
            delta = (d1[i] * d2[j] - d1[j] * d2[i]) % phi
            Nd = norm(delta)
            if Nd != 0:
                norms.append(abs(Nd))
    if not norms:
        print("all minors vanish in Z[zeta] -> configuration exists over C (odd part <= 3)")
        return
    g = 0
    for nv in norms:
        g = gcd(g, nv)
    g = int(g)
    print(f"n={n} m={m}: {len(norms)} nonzero minor norms")
    print(f"gcd of minor norms = {g}")
    if g:
        fac = factorint(g)
        print(f"factorization: {fac}")
        print(f"prime divisors = 1 mod n: {sorted(q for q in fac if (q-1) % n == 0)}")

if __name__ == "__main__":
    main()
