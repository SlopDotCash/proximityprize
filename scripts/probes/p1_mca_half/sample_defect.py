#!/usr/bin/env python3
"""Sample random disjoint triples of m-subsets of Z/n; tabulate the odd part of the pencil-defect
norm gcd and its largest prime factor (= largest prime p = 1 mod n at which that triple admits a
three-fibre pencil).  Tests whether large admitting primes occur.  Run with python3 -I.

usage: sample_defect.py n m count [seed]
"""
import sys, random
from sympy import symbols, Poly, resultant, cyclotomic_poly, gcd, factorint

def main():
    n, m, count = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    random.seed(seed)
    z = symbols("z")
    phi = Poly(cyclotomic_poly(n, z), z)

    def zpow(k):
        return Poly(z, z) ** (k % n) % phi

    def locator(S):
        coeffs = [Poly(1, z)]
        for s in S:
            zs = zpow(s)
            new = [Poly(0, z) for _ in range(len(coeffs) + 1)]
            for i, c in enumerate(coeffs):
                new[i] = (new[i] - (c * zs) % phi) % phi
                new[i + 1] = (new[i + 1] + c) % phi
            coeffs = new
        return coeffs

    def norm(elt):
        if elt.is_zero:
            return 0
        return abs(int(resultant(phi.as_expr(), elt.as_expr(), z)))

    def defect_gcd(Z, P, V):
        LZ, LP, LV = (locator(S) for S in (Z, P, V))
        d1 = [(LZ[i] - LP[i]) % phi for i in range(m + 1)]
        d2 = [(LV[i] - LP[i]) % phi for i in range(m + 1)]
        g = 0
        for i in range(m + 1):
            for j in range(i + 1, m + 1):
                delta = (d1[i] * d2[j] - d1[j] * d2[i]) % phi
                g = gcd(g, norm(delta))
        return int(g)

    def odd_part(x):
        while x % 2 == 0 and x > 0:
            x //= 2
        return x

    maxprime = 0
    hist = {}
    big = []
    for t in range(count):
        pts = random.sample(range(n), 3 * m)
        Z, P, V = pts[:m], pts[m:2*m], pts[2*m:]
        g = defect_gcd(Z, P, V)
        od = odd_part(g)
        if od <= 1:
            hist["1"] = hist.get("1", 0) + 1
            continue
        fac = factorint(od)
        lp = max(fac)
        maxprime = max(maxprime, lp)
        admit = sorted(q for q in fac if (q - 1) % n == 0)
        key = "x".join("%d^%d" % (q, e) for q, e in sorted(fac.items()))
        hist[key] = hist.get(key, 0) + 1
        if admit and max(admit) > 300:
            big.append((max(admit), Z, P, V, fac))
    print(f"n={n} m={m} count={count} seed={seed}")
    print(f"largest prime factor of any odd part: {maxprime}")
    print(f"triples with an admitting prime (=1 mod n) > 300: {len(big)}")
    for b in big[:10]:
        print("   admit", b[0], "fac", b[4])
    print("odd-part factorization histogram (top 15):")
    for k, v in sorted(hist.items(), key=lambda kv: -kv[1])[:15]:
        print(f"   {v:5d}  {k}")

if __name__ == "__main__":
    main()
