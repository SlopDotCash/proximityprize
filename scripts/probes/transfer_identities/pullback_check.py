"""Pull back the (64, 11, 257) certificate along x -> x^k (k = 2, 4) to mu_128 and mu_256 in F_257
(mu_256 = F_257^*).  The pulled-back triples are F_257 split pencils with three full fibres of
degree 22 and 44 (odd part 11; none exist over C), globally antipodal (they descend).
Checks the F_p pencil property directly; char-0 failure is inherited (Z_{A'}(X) = Z_A(X^k) over C)
and is re-checked directly for n = 128.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from certificates import locator_p, char0_dependent
p = 257
A = [1, 11, 15, 28, 39, 40, 43, 44, 47, 51, 52]
B = [12, 13, 17, 20, 21, 24, 25, 36, 49, 53, 63]
C = [0, 2, 6, 7, 18, 23, 41, 46, 57, 58, 62]
for k, check0 in ((2, True), (4, False)):
    n = 64 * k
    g = pow(3, 256 // n, p)          # 3 is a primitive root mod 257; g^(n/64)... g_64 = g^k = 81
    assert pow(g, k, p) == 81 and pow(g, n // 2, p) != 1
    lift = lambda S: sorted(i for i in range(n) if i % 64 in S)
    A2, B2, C2 = lift(A), lift(B), lift(C)
    d = len(A2)
    pts = [pow(g, i, p) for i in range(n)]
    ZA, ZB, ZC = (locator_p([pts[i] for i in S], p) for S in (A2, B2, C2))
    U = [(ZB[j] - ZA[j]) % p for j in range(d + 1)]
    V = [(ZC[j] - ZA[j]) % p for j in range(d + 1)]
    t = max(j for j in range(d) if U[j])
    beta = V[t] * pow(U[t], p - 2, p) % p
    dep = all((V[j] - beta * U[j]) % p == 0 for j in range(d + 1))
    anti = [all((s + n // 2) % n in S for s in S) for S in (A2, B2, C2)]
    c0 = char0_dependent(A2, B2, C2, n) if check0 else "inherited False"
    print("n=%d d=%d p=%d: F_p pencil %s, antipodal %s, char-0 pencil %s, d/n = %.3f" % (n, d, p, dep, anti, c0, d / n))
