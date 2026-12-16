#!/usr/bin/env python3
"""Theorem R1 bound, j-resolved (see list-inverse-theorem.md, Section 3).
For a non-rational centre with minimal anchor set J (|J| = j >= 1):
  L <= max(0, P_J * (1 - (j(e-j)-j)/nu_j)) + c*C(n,e-2)/nu_j + L2,
  nu_j = e(e-1-lambda_j)/2, lambda_j = min(j, e-j),  L2 <= C(n,k)/C(k+2,2),
  P_J <= P1 (j = 1), P2 (j >= 2), and P_J <= C(n-j, e-j) always (trivial).
c = 3 (involution lemma, computed n <= 256) or c = 5 (proved for all n = 2^nu).
Output: max_j B_j / P and whether it is < 1 (theorem bites: every centre with L >= P is a product class)."""
from math import comb
from fractions import Fraction
import sys
from inv_r1_bound import count_sum, count_sum_avoid0, p2_exact

def maxB(n, k, c, P, P1, P2):
    e = n - k - 1
    C = comb(n, e - 2)
    L2 = Fraction(comb(n, k), comb(k + 2, 2))
    best = Fraction(0)
    argj = None
    for j in range(1, e - 1):
        lam = min(j, e - j)
        nu = Fraction(e * (e - 1 - lam), 2)
        PJ = P1 if j == 1 else P2
        PJ = min(PJ, comb(n - j, e - j))
        coef = 1 - Fraction(j * (e - j) - j, 1) / nu
        B = max(Fraction(0), PJ * coef) + c * C / nu + L2
        if B > best:
            best, argj = B, j
    return best, argj

if __name__ == "__main__":
    # Refuse an NMAX below the first table row (n=8): it printed the
    # header alone and exited 0.  Extra arguments were dropped.
    if len(sys.argv) > 2:
        sys.exit("usage: inv_r1_bound2.py [NMAX]")
    if len(sys.argv) > 1 and not (sys.argv[1].isascii() and sys.argv[1].isdigit()):
        sys.exit("usage: inv_r1_bound2.py [NMAX]")
    try:
        nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 1024
    except ValueError:
        sys.exit(f"NMAX must be an integer, got {sys.argv[1]!r}")
    if nmax < 8:
        sys.exit(f"NMAX must be at least 8 (the first table row), got {nmax}")
    print(f"{'n':>6} {'rate':>5} {'c=3: maxB/P':>12} {'(j*)':>5} {'c=5: maxB/P':>12} {'(j*)':>5}")
    nu = 3
    while (1 << nu) <= nmax:
        n = 1 << nu
        for den in [2, 4, 8, 16]:
            k = n // den
            e = n - k - 1
            if k < 1 or e < 5:
                continue
            P = max(count_sum(n, e, r) for r in range(n))
            P1 = max(count_sum_avoid0(n, e - 1, r) for r in range(n))
            P2 = p2_exact(n, e)
            b3, j3 = maxB(n, k, 3, P, P1, P2)
            b5, j5 = maxB(n, k, 5, P, P1, P2)
            r3, r5 = b3 / P, b5 / P
            print(f"{n:>6} {('1/'+str(den)):>5} {float(r3):>12.4f} {j3:>5} {float(r5):>12.4f} {j5:>5}   {'c=3 bites' if r3 < 1 else ''} {'c=5 bites' if r5 < 1 else ''}")
            sys.stdout.flush()
        nu += 1
