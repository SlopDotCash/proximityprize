#!/usr/bin/env python3
"""Numerical evaluation of the agreement-(k+1) inverse bound (Theorem R1 of list-inverse-theorem.md).

For n = 2^nu, k = rho n, e = n-k-1:
  P   = max_c #{T in C(mu_n, e) : prod T = c}          (product-class maximum; exact, Ramanujan sums)
  P1  = max_c #{T in C(mu_n, e) : 1 in T, prod T = c} (full members of a one-anchor centre)
  NF  = 12 C(n, e-2) / (e (e-2))                       (non-full exact members, involution lemma)
  SH  = C(n, k) / C(k+2, 2)                            (short members: list at agreement k+2, packing)
Theorem R1: every non-rational centre has L <= P1 + NF + SH.  We report the ratio to P.
Exact class counts: subsets of Z/n with prescribed sum (n a power of two), via the formula
  #{j-subsets of Z/n, sum = r} = (1/n) sum_{d | gcd(n,j)} (-1)^{j + j/d} C(n/d, j/d) c_d(r)
and for subsets avoiding 0:  (1/n) sum_{d | n} (-1)^{j + floor(j/d)} C(n/d - 1, floor(j/d)) c_d(r),
both checked against a direct DP for small n.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: inv_r1_bound.py")

from math import comb, gcd
from fractions import Fraction
import sys

def ramanujan(d, r):
    # c_d(r) for d a power of two
    if d == 1:
        return 1
    if r % d == 0:
        return d // 2 * 1 if d == 1 else (d - d // 2)  # phi(d) = d/2
    if r % (d // 2) == 0:
        return -(d // 2)
    return 0

def phi2(d):
    return 1 if d == 1 else d // 2

def cram(d, r):
    # Ramanujan sum c_d(r) for d = 2^a: c_d(r) = phi(d) if d | r; -d/2 if d/2 | r but d not; else 0
    if d == 1:
        return 1
    if r % d == 0:
        return d // 2
    if r % (d // 2) == 0:
        return -(d // 2)
    return 0

def divisors2(n):
    d = 1
    out = []
    while d <= n:
        if n % d == 0:
            out.append(d)
        d *= 2
    return out

def count_sum(n, j, r):
    tot = 0
    for d in divisors2(n):
        if j % d:
            continue
        tot += (-1) ** (j + j // d) * comb(n // d, j // d) * cram(d, r)
    assert tot % n == 0
    return tot // n

def count_sum_avoid0(n, j, r):
    tot = 0
    for d in divisors2(n):
        tot += (-1) ** (j + j // d) * comb(n // d - 1, j // d) * cram(d, r)
    assert tot % n == 0
    return tot // n

def dp_check(n):
    # direct DP over subsets of Z/n: count[j][r]
    cnt = [[0] * n for _ in range(n + 1)]
    cnt[0][0] = 1
    for x in range(n):
        for j in range(n, 0, -1):
            for r in range(n):
                cnt[j][(r + x) % n] += cnt[j - 1][r]
    cnt0 = [[0] * n for _ in range(n + 1)]
    cnt0[0][0] = 1
    for x in range(1, n):
        for j in range(n, 0, -1):
            for r in range(n):
                cnt0[j][(r + x) % n] += cnt0[j - 1][r]
    for j in range(n + 1):
        for r in range(n):
            assert cnt[j][r] == count_sum(n, j, r), (n, j, r)
            assert cnt0[j][r] == count_sum_avoid0(n, j, r), (n, j, r)

def bounds(n, k):
    e = n - k - 1
    P = max(count_sum(n, e, r) for r in range(n))
    # T contains 1 (exponent 0): T \ {1} is an (e-1)-subset of Z/n - {0}
    P1 = max(count_sum_avoid0(n, e - 1, r) for r in range(n))
    NF = Fraction(12 * comb(n, e - 2), e * (e - 2))
    SH = Fraction(comb(n, k), comb(k + 2, 2))
    return P, P1, NF, SH

def p2_exact(n, e):
    """max over a != 0 and r of #{(e-2)-subsets of Z/n - {0, a} with sum r} (T contains exponents 0 and a).
    Multiplication by odd units permutes Z/n - {0}, so only a = 2^i matters.  Recursion
    N_j(r) = A0_j(r) - N_{j-1}(r - a), A0 = subsets avoiding 0 (Ramanujan formula), N_0 = [r = 0]."""
    best = 0
    a = 1
    while a < n:
        N = [1 if r == 0 else 0 for r in range(n)]
        for j in range(1, e - 1):
            N = [count_sum_avoid0(n, j, r) - N[(r - a) % n] for r in range(n)]
        best = max(best, max(N))
        a *= 2
    return best

def p2_bruteforce_check(n, e):
    best = 0
    for a in range(1, n // 2 + 1):
        cnt = [[0] * n for _ in range(e - 1)]
        cnt[0][0] = 1
        for x in range(1, n):
            if x == a:
                continue
            for j in range(e - 2, 0, -1):
                for r in range(n):
                    if cnt[j - 1][r]:
                        cnt[j][(r + x) % n] += cnt[j - 1][r]
        best = max(best, max(cnt[e - 2]))
    return best

def fmt(x):
    return f"{float(x):.4f}"

if __name__ == "__main__":
    for n in [8, 16, 32]:
        dp_check(n)
        for e in range(4, n - 1):
            assert p2_exact(n, e) == p2_bruteforce_check(n, e), (n, e)
    print("Ramanujan-sum class counts and the P2 recursion verified against DP for n = 8, 16, 32")
    print("Bound B(n,k) = max( P1 + 6C/(e(e-2)),  P2 + 12C/(e(e-2)) ) + SH,  C = C(n,e-2); theorem bites iff B < P")
    print(f"{'n':>6} {'rate':>5} {'log10 P':>9} {'P1/P':>8} {'P2/P':>8} {'6C/(e(e-2))/P':>14} {'SH/P':>10} {'B/P':>8}  bites?")
    for nu in range(3, 15):
        n = 1 << nu
        for den in [2, 4, 8, 16]:
            k = n // den
            e = n - k - 1
            if k < 1 or e < 4:
                continue
            P, P1, NF12, SH = bounds(n, k)
            NF6 = NF12 / 2
            P2 = p2_exact(n, e) if n <= 4096 else None
            if P2 is None:
                # upper bound P2 <= P1 * (e-1)/(n-1) * (1 + 1/n) heuristic is NOT used; use P2 <= P1 (valid)
                P2b = P1
            else:
                P2b = P2
            B = max(P1 + NF6, P2b + NF12) + SH
            r = Fraction(B, 1) / P
            print(f"{n:>6} {('1/'+str(den)):>5} {len(str(P))-1:>9} {fmt(Fraction(P1,P)):>8} {fmt(Fraction(P2b,P)):>8} {fmt(NF6/P):>14} {float(SH/P):>10.2e} {fmt(r):>8}  {'YES' if r < 1 else 'no'}{'' if P2 is not None else ' (P2<=P1 used)'}")
        sys.stdout.flush()
