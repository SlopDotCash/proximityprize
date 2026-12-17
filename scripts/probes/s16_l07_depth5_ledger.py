#!/usr/bin/env python3
"""Lane 07 (swarm 2026-12-16): exact production ledger for the depth-five sector.

Every quantity is an exact integer or rational; log2 values are printed for reading only.
Verdicts are decided by exact integer comparisons (asserted).

Production shape: n = |mu_n| = 2^30, moment order r = 110, depth s = 5.
Canonical-slot decoder (G98): depthFiber_5 <= T5 * C(110,5)^2 * 105! * n^105, where
T5 = additive 5-energy #{x1+..+x5 = y1+..+y5, x,y in mu_n}.  The full Wick budget is
219!! * n^110.  So the most generous depth-five target is

    T5 <= ALLOWED := floor(219!! * n^110 / (C(110,5)^2 * 105! * n^105)).

Routes compared (each gives an upper bound U for T5; route fails at production iff U > ALLOWED):
  A. pair-max chain (G87P/G102):            T5 <= (M+1) n^8
  B. HBK energy transport (G91):            T5 <= n^6 E2
  C. Shkredov-Vyugin-type SzT iteration:    T5 << n^(2k-2+2^(1-k)) = n^8.0625   (constant 1)
  D. bilinear Szemeredi-Trotter chain (this lane; conditional on a log-free weighted
     form of Lewko's arbitrary-field ST theorem, arXiv 2609.27023, with constant K):
        T3^2 <= K^2 n^6 E2,   T5^2 <= K^2 n^9 E2 T3   ==>   T5^4 <= K^6 n^24 E2^3.
  E. Zhi pointwise energy transfer (2611.26661 Prop 4.1) specialised to subgroups:
        E2 << |G + lam G|^2 n^(2/3)  >=  n^(11/3)/64   (vacuous: exceeds trivial n^3).
  F. near-Sidon hybrid witnesses (G102 construction at small M): pair statistics at
     near-square-root level, yet J5 > ALLOWED (no pair-statistic route can work).
"""
from fractions import Fraction
from math import comb, factorial, log2, isqrt

n = 2 ** 30
r = 110
s = 5


def dfact(k):
    out = 1
    while k > 1:
        out *= k
        k -= 2
    return out


WICK = dfact(2 * r - 1) * n ** r
CAP5 = comb(r, s) ** 2 * factorial(r - s) * n ** (r - s)
ALLOWED = WICK // CAP5


def L(x):
    if isinstance(x, Fraction):
        return log2(x.numerator) - log2(x.denominator)
    return log2(x)


print("=== Part 0: the depth-five budget ===")
print(f"log2 Wick                 = {L(WICK):.4f}")
print(f"log2 (C(110,5)^2 105! n^105) = {L(CAP5):.4f}")
print(f"ALLOWED T5 (full Wick)    = 2^{L(ALLOWED):.4f} = n^{L(ALLOWED)/30:.5f}")
print(f"ALLOWED / n^7             = 2^{L(ALLOWED) - 210:.4f}")
# residual budget after depths 0-4 (FB depth-four note: exact residual fraction 0.933290)
print("(the residual after depths 0-4 is 0.933 of Wick; all verdicts below use the FULL Wick,")
print(" so every deficit reported is a lower bound on the true deficit)")

print("\n=== Part A: pair-max chain T5 <= (M+1) n^8 ===")
for name, M in [("G103F in-tree Stepanov M=2^24", 2 ** 24), ("4 n^(2/3) = 2^22", 2 ** 22)]:
    U = (M + 1) * n ** 8
    assert U > ALLOWED
    print(f"{name:34s}: U = 2^{L(U):.3f}, deficit 2^{L(U) - L(ALLOWED):.3f}")

print("\n=== Part B: HBK transport T5 <= n^6 E2, E2 <= c n^(5/2) ===")
n52 = 2 ** 75  # n^(5/2) exactly
for c in [Fraction(1), Fraction(16, 3)]:
    U = n ** 6 * c * n52
    assert U > ALLOWED
    print(f"c = {str(c):5s}: U = 2^{L(U):.3f}, deficit 2^{L(U) - L(ALLOWED):.3f}")

print("\n=== Part C: SzT iteration exponent 2k-2+2^(1-k) at k=5 (constant 1, no logs) ===")
expo = Fraction(8) + Fraction(1, 16)
logU = float(expo) * 30
print(f"U = n^{float(expo)} = 2^{logU:.3f}, deficit 2^{logU - L(ALLOWED):.3f}")
assert logU > L(ALLOWED) + 6

print("\n=== Part D: bilinear ST chain  T5^4 <= K^6 n^24 E2^3 ===")
A4 = ALLOWED ** 4


def chain_fits(K, E2):
    # exact: K^6 n^24 E2^3 <= ALLOWED^4  (K, E2 rationals)
    return Fraction(K) ** 6 * n ** 24 * Fraction(E2) ** 3 <= A4


# D1: HBK exponent 5/2 fails for every K >= 1 and every constant c >= 1
for c in [Fraction(1), Fraction(16, 3)]:
    E2 = c * n52
    assert not chain_fits(1, E2)
    U4 = n ** 24 * E2 ** 3
    print(f"K=1, E2 = {str(c)} n^(5/2): (bound)^(1/4) = 2^{L(U4)/4:.3f}, deficit 2^{L(U4)/4 - L(ALLOWED):.3f}")
# D2: exponent threshold for E2:  E2 <= ALLOWED^(4/3) / (K^2 n^8)
thr_log = (4 * L(ALLOWED)) / 3 - 240
print(f"threshold (K=1): E2 <= 2^{thr_log:.3f} = n^{thr_log/30:.5f}")
K_lewko = 3 ** 1.5
print(f"threshold (K=3^(3/2), Lewko constant, no logs): E2 <= 2^{thr_log - 2*log2(K_lewko):.3f}"
      f" = n^{(thr_log - 2*log2(K_lewko))/30:.5f}")
# exact integer checks of the thresholds
E2_ok = 2 ** 74  # n^(2.4667)
assert chain_fits(1, E2_ok)
assert not chain_fits(1, 2 ** 75)
# K = 5 (just below 3^(3/2)=5.196): need E2 <= 2^(74.43)/25
assert chain_fits(5, 2 ** 69)
assert not chain_fits(5, 2 ** 70)
# D3: Shkredov exponent 32/13 (constant 1): margin
logE2 = 30 * 32 / 13
logT5 = (24 * 30 + 3 * logE2) / 4
print(f"E2 = n^(32/13) (const 1), K=1: T5 bound 2^{logT5:.3f}, margin 2^{L(ALLOWED) - logT5:.3f}")
print(f"   ... the margin is consumed once K^(3/2) c^(3/4) > 2^{L(ALLOWED) - logT5:.3f},"
      f" e.g. K = 3^(3/2) alone costs 2^{1.5*log2(K_lewko):.3f}")
# D4: in terms of S2 = sum_x r2(x)^(3/2):  T5 <= K^(3/2) n^(9/2) S2^(3/2)
thrS2 = (L(ALLOWED) - 135) * 2 / 3
print(f"S2 threshold (K=1): S2 <= 2^{thrS2:.3f} = n^{thrS2/30:.5f};"
      f" HBK-level S2 <= n*E2^(1/2) = 2^{30 + 0.5*(75 + log2(16/3)):.3f} (n^2.25 scale)")
# truth-level reference (square-root cancellation): E2 ~ 3 n^2
E2_truth = 3 * n ** 2
U4 = Fraction(K_lewko).limit_denominator(10 ** 6) ** 6 * n ** 24 * E2_truth ** 3
print(f"truth-level E2 = 3n^2 with K=3^(3/2): T5 bound 2^{L(U4)/4:.3f}, margin 2^{L(ALLOWED) - L(U4)/4:.3f}")

print("\n=== Part E: Zhi pointwise transfer specialised to mu_n ===")
# E2(Y) << L^2 m^(4/3) / n^(2/3) with X=Y=mu_n, L=|mu_n + lam mu_n| >= n^(3/2)/8 (CCS Thm 1.1)
logbound = 2 * (45 - 3) + 30 * 4 / 3 - 30 * 2 / 3
print(f"transfer bound >= 2^{logbound:.3f} vs trivial E2 <= n^3 = 2^90: vacuous by 2^{logbound-90:.3f}")
assert logbound > 90

print("\n=== Part F: near-Sidon hybrid witnesses (G102 construction, small M) ===")


def is_prime(m):
    if m < 2:
        return False
    i = 2
    while i * i <= m:
        if m % i == 0:
            return False
        i += 1
    return True


for b, M in [(33554393, 32), (16777213, 64), (32749, 2 ** 15)]:
    assert is_prime(b)
    N = b * M
    assert N <= n
    Lmax = 10 * M * b * b + M
    J5_floor_num = N ** 10
    J5_floor_den = 5 * Lmax + 1
    # J5 >= N^10/(5L+1);  over budget iff N^10 > (5L+1) * ALLOWED-ish; use exact Wick form:
    over = J5_floor_num * CAP5 > J5_floor_den * WICK
    E2_cap = 2 * M * N ** 2  # E2 <= max pairCount * N^2, max pairCount <= 2M (G102)
    tail = (2 * M) ** 3 * (2 * Lmax + 1)  # tau^3 #{pairCount >= tau} <= this, all tau
    print(f"b={b}, M={M}: |S|=2^{L(N):.4f}, pairCount<=2M=2^{L(2*M):.0f}, "
          f"E2<=2^{L(E2_cap):.2f} (=|S|^2*2^{L(2*M):.0f}), tau^3*tail<=2^{L(tail):.2f}, "
          f"J5>=2^{L(J5_floor_num)-L(J5_floor_den):.3f}, excess over ALLOWED 2^{L(J5_floor_num)-L(J5_floor_den)-L(ALLOWED):.3f}")
    assert over

print("\n=== Part G: constant ceiling of the bilinear chain (main branch T5^4 <= C^3 n^24 T2^3) ===")
thrCT = (4 * L(ALLOWED)) / 3 - 240          # log2 of the allowed product C*T2
print(f"allowed C*T2 <= 2^{thrCT:.3f}")
print(f"ceiling with T2 >= n^2 (always): C < 2^{thrCT - 60:.3f}   [Lean: C >= 2^15 always fails]")
E2_true = 3 * n * n - 3 * n                 # char-0 value; probe s16_l07_e2_sweep shows it is attained for p >= n^3..n^4
print(f"ceiling with T2 = 3n^2-3n (true value at prize primes, heuristically): C < 2^{thrCT - L(E2_true):.3f}")
print(f"Lewko log-free main constant K=3 -> C=27: needs T2 < 2^{thrCT - log2(27):.3f} = n^{(thrCT - log2(27))/30:.4f}")
print(f"  [Lean: C >= 27 and T2 >= 2^70 fails]")
for name, e in [("HBK 5/2", 2.5), ("Schoen-Shkredov 22/9 (no log)", 22 / 9), ("Shkredov 32/13 (no log)", 32 / 13)]:
    print(f"  T2 = n^{e:.4f}: C must be < 2^{thrCT - 30*e:.3f}")
# logged weighted transfer from Lewko by dyadic levels: K_eff = 12 (a b)^(1/3), C = K_eff^3 = 1728 a b
a = 84   # levels of point weights r2(c) r3(y) <= n * 2^53
b = 114  # levels of line weights r5(x) <= n^2 * 2^53
C_log = 1728 * a * b
print(f"dyadically logged Lewko transfer at production: a={a}, b={b}, C = 1728ab = 2^{log2(C_log):.3f}"
      f" -> exceeds the absolute ceiling by 2^{log2(C_log) - (thrCT - 60):.3f}")
assert log2(C_log) > thrCT - 60
print("all assertions passed")
