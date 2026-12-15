"""Referee re-computation of the numerical claims of the three reports (exact where possible)."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from math import lgamma, log, log2, comb, ceil, floor, exp
from fractions import Fraction

n = 2 ** 30
P1 = 2 ** 30 * (2 ** 128 + 192) + 1
P2 = 2 ** 30 * (2 * 2 ** 128 + 13) + 1
lp1, lp2 = log2(P1), log2(P2)
print(f'log2 P1 = {lp1:.4f}, log2 P2 = {lp2:.4f}')
for d in (2 ** 28 - 2, 2 ** 28 - 1):
    print(f'--- d = {d}')
    # TN Theorem 6
    log2V = (lgamma(n // 2 + 1) - 2 * lgamma(d + 1) - lgamma(n // 2 - 2 * d + 1)) / log(2)
    print(f'  log2 |V| (multinomial(n/2; d, d, rest)) = {log2V:.1f}  (n/2 - 18 = {n // 2 - 18})')
    print(f'  pigeonhole primes needed log2|V|/log2 p = {log2V / lp1:.4e}')
    for E, name in ((3 * 2 ** 28, '3D'), (36 * d, '36d')):
        print(f'  AM-GM primes needed (n/4) log2(E)/log2 p, E = {name}: {(n / 4) * log2(E) / lp1:.4e}')
    print(f'  uniform two-prime threshold (n/8) log2(36 d) = {(n / 8) * log2(36 * d):.4e}')
    print(f'  typical (n/4) log2(6d) = {(n / 4) * log2(6 * d):.4e}')
    # TN Prop 7: levels i with 6 binom(d, i) < p
    good = [i for i in range(1, 12) if 6 * comb(d, i) < P1]
    print(f'  levels with 6 binom(d,i) < P1: {good};  log2(6 binom(d,5)) = {log2(6 * comb(d, 5)):.2f},'
          f' log2 binom(d,6) = {log2(comb(d, 6)):.2f}')
    # TPC 4.2
    lo = (d - 1) * (3 * d - Fraction(2 * n, 3) - 2)
    hi = (d - 2) * (2 * d - 2)
    print(f'  branching window: {float(lo):.4e} <= sum delta_b <= {float(hi):.4e}')
    print(f'  weighted mean cycles >= (3d - 2n/3)/2 = {float((3 * d - Fraction(2 * n, 3)) / 2):.4f}')
    print(f'  component degree >= ceil((9d - 2n)/6) = {ceil(Fraction(9 * d - 2 * n, 6))};'
          f' max components = {(d - 1) // ceil(Fraction(9 * d - 2 * n, 6))}')
    # first moment (generic): log of multinomial(n; d,d,d,n-3d) - (d-1) ln p
    lm = lgamma(n + 1) - 3 * lgamma(d + 1) - lgamma(n - 3 * d + 1)
    print(f'  first moment ln E = {lm - (d - 1) * log(P1):.4e} (P1), {lm - (d - 1) * log(P2):.4e} (P2);'
          f' margin (d-1) ln p / ln multinomial = {(d - 1) * log(P1) / lm:.2f}')
    print(f'  bits per site (d-1) log2 p / n = {(d - 1) * lp1 / n:.3f}; counting threshold log2(multinomial)/n = {lm / log(2) / n:.3f}')
# TN Prop 4 / in-tree e_0 + e_inf bound
D = 2 ** 28
print('in-tree e0+einf bound (n/2) log2(3D)/log2 p =', (n / 2) * log2(3 * D) / lp1)
print('nu_+ in mu_4-coset subcase: e0+einf > (n/3) log2(36 d)/log2 p =', (n / 3) * log2(36 * (2 ** 28 - 2)) / lp1)
# Cor 6' and Remark 2'
for N in (16, 32, 64, 128, 256):
    dmax_old = max([dd for dd in range(1, N // 3 + 1) if (2 * dd + 1) * N / 2 < lp1], default=0)
    dmax_new = max([dd for dd in range(1, N // 3 + 1) if (2 * dd + 1) * N / 4 < lp1], default=0)
    dnu = max([dd for dd in range(1, N // 3 + 1) if (N / 4) * log2(36 * dd) < 2 * lp1], default=0)
    print(f'N={N}: all pencils lift for d <= {dmax_new} (TN p > 2^((2d+1)N/4)); old bound d <= {dmax_old};'
          f' nu_+ = 0 forced for d <= {dnu}   (3d <= N means d <= {N // 3})')
# TI p_crit
for th in (Fraction(1, 6), Fraction(1, 4)):
    t = float(th)
    H = -3 * t * log(t) - (1 - 3 * t) * log(1 - 3 * t)
    print(f'p_crit({th}) = exp(H/theta) = {exp(H / t):.2f}')
# TI hypothesis sets
print('certificate ratios: 449/64 =', 449 / 64, ' log 449/log 64 =', log(449) / log(64),
      ' 353/32 =', 353 / 32, ' log 353/log 32 =', log(353) / log(32), ' 193/64 =', 193 / 64)
# TI pigeonhole for unit relations: 3^(n/4) > (p-1)/n
for nu in range(6, 12):
    N = 2 ** nu
    print(f'N={N}: 3^(N/4) > (P1-1)/N ? {3 ** (N // 4) > (P1 - 1) // N}')
# TPC 4.1: k <= 2 + (2n-6)/(3d)
for frac, name in ((Fraction(1, 8), 'n/8'), (Fraction(1, 4), 'n/4'), (Fraction(1, 6), 'n/6')):
    dd = int(n * frac)
    print(f'TPC 4.1 at d = {name}: k <= {float(2 + Fraction(2 * n - 6, 3 * dd)):.4f}')
print('108^(1/3) =', 108 ** (1 / 3))
# kappa threshold at r < d-1: 27 d^3/(2 n^2 r)
for rr, name in ((n // 8, 'n/8'), (3 * n // 16, '3n/16'), (n // 4, 'n/4')):
    dd = n // 4
    print(f'kappa threshold for a component of degree r = {name} at d = n/4: {27 * dd ** 3 / (2 * n * n * rr):.4f}')
