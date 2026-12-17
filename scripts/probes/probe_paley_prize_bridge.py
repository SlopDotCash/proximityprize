#!/usr/bin/env python3
"""Arithmetic behind docs/research/proximity-gap/paley-prize-bridge.md.

Three checks, all deterministic.

1. Scale table.  For the sponsor windows (SponsorRegimeBracketV3/V4, n = 2^30,
   primes 2^254 <= p < 2^256) print, at both ends of each window, the excess
   r = N - e of agreements over k, the ratio r/n, the norm-descent threshold
   log2(2n)/(2 log2 p) of grand-challenge-theory.md section 5.2, and the
   exponent log n / log p that bounds the size of any subset of the domain.

2. Parseval obstruction.  For the monomial-centre list family the list size is
   a fibre size N(c) of the power-sum map T -> (p_1(T),...,p_r(T)) on e-subsets
   of mu_n.  Its Fourier coefficients E(lambda) satisfy
       mean_{lambda != 0} |E(lambda)|^2 >= C(n,e) (1 - C(n,e)/q^r).
   We print log2 of the right side at each window end (floating point via
   lgamma, with the comparison margin printed).

3. Small check.  For p = 17, 41, 97, 113, 193 and n = 8 or 16, e and r small, enumerate all e-subsets
   of mu_n, compute the fibres N(c) and the Fourier coefficients E(lambda)
   numerically, and verify Parseval  sum_lambda |E|^2 = q^r sum_c N(c)^2  and
   the mean inequality above.

Usage: python3 probe_paley_prize_bridge.py [--help]
"""
import cmath
import itertools
import math
import sys

N30 = 2 ** 30
# (rate denominator, list floor, ceiling) from grand-challenge-theory.md section 3
WINDOWS = [
    (2, 344_324_637, 524_288_001),
    (4, 590_526_858, 796_917_761),
    (8, 753_349_118, 931_135_489),
    (16, 859_955_370, 1_002_438_657),
]


def log2_binom(n, k):
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / math.log(2)


def scale_table():
    print("== 1. scale table (n = 2^30) ==")
    print("exponent log n / log p: p=2^254 -> %.5f, p=2^256 -> %.5f" % (30 / 254, 30 / 256))
    for lp in (254, 256):
        print("descent threshold r/n > log2(2n)/(2 log2 p) at log2 p = %d: %.5f" % (lp, 31 / (2 * lp)))
    print("pigeonhole threshold 2/log2 p at log2 p = 254: %.5f" % (2 / 254))
    print("rate  end      e            r = N-e       r/n      descent(2^254)?")
    for den, lo, hi in WINDOWS:
        k = N30 // den
        Ncheck = N30 - k
        for name, e in (("floor", lo), ("ceil", hi)):
            r = Ncheck - e
            print("1/%-3d %-6s %13d %13d  %.5f  %s" % (den, name, e, r, r / N30, r / N30 > 31 / 508))


def parseval_table():
    print("== 2. Parseval lower bound on mean |E(lambda)|^2, log2 ==")
    for den, lo, hi in WINDOWS:
        k = N30 // den
        Ncheck = N30 - k
        for name, e in (("floor", lo), ("ceil", hi)):
            r = Ncheck - e
            lc = log2_binom(N30, e)
            lqr = 254 * r  # q >= 2^254
            # C/q^r <= 2^(lc - lqr); report the margin
            margin = lqr - lc
            print("1/%-3d %-6s log2 C(n,e) = %.6e, log2 q^r >= %.6e, margin %.3e, "
                  "so sup|E| >= 2^%.4e  (budget 2^128)" % (den, name, lc, lqr, margin, lc / 2))
            assert margin > 10, "C(n,e) not below q^r"


def small_exact():
    print("== 3. exact small instances ==")
    cases = [(17, 8, 3, 2), (41, 8, 4, 2), (17, 16, 6, 2), (97, 16, 5, 1), (113, 16, 6, 1), (193, 16, 7, 1)]
    for p, n, e, r in cases:
        assert (p - 1) % n == 0
        g = next(x for x in range(2, p) if all(pow(x, (p - 1) // f, p) != 1
                                                 for f in set(_prime_factors(p - 1))))
        w = pow(g, (p - 1) // n, p)
        H = [pow(w, i, p) for i in range(n)]
        fib = {}
        for T in itertools.combinations(H, e):
            c = tuple(sum(pow(x, j, p) for x in T) % p for j in range(1, r + 1))
            fib[c] = fib.get(c, 0) + 1
        C = math.comb(n, e)
        sumN2 = sum(v * v for v in fib.values())
        maxN = max(fib.values())
        # Fourier coefficients E(lambda) = sum_T psi(lambda . c(T)) = sum_c N(c) psi(lambda.c)
        tot = 0.0
        supE = 0.0
        for lam in itertools.product(range(p), repeat=r):
            z = sum(v * cmath.exp(2j * math.pi * (sum(l * ci for l, ci in zip(lam, c)) % p) / p)
                    for c, v in fib.items())
            a = abs(z) ** 2
            tot += a
            if any(lam):
                supE = max(supE, abs(z))
        lhs = tot
        rhs = p ** r * sumN2
        assert abs(lhs - rhs) < 1e-6 * rhs, (lhs, rhs)
        mean_nz = (tot - C * C) / (p ** r - 1)
        bound = C * (1 - C / p ** r)
        assert mean_nz >= bound - 1e-6
        print("p=%d n=%d e=%d r=%d: C=%d maxN=%d sumN^2=%d mean|E|^2(nonzero)=%.2f >= %.2f, sup|E|=%.2f"
              % (p, n, e, r, C, maxN, sumN2, mean_nz, bound, supE))


def _prime_factors(m):
    f, d = [], 2
    while d * d <= m:
        while m % d == 0:
            f.append(d)
            m //= d
        d += 1
    if m > 1:
        f.append(m)
    return f


if __name__ == "__main__":
    if "--help" in sys.argv or "-h" in sys.argv:
        print(__doc__)
        sys.exit(0)
    scale_table()
    parseval_table()
    small_exact()
    print("ALL CHECKS PASSED")
