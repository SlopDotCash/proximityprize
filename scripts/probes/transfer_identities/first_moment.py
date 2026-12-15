"""First-moment (expected number) heuristics for accidental split pencils with three full fibres.

E_gen(n,d,p)  = T(n,d)/(2n) * p^{-(d-1)},  T = number of unordered triples of disjoint d-sets.
E_inv(n,d,p)  = (expected inversion-symmetric solutions per C) * (#C)   [odd d], as searched by mitm_inv:
              per C: binom(n/2-1-m, d) 2^d p^{-m},  #C = 2 binom(n/2-1, m),  m = (d-1)/2;
              each pencil is found twice (A and A^{-1}).
Asymptotics: with theta = d/n, log T ~ n H(theta), H = -3t ln t - (1-3t) ln(1-3t), so accidents are
expected iff p < p_crit(theta) ~ exp(H(theta)/theta), a constant independent of n.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from math import lgamma, log, exp, comb
import sys
sys.path.insert(0, __import__('os').path.dirname(__file__))
from pencil_lib import primes_1_mod

def logT(n, d):
    return lgamma(n + 1) - 3 * lgamma(d + 1) - lgamma(n - 3 * d + 1) - log(6)

def E_gen(n, d, p):
    return exp(logT(n, d) - log(2 * n) - (d - 1) * log(p))

def E_inv(n, d, p):
    m = (d - 1) // 2
    if m + d > n // 2 - 1:
        return 0.0
    return comb(n // 2 - 1 - m, d) * 2**d * comb(n // 2 - 1, m) * 2 / p**m / 2

def H(t):
    return -3 * t * log(t) - (1 - 3 * t) * log(1 - 3 * t)

if __name__ == "__main__":
    for t in (1 / 6, 0.2, 0.234, 0.25, 0.3, 1 / 3 - 1e-9):
        print("theta=%.3f  p_crit=exp(H/theta)=%.1f" % (t, exp(H(t) / t)))
    for n, ds in ((32, (5, 6, 7, 9, 10)), (64, (11, 13, 14, 15, 21)), (128, (11, 22, 23, 30, 31)),
                  (256, (43, 62, 63)), (512, (86, 126, 127)), (1024, (171, 254, 255))):
        ps = primes_1_mod(n, n + 1, 40 * n)[:4]
        for d in ds:
            row = ["n=%d d=%d" % (n, d)]
            for p in ps:
                e = E_gen(n, d, p)
                ei = E_inv(n, d, p) if d % 2 else float('nan')
                row.append("p=%d: gen %.3g inv %.3g" % (p, e, ei))
            print(" | ".join(row))


def E_inv_even(n, d, p):
    """Even d, inversion-symmetric family with both fixed points +-1 in C (mitm_inv2 mode 1):
    m = (d-2)/2 pairs in C, conditions m; each pencil found twice (A and A^{-1})."""
    m = (d - 2) // 2
    if m + d > n // 2 - 1:
        return 0.0
    return comb(n // 2 - 1 - m, d) * 2**d * comb(n // 2 - 1, m) / p**m / 2
