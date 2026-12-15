#!/usr/bin/env python3
"""Numbers behind the heuristic count in p1-mca-half-four-word.md, section 4 (CONJECTURED part).

Expected number of three-split pencils of degree d on mu_n inside F_p is modelled as
  (#unordered triples of pairwise disjoint d-subsets of mu_n) / p^(d-1),
since three monic locators lie in one pencil iff their 3 x (d+1) coefficient matrix has rank 2,
which is d - 1 conditions. Prints log2 of the count at production size and the small controls.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from math import lgamma, log, log2, factorial

def log2_multinomial_triples(n, d):
    # log2( n! / (d!^3 (n-3d)!) / 3! )
    ln = lgamma(n + 1) - 3 * lgamma(d + 1) - lgamma(n - 3 * d + 1) - log(6)
    return ln / log(2)

P1 = 2**30 * (2**128 + 192) + 1
n, d = 2**30, 2**28 - 1
a = log2_multinomial_triples(n, d)
b = (d - 1) * log2(P1)
print(f"production: log2(#triples) = {a:.6e} = {a / 2**30:.4f} * 2^30")
print(f"            log2(P1^(d-1)) = {b:.6e} = {b / 2**30:.4f} * 2^30")
print(f"            log2(expected) = {(a - b) / 2**30:.4f} * 2^30")
tri = factorial(16) // (factorial(5) ** 3 * factorial(1)) // 6
print(f"n=16, d=5: {tri} unordered disjoint triples")
for p in (17, 97, 30011):
    print(f"   p={p}: expected {tri / p**4:.3g}")
