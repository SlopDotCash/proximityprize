"""Standalone check of the PL(4) counterexample at n = 32, p = 10177 (note section 6.2).

A = {0,3,7,10}, B = {2,8,12,30}, C = {13,18,24,29} (exponents of g = 7318, of order 32 mod 10177).
Checks: p prime, g of order exactly 32; the locators are dependent over F_p
(Z_C = 706 Z_A + 9472 Z_B); they are NOT dependent over Z[zeta_32]; B lies in the even class; A is
not antipodally symmetric on the odd class (C is).  So Z_A/Z_C is constant on the 4 even points of B
while the parity lemma's conclusion fails.  Standard library only.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pencil_tools import is_prime, locator_p, char0_pencil, antipodal_on_class

n, p, g = 32, 10177, 7318
A, B, C = [0, 3, 7, 10], [2, 8, 12, 30], [13, 18, 24, 29]
assert is_prime(p) and (p - 1) % n == 0 and pow(g, n, p) == 1 and pow(g, n // 2, p) != 1
Z = {k: locator_p([pow(g, i, p) for i in S], p) for k, S in (("A", A), ("B", B), ("C", C))}
assert all((Z["C"][k] - 706 * Z["A"][k] - 9472 * Z["B"][k]) % p == 0 for k in range(5)), "not a pencil"
assert (706 + 9472) % p == 1
assert not char0_pencil(A, B, C, n), "unexpectedly a characteristic-0 pencil"
assert all(x % 2 == 0 for x in B)
assert not antipodal_on_class(A, n, 1)   # A is not antipodally symmetric on the odd class
assert antipodal_on_class(C, n, 1)       # (C happens to be)
# the ratio Z_A/Z_C at the points of B is constant
vals = {pow(g, b, p) for b in B}
ratios = set()
for x in vals:
    za = 1
    zc = 1
    for i in A:
        za = za * (x - pow(g, i, p)) % p
    for i in C:
        zc = zc * (x - pow(g, i, p)) % p
    ratios.add(za * pow(zc, p - 2, p) % p)
assert len(ratios) == 1
print("verified: F_10177 pencil on mu_32 with fibre B in the even class; A not antipodal on the odd "
      "class; Z_A/Z_C = %d on B; log p/log n = %.3f" % (ratios.pop(), __import__('math').log(p) / __import__('math').log(n)))
