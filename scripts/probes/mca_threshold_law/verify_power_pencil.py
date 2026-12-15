"""Rate 1/2: three collinear heads on the power pencil X^{n/4} (fibres = three cosets of mu_{n/4}).
Quotient mu_4 (t = X^{n/4}), quotient degree 1, locator on <= n/4 - 2 sites of the fourth coset."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from head_lp import first_failure_fast, collinear_site, lp_capacity
n = 2 ** 30; k = n // 2; h = n // 4
sites = [collinear_site((0, 0, 'a')),      # t = 1  : heads 0,1 equal (P = 0)
         collinear_site((0, 'b', 0)),      # t = i  : heads 0,2 equal (Q = 0)
         collinear_site((0, 'c', 'c')),    # t = -1 : heads 1,2 equal (P = Q)
         collinear_site((0, 'u', 'v'))]    # t = -i : all distinct
Rmax = k - 2 - 1 * h
for e in (h, h + 1, h + 2, h + 10):
    v = lp_capacity(3, sites, h, n, Rmax, n - e - 1)
    print('e =', e, 'capacity', v, ' 3(e+1) =', 3 * (e + 1))
for B in (2 * h + 2, 3 * h + 5, 3 * h + 6, 4 * h):
    print('B =', B, 'first failure', first_failure_fast(3, sites, 4, n, k, B, Rmax=Rmax, lo=0))
