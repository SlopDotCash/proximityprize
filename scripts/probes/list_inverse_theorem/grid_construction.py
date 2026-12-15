#!/usr/bin/env python3
"""Grid construction for k = 2 on mu_n with n = h*s: centre w(zeta^m) = zeta^{m mod s'} type pullbacks.
Here: n = 16, w(zeta^m) = zeta^(m mod 4).  Codewords: the constants zeta^i (agreement = coset zeta^i mu_4) and the
lines zeta^(-4j) x (agreement = {zeta^(4j), ..., zeta^(4j+3)}).  Exact list at agreement >= t, apolar structure,
in two primes; plus a few variants (other block partitions)."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from itertools import combinations
from pgtools import Fld, P62, P61, structure
from analyze_k2_configs import exact_list_lines
for p in (P62, P61):
    F = Fld(p, 16)
    z = F.z
    w = [pow(z, m % 4, p) for m in range(16)]
    for t in (3, 4, 5):
        L = exact_list_lines(F, w, t)
        print(f"p={'p62' if p == P62 else 'p61'} t={t}: exact list {len(L)}; agreement sizes {sorted(len(v) for v in L.values())}")
    phi = F.phi_from_w(w, 2)
    print("   apolar structure at r=2:", structure(F, phi, 2, 2), " syndrome support:", [i for i, v in enumerate(phi) if v])
    L = exact_list_lines(F, w, 4)
    print("   agreement sets:", sorted(L.values()))
