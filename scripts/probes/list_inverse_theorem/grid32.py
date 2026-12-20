#!/usr/bin/env python3
"""Grid construction on mu_32, k = 2: w(zeta^m) = zeta^(m mod a), a in {4, 8}; exact list at agreement 3..8."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from itertools import combinations
from pgtools import Fld, P62
F = Fld(P62, 32); p = F.p; z = F.z
def exact_list_lines32(w, T):
    found = {}
    for i, j in combinations(range(32), 2):
        xi, xj = F.pts[i], F.pts[j]
        b = (w[j] - w[i]) * F.inv(xj - xi) % p
        a = (w[i] - b * xi) % p
        agr = tuple(m for m in range(32) if (a + b * F.pts[m]) % p == w[m])
        if len(agr) >= T: found[(a, b)] = agr
    return found
for a in (4, 8):
    w = [pow(z, m % a, p) for m in range(32)]
    for T in (3, 4, 5, 8):
        L = exact_list_lines32(w, T)
        print(f"mu_32, a={a}: agreement >= {T}: exact list {len(L)}, agreement sizes {sorted(len(v) for v in L.values())}")
