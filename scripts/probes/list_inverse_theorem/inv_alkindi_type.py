#!/usr/bin/env python3
"""Apolar type of the reserved (Al Kindi) family R(s) and the pullback U(s) on mu_16 (h = 2)."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from itertools import combinations
from collections import Counter
from inv_census_lib import Census
n, h = 16, 2
for k in (4, 8):
    C = Census(n, k); P = C.p; m = k // h; s = n // h
    pts = C.pts
    # quotient labels: y = x^2 ; fibre of label index i (y = z^(2i)) is {x : x^2 = y}
    lab = lambda j: (2 * j) % n        # index of x^2 in terms of z-exponent
    # reserved label y0 = 1 (exponent 0): fibre {z^0, z^8}; H = X - 1 (vanishes at z^0)
    # choose product class of 3-subsets... (m+1)-subsets T of labels != 0 with fixed product
    labels = [2 * i for i in range(1, s)]   # exponents of y in mu_n (even exponents), excluding 0
    cls = Counter()
    for T in combinations(labels, m + 1):
        cls[sum(T) % n] += 1
    c_exp, size = cls.most_common(1)[0]
    c = pow(C.z, c_exp, P) * (1 if (m + 1) % 2 == 0 else 1) % P
    # product of y's = z^{c_exp}; constant term of L_T(Y) = (-1)^{m+1} prod y
    c0 = (pow(-1, m + 1, P) * pow(C.z, c_exp, P)) % P
    # centre on unreserved fibres: H(x) (Y^m + cc/Y) with cc chosen so that Y^{m+1} + cc - L_T(Y) vanishes at Y=0: cc = L_T(0) = c0
    w = []
    for j, x in enumerate(pts):
        Y = x * x % P
        if lab(j) == 0:      # reserved fibre
            w.append(0 if j == 0 else 12345)   # H vanishes at x = 1; arbitrary value at x = -1
        else:
            Hx = (x - 1) % P
            w.append(Hx * ((pow(Y, m, P) + c0 * pow(Y, P - 2, P)) % P) % P)
    r = 2 * h - 1
    L = C.list_size(w, k + r)
    print(f"R(8) reserved family at (16,{k}), agreement k+{r}: predicted {size}, exact list {L}, apolar {C.apolar(w, r)}")
    # pullback U(8): centre Y^m + c0'/Y at agreement k + h
    cls2 = Counter()
    for T in combinations([2 * i for i in range(s)], m + 1):
        cls2[sum(T) % n] += 1
    ce, sz = cls2.most_common(1)[0]
    c0b = (pow(-1, m + 1, P) * pow(C.z, ce, P)) % P
    w2 = [((pow(x * x % P, m, P) + c0b * pow(x * x % P, P - 2, P)) % P) for x in pts]
    print(f"U(8) pullback at (16,{k}), agreement k+{h}: predicted {sz}, exact list {C.list_size(w2, k + h)}, apolar {C.apolar(w2, h)}")
