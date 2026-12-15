#!/usr/bin/env python3
"""Check the extremal examples E1 (mu_8 involution) and E2 (mu_16 primitive quartics) directly in the
production fields F_P1, F_P2 (n = 2^30), with mu_8, mu_16 inside mu_{2^30}: the three locators are
linearly dependent (all 3x3 minors of the coefficient matrix vanish).  Pulling back by x^(2^27),
resp. x^(2^26), gives split pencils of degree exactly 2^28 = n/4 with three full fibres in mu_{2^30}.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import itertools

P1 = 2**30 * (2**128 + 192) + 1
P2 = 2**30 * (2 * 2**128 + 13) + 1

def is_probable_prime(p):
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if pow(a, p - 1, p) != 1:
            return False
    return True

def prim_root_of_order(N, p):
    for g in range(2, 1000):
        z = pow(g, (p - 1) // N, p)
        if pow(z, N // 2, p) != 1:
            return z
    raise ValueError

def locator(roots, p):
    c = [1]
    for r in roots:
        new = [0] * (len(c) + 1)
        for i, a in enumerate(c):
            new[i + 1] = (new[i + 1] + a) % p
            new[i] = (new[i] - a * r) % p
        c = new
    return c

def dependent(L, p):
    d1 = len(L[0])
    for cols in itertools.combinations(range(d1), 3):
        M = [[L[i][c] for c in cols] for i in range(3)]
        det = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
               - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
               + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])) % p
        if det:
            return False
    return True

examples = {
    "E1 mu_8 involution": (8, [(0, 1), (2, 6), (3, 4)]),
    "E2a mu_16 quartic": (16, [(0, 1, 2, 9), (3, 11, 12, 14), (4, 6, 7, 15)]),
    "E2b mu_16 quartic": (16, [(0, 1, 6, 9), (4, 7, 10, 15), (5, 8, 13, 14)]),
}
for name, p in (("P1", P1), ("P2", P2)):
    assert (p - 1) % 2**30 == 0 and is_probable_prime(p)
    for ex, (N, fibres) in examples.items():
        z = prim_root_of_order(N, p)
        L = [locator([pow(z, e, p) for e in f], p) for f in fibres]
        # every primitive N-th root (all Galois embeddings)
        ok_all = all(dependent([locator([pow(pow(z, k, p), e, p) for e in f], p) for f in fibres], p)
                     for k in range(1, N, 2))
        print(f"{name}: {ex}: dependent for the chosen root: {dependent(L, p)}; for all primitive roots: {ok_all}")
