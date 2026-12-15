"""Candidate separating invariants evaluated on the eight F_p certificates of transfer-identities.md.

For each certificate (n, d, p, g, A, B, C) this script checks the pencil in F_p and reports:
  * v2(p-1) and log p / log n (inputs (c) and size);
  * parity counts (even, odd) of every fibre and the violation indices of the parity-lemma
    hypotheses PL(m) / PL*(k) used in the conditional reduction (note section 5);
  * the hypotheses of the reduction at this (n, d): m = floor(n/6)+1, k = d+1-m, and which of them
    the certificate violates (it must violate one, since it is not an x^2 pullback);
  * antipodal type counts and the antipodal cross-Wronskian bound (same-fibre pairs <= d-1);
  * the characteristic-0 2-adic (place above 2) identity derived from (I1): for x in A,
        V_CB(x) = sum_{c in C} 2^{v2(x-c)} - sum_{b in B} 2^{v2(x-b)}   must be constant (= v(beta)),
    and the same with the roles permuted.  The script reports whether it holds.
  * Case I/II and (e_0, e_inf).
Run: python3 certificates_invariants.py   (writes certificates_invariants.out)
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pencil_tools import (fp_pencil, char0_pencil, v2, parity_counts, pl_violation, antipodal,
                          ramification)

CERTS = [
    (64, 193, 125, [6, 14, 18, 20, 27, 36, 38, 41, 45, 49, 62], [2, 15, 19, 23, 26, 28, 37, 44, 46, 50, 58],
     [0, 4, 10, 11, 13, 30, 34, 51, 53, 54, 60]),
    (64, 257, 81, [1, 11, 15, 28, 39, 40, 43, 44, 47, 51, 52], [12, 13, 17, 20, 21, 24, 25, 36, 49, 53, 63],
     [0, 2, 6, 7, 18, 23, 41, 46, 57, 58, 62]),
    (64, 449, 391, [5, 16, 19, 20, 21, 26, 27, 49, 53, 55, 62], [2, 9, 11, 15, 37, 38, 43, 44, 45, 48, 59],
     [1, 8, 12, 25, 29, 32, 35, 39, 52, 56, 63]),
    (64, 193, 125, [1, 6, 11, 18, 19, 20, 21, 27, 28, 35, 50, 55, 60, 62],
     [2, 4, 9, 14, 29, 36, 37, 43, 44, 45, 46, 53, 58, 63], [0, 3, 8, 13, 16, 23, 24, 32, 40, 41, 48, 51, 56, 61]),
    (32, 193, 185, [0, 3, 7, 10, 11, 12, 16], [14, 18, 19, 20, 23, 27, 30], [1, 2, 9, 21, 28, 29, 31]),
    (32, 257, 136, [0, 4, 6, 8, 10, 12, 16], [2, 5, 7, 15, 17, 19, 26], [1, 9, 11, 14, 22, 29, 31]),
    (32, 353, 294, [0, 2, 4, 12, 15, 21, 24], [1, 6, 9, 13, 20, 26, 28], [3, 8, 10, 16, 23, 27, 30]),
    (32, 97, 28, [6, 8, 10, 13, 15, 27], [5, 17, 19, 22, 24, 26], [0, 1, 4, 16, 28, 31]),
]


def two_adic_profile(Y, x, n):
    """sum_{y in Y} 2^{v2(x-y)}: the lambda-adic valuation of Z_Y(zeta^x) in Z[zeta_n], v(lambda)=1."""
    return sum(2 ** v2((x - y) % n) for y in Y)


def antipodal_types(T, n):
    lab = {}
    for i, S in enumerate(T):
        for x in S:
            lab[x] = i
    cnt = {}
    for x in range(n // 2):
        a, b = lab.get(x, 3), lab.get(x + n // 2, 3)
        key = tuple(sorted((a, b)))
        cnt[key] = cnt.get(key, 0) + 1
    return cnt


def main():
    out = []
    for (n, p, g, A, B, C) in CERTS:
        d = len(A)
        T = (A, B, C)
        ab = fp_pencil(n, p, g, A, B, C)
        assert ab is not None, "not an F_p pencil"
        assert not char0_pencil(A, B, C, n)
        m = n // 6 + 1
        k = d + 1 - m
        one, two = pl_violation(T, n)
        types = antipodal_types(T, n)
        same = sum(types.get((i, i), 0) for i in range(3))
        # 2-adic identity: for each tester S and other two (X, Y), x -> V_XY(x) constant on S?
        adic = []
        for i in range(3):
            S = T[i]
            X, Y = [T[j] for j in range(3) if j != i]
            vals = {two_adic_profile(X, x, n) - two_adic_profile(Y, x, n) for x in S}
            adic.append(len(vals))
        sA = sum(A) % n
        sB = sum(B) % n
        sC = sum(C) % n
        case = "I" if len({sA, sB, sC}) == 3 else ("II" if sA == sB == sC else "?")
        e0, einf = ramification(n, p, g, A, B, C)
        par = [parity_counts(S) for S in T]
        line = ("n=%d d=%d p=%d v2(p-1)=%d logp/logn=%.3f | parity %s | PL-viol one=%d two=%d | "
                "reduction m=%d k=%d -> violates %s | same-fibre antipodal pairs %d (bound d-1=%d) | "
                "2-adic identity distinct values per tester %s (1 = holds) | case %s e0=%d einf=%d"
                % (n, d, p, v2(p - 1), math.log(p) / math.log(n), par, one, two, m, k,
                   ("PL(m)" if one >= m else "") + (" PL*(k)" if two >= k else ""),
                   same, d - 1, adic, case, e0, einf))
        out.append(line)
        print(line)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificates_invariants.out"), "w") as f:
        f.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
