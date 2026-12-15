"""Standalone check of new F_p certificates found by the censuses of this note.

(32, 6, 1153): four classes of split pencils of degree 6 = n/4 - 2 with three full fibres on mu_32,
none of them an x^2-pullback, at a prime with p > n^2 (log p / log n = 2.03).  Over C every degree-6
pencil on mu_32 is antipodal, so these violate the antipodal dichotomy at a production shape
(3d = 18 > 16 = n/2) above n^2.  The published certificates stop at p = 449.
(32, 4, 10177): see pl4_certificate.py.
Checks for each class: p prime, g of order exactly n; disjoint d-sets; F_p dependence; no
Z[zeta_n] dependence; no fibre antipodal; fibres not in one coset of mu_{n/2}.  Standard library only.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pencil_tools import is_prime, fp_pencil, char0_pencil, antipodal

CERTS = [
    (32, 1153, 286, [0, 1, 2, 3, 12, 23], [4, 7, 11, 24, 28, 31], [9, 14, 15, 20, 21, 26]),
    (32, 1153, 286, [0, 1, 7, 10, 24, 25], [3, 4, 18, 21, 27, 28], [9, 11, 14, 17, 19, 30]),
    (32, 1153, 286, [0, 1, 8, 13, 19, 22], [2, 9, 10, 20, 23, 29], [5, 15, 17, 21, 25, 27]),
    (32, 1153, 286, [0, 2, 5, 12, 22, 29], [4, 10, 15, 19, 24, 30], [6, 8, 13, 21, 26, 28]),
]


def main():
    out = []
    for (n, p, g, A, B, C) in CERTS:
        d = len(A)
        assert is_prime(p) and (p - 1) % n == 0 and pow(g, n, p) == 1 and pow(g, n // 2, p) != 1
        assert len(B) == d == len(C) and not (set(A) & set(B) or set(A) & set(C) or set(B) & set(C))
        ab = fp_pencil(n, p, g, A, B, C)
        assert ab is not None
        assert not char0_pencil(A, B, C, n)
        assert not any(antipodal(S, n) for S in (A, B, C))
        assert len({x % 2 for x in A + B + C}) == 2
        out.append("n=%d d=%d p=%d g=%d (log p/log n = %.3f): F_p pencil Z_C = %d Z_A + %d Z_B, not a char-0 pencil, "
                   "no antipodal fibre: A=%s B=%s C=%s" % (n, d, p, g, math.log(p) / math.log(n), ab[0], ab[1], A, B, C))
    text = "\n".join(out)
    print(text)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "new_certificates.out"), "w") as f:
        f.write(text + "\n")


if __name__ == "__main__":
    main()
