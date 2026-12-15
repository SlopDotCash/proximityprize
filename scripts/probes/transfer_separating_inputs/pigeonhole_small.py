"""Small exact instance of the pigeonhole refutation of PL (note section 5.2).

n = 32, p = 97 (and 193): T = s points of the even class; supports = choose j of the M = n/4
antipodal pairs of the odd class with one orientation each.  Two supports with the same tuple of
normalised locator values on T give, after cancelling common sites, disjoint nonempty antipode-free
A, B of equal size whose ratio is constant on T: a PL(s) counterexample.  The script finds such a
collision for the largest s it can and verifies the counterexample.  Standard library only.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pencil_tools import gen_mu, antipodal_on_class


def run(n, p, s, j):
    g = gen_mu(n, p)
    pts = [pow(g, i, p) for i in range(n)]
    T = [2 * t for t in range(s)]                       # s even exponents
    pairs = [(o, o + n // 2) for o in range(1, n // 2, 2)]  # odd antipodal pairs
    seen = {}
    for chosen in itertools.combinations(range(len(pairs)), j):
        for orient in itertools.product((0, 1), repeat=j):
            U = tuple(sorted(pairs[c][o] for c, o in zip(chosen, orient)))
            vals = []
            for t in T:
                v = 1
                for u in U:
                    v = v * (pts[t] - pts[u]) % p
                vals.append(v)
            inv0 = pow(vals[0], p - 2, p)
            key = tuple(v * inv0 % p for v in vals[1:])
            if key in seen:
                V = seen[key]
                A = sorted(set(U) - set(V))
                B = sorted(set(V) - set(U))
                # verify: ratio Z_A/Z_B constant on T, A,B antipode-free and nonempty
                r = set()
                for t in T:
                    za = zb = 1
                    for a in A:
                        za = za * (pts[t] - pts[a]) % p
                    for b in B:
                        zb = zb * (pts[t] - pts[b]) % p
                    r.add(za * pow(zb, p - 2, p) % p)
                assert len(r) == 1 and A and len(A) == len(B)
                assert not antipodal_on_class(A, n, 1) or not antipodal_on_class(B, n, 1)
                return A, B, T
            seen[key] = U
    return None


if __name__ == "__main__":
    # (s = 3: 1120 supports against 96^2 or 192^2 tuples, so birthday collisions must occur)
    for (n, p, s, j) in ((32, 97, 3, 4), (32, 193, 3, 4), (32, 97, 4, 5)):
        res = run(n, p, s, j)
        print("n=%d p=%d s=%d j=%d:" % (n, p, s, j), "counterexample A=%s B=%s on T=%s" % res if res else "no collision")
