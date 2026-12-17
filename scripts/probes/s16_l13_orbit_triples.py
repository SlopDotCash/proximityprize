#!/usr/bin/env python3
"""Lane 13 (swarm 2026-12-16): rotation-orbit triples.

For 3 | n and d = n/3, let A be a transversal of mu_n / mu_3 (one site from each coset of mu_3)
and zeta a primitive cube root of unity.  The triple (A, zeta A, zeta^2 A) partitions mu_n.
Because W_{zeta^j A}(x) = zeta^{j d} W_A(x / zeta^j), the three vanishing polynomials span the
same space as the three mu_3-isotypic components P_0, P_1, P_2 of W_A (P_j(zeta x) = zeta^j
P_j(x)), by a constant invertible change of basis; so the syzygy module, with its cofactor
degrees, is that of (P_0, P_1, P_2).

This script enumerates ALL such triples (3^d / 3 of them) for several n and tabulates
delta1 (least product degree of a nonzero syzygy), exact mod p, at two primes.  Some of the
middle-band occupants found by the exhaustive census `s16_l13_syz_census.c` at (n, d) = (24, 8)
are of this form (not all of them); this probe follows the family beyond the exhaustive range.
Columns: delta1, gap = 3d - 2 delta1, class (floor / near-balance / MIDDLE), count.

Determinant criterion (mode `det`, d = 8).  Write W_A = sum a_i x^i and M_A = [a_{3 i + j}]
(i, j = 0..2), the 3 x 3 matrix of coefficients arranged by residue of the exponent mod 3.  The
syzygy module of (P_0, P_1, P_2) is mu_3-graded, cofactors of degree <= 2 in the class
(x^2 U, x V, W) with constants U, V, W give a syzygy iff U Q_0 + V Q_1 + W Q_2 = 0 where
P_j = x^j Q_j(x^3), i.e. iff det M_A = 0; the other two classes force two of the Q_j to be
proportional.  So for a transversal A:  delta1 <= 10  iff  det M_A = 0  or two Q_j proportional.
The `det` mode checks  (delta1 <= 10)  ==  (det M_A = 0)  on all 2187 triples at several primes.

Usage: python3 s16_l13_orbit_triples.py [nmax]   |   python3 s16_l13_orbit_triples.py det
"""
import sys, itertools
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from s16_l13_pullback_check import is_prime, elt_of_order, wpoly, delta1

def run(n, p):
    d = n // 3
    g = elt_of_order(n, p)
    hist = {}
    # transversal: site i + d * c_i for i in range(d) (cosets of mu_3 are i + {0, d, 2d});
    # fix c_0 = 0 to count each orbit triple once
    for cs in itertools.product(range(3), repeat=d - 1):
        A = [0] + [i + 1 + d * c for i, c in enumerate(cs)]
        T = [[(a + d * j) % n for a in A] for j in range(3)]
        d1 = delta1([wpoly(S, g, p) for S in T], p)
        hist[d1] = hist.get(d1, 0) + 1
    return hist

def det_mode():
    n, d = 24, 8
    ok = True
    for p in (73, 97, 193, 1000033, 2147483497):
        g = elt_of_order(n, p)
        tot = sing = agree = 0
        for cs in itertools.product(range(3), repeat=d - 1):
            A = [0] + [i + 1 + d * c for i, c in enumerate(cs)]
            T = [[(a + d * j) % n for a in A] for j in range(3)]
            a = wpoly(A, g, p)  # coefficients a_0 .. a_8, low degree first
            assert len(a) == 9 and a[8] == 1
            M = [[a[3 * i + j] for j in range(3)] for i in range(3)]
            det = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
                   - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                   + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])) % p
            d1 = delta1([wpoly(S, g, p) for S in T], p)
            tot += 1; sing += (det == 0); agree += ((d1 <= 10) == (det == 0))
        ok &= (agree == tot)
        print(f"det criterion n=24 d=8 p={p}: triples={tot} det M_A=0: {sing} agree={agree}", flush=True)
    print("DET CRITERION:", "ALL AGREE" if ok else "MISMATCH")

def main():
    if len(sys.argv) > 1 and sys.argv[1] == "det":
        return det_mode()
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    for n in (12, 15, 18, 21, 24, 27, 30, 33, 36):
        if n > nmax: break
        d = n // 3; S = 3 * d
        ps = [next(q for q in range((10**6 // n) * n + 1, 10**7, n) if is_prime(q)),
              next(q for q in range(((2**31 - 2) // n) * n + 1, 0, -n) if is_prime(q))]
        for p in ps:
            h = run(n, p)
            row = []
            for d1 in sorted(h):
                cls = "floor" if d1 == d else ("MIDDLE" if d1 <= S // 2 - 2 else "near-balance")
                row.append(f"{d1}:{h[d1]}({cls},gap {S - 2*d1})")
            print(f"n={n} d={d} p={p} orbit triples={3**(d-1)} generic delta1={S//2}: " + " ".join(row), flush=True)

if __name__ == "__main__":
    main()
