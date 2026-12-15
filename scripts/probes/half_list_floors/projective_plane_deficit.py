#!/usr/bin/env python3
"""Spectral near-tightness of the fourth-moment list criterion (SupportDeficitMatrix.fourth_matrix_bound).

D = A / sqrt(q) for the point-line incidence graph A of PG(2, q) (q prime) is symmetric, nonnegative,
zero-diagonal, has entries <= cap = 1/sqrt(q), spectrum {+-1, +-(q+1)/sqrt(q)}, and satisfies
x^T D x <= |x|^2 + eps (sum x)^2 with eps = ((q+1)/sqrt(q) - 1)/m.  Its rank(I - D) is m/2 + 1, one more than
the criterion's hypothesis 2 rank(I - D) <= m allows.  We print both sides of
m (1 - cap^2) <= 2 L (L-1) (L+1)^2, L = 1 + m eps.  (Heuristic evidence only; not a set system.)"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import numpy as np, itertools, math
def pg2(q):
    pts = []
    for x in itertools.product(range(q), repeat=3):
        if x == (0, 0, 0): continue
        # normalise: first nonzero coordinate = 1
        i = next(k for k in range(3) if x[k]); inv = pow(x[i], q - 2, q)
        y = tuple(c*inv % q for c in x)
        if y not in pts: pts.append(y)
    return pts
for q in [7, 11, 13, 17]:
    P = pg2(q); N = len(P)          # points; lines are the same set by duality
    inc = np.array([[1.0 if sum(a*b for a, b in zip(p, l)) % q == 0 else 0.0 for l in P] for p in P])
    m = 2*N
    A = np.zeros((m, m)); A[:N, N:] = inc; A[N:, :N] = inc.T
    D = A/math.sqrt(q)
    ev = np.sort(np.linalg.eigvalsh(D))
    rank = int(np.sum(np.abs(1 - ev) > 1e-9))
    cap = 1/math.sqrt(q)
    eps = ((q + 1)/math.sqrt(q) - 1)/m
    L = 1 + m*eps
    lhs = m*(1 - cap**2); rhs = 2*L*(L - 1)*(L + 1)**2
    print(f"q={q} m={m} rank(I-D)={rank} (m/2={m//2}) eig range [{ev[0]:.4f},{ev[-1]:.4f}] "
          f"L={L:.3f}  m(1-cap^2)={lhs:.1f}  2L(L-1)(L+1)^2={rhs:.1f}  ratio={rhs/lhs:.3f}")
