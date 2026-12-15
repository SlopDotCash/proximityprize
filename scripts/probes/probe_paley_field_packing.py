#!/usr/bin/env python3
"""Verify the two lifted traces and reconstruct their product over quadratic fields."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from itertools import product

from probe_paley_shift_multiplicities import require


def signed(t, p):
    return (t+p//2) % p-p//2


def check(p, root, A, B, r, s, w):
    # K = Q[theta]/(r*theta^2 + s*theta + w), basis 1,theta.
    tr = Fraction(-s, r)
    tr2 = tr*tr-Fraction(2*w, r)
    det = 2*tr2-tr*tr
    require(det < 0 and (r*root*root+s*root+w) % p == 0, ("field", p, root))
    require(len({(a+b*root) % p for a, b in product(range(A), range(B))}) == A*B, "proper")
    steps = {(a+b*root) % p: (a, b) for a in range(1-A, A) for b in range(1-B, B)}
    steps.pop(0)
    # A wider band than needed in the asymptotic estimate.
    band = [(signed(x, p), signed(root*x, p)) for x in range(1, p)
            if 4*A*abs(signed(x, p)) <= p and 4*B*abs(signed(root*x, p)) <= p]
    lifts = {}
    for k, l in band:
        # Trace-dual coordinates of gamma. Tr(gamma) = k, Tr(theta*gamma) = l.
        c = (tr2*k-tr*l)/det
        e = (2*l-tr*k)/det
        for d, (a, b) in steps.items():
            t = d*k % p
            # Multiply (a + b*theta)(c + e*theta) in the rational field.
            X = a*c-b*e*Fraction(w, r)
            Y = a*e+b*c+b*e*tr
            u = a*k+b*l
            v = a*r*l-b*(w*k+s*l)
            require(2*X+tr*Y == u and r*(tr*X+tr2*Y) == v, ("traces", p, d, k))
            require(u % p == t and v % p == r*root*t % p, ("reduction", p, d, k))
            require(lifts.setdefault((u, v), (X, Y)) == (X, Y), ("product", p, d, k))
            require(X or Y, ("nonzero", p, d, k))
    return len(band)*len(steps), len(lifts)


if __name__ == "__main__":
    for prime in (257, 401, 1009, 2017):
        for poly in ((1, 0, 1), (1, 1, 1), (2, 1, 3), (3, -2, 2)):
            r0, s0, w0 = poly
            roots = [u for u in range(prime) if (r0*u*u+s0*u+w0) % prime == 0]
            if not roots:
                continue
            tests = [check(prime, u, a, b, *poly) for u in roots for a, b in ((3, 3), (5, 2))]
            require(all(n > 0 for n, _ in tests), ("empty band", prime, poly))
            print(f"p={prime} polynomial={poly} pairs={sum(n for n, _ in tests)} "
                  f"products={sum(m for _, m in tests)}")
