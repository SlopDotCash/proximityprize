"""Standalone certificates for the configurations quoted in cubic-benefit-char0.md.

For each configuration (S1, S2, S3) on mu_n at degree m:
  (a) exact characteristic-0 validity: rank of the (|S1|+|S2|+|S3|) x (2m+2) evaluation matrix
      is computed at all n/2 Galois conjugates modulo a prime p > 2 * Hadamard bound
      (cb_lib.char0_rank); rank < 2m+2 at every conjugate <=> all maximal minors vanish in
      Z[zeta_n] (their power-basis coordinates are bounded by the Hadamard bound);
  (b) floating-point cross-check: the ratio Z_S1/Z_S2 is constant on S3 (two-full case);
  (c) the configuration is not valid at degree m-1 (so m is the exact degree).
Run:  python3 -I certificates_cbb.py   (from this directory)
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import cmath, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cb_lib import char0_rank

CONFIGS = [
    # (n, m, S1, S2, S3, label)
    (32, 5, [0, 1, 3, 16, 19], [5, 10, 11, 23, 26], [6, 13, 22, 27], "(5,5,4) on mu_32, class 1"),
    (32, 5, [0, 1, 3, 16, 27], [2, 5, 18, 21, 25], [9, 10, 13, 26], "(5,5,4) on mu_32, class 2"),
    (32, 5, [0, 1, 2, 4, 17], [5, 6, 14, 21, 22], [8, 9, 18, 25], "(5,5,4) on mu_32, class 3"),
    (32, 5, [0, 1, 2, 6, 17], [7, 11, 12, 23, 27], [9, 14, 25, 26], "(5,5,4) on mu_32, class 4"),
    (32, 5, [0, 1, 4, 6, 17], [12, 15, 26, 28, 31], [13, 14, 24, 29], "(5,5,4) on mu_32, class 5"),
    (32, 5, [0, 1, 2, 10, 17], [7, 8, 13, 23, 29], [6, 9, 14, 25], "(5,5,4) on mu_32, class 6"),
    (16, 6, [0, 1, 2, 4, 9, 12], [3, 7, 8, 10, 11, 15], [5, 13, 14], "(6,6,3) on mu_16"),
    (16, 3, [0, 1, 8], [2, 9, 10], [3, 5, 7], "mu_16 cubic"),
    (64, 10, [0, 2, 6, 32, 38], [10, 20, 22, 46, 52], [12, 26, 44, 54], "x^2-pullback of class 1 (embedded as degree 10 below)"),
]


def pullback(S, k, n_small):
    """preimage of exponent set S on mu_{n_small} under x -> x^k on mu_{k n_small}"""
    return sorted(e + j * n_small for e in S for j in range(k))


def ratio_const(n, S1, S2, S3):
    z = cmath.exp(2j * cmath.pi / n)
    def Z(S, x):
        v = 1
        for s in S:
            v *= x - z ** s
        return v
    vals = [Z(S1, z ** a) / Z(S2, z ** a) for a in S3]
    return max(abs(v - vals[0]) for v in vals) < 1e-9 * max(1, abs(vals[0]))


def main():
    out = []
    items = CONFIGS[:-1]
    # genuine x^2 pullback of class 1 to mu_64 (degree 10, profile (10,10,8))
    n0, m0, A, B, C, _ = CONFIGS[0]
    items.append((64, 10, pullback(A, 2, 32), pullback(B, 2, 32), pullback(C, 2, 32), "x^2-pullback of class 1: (10,10,8) on mu_64"))
    for n, m, S1, S2, S3, label in items:
        rk = char0_rank(S1, S2, S3, m, n)
        valid = rk < 2 * m + 2
        rk_lower = char0_rank(S1, S2, S3, m - 1, n)
        exact = rk_lower == 2 * m  # full column rank at degree m-1 => not valid there
        two_full = len(S1) == m and len(S2) == m
        fp = ratio_const(n, S1, S2, S3) if two_full else None
        r = len(S1) + len(S2) + len(S3)
        line = (f"{label}: n={n} m={m} r={r} benefit={r-2*m} score={2*r-3*m}; "
                f"char0 rank {rk}/{2*m+2} -> valid={valid}; invalid at degree m-1: {exact}; float ratio check: {fp}")
        print(line)
        out.append(line)
    return out


if __name__ == "__main__":
    main()
