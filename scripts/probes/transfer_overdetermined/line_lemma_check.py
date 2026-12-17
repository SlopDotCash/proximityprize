#!/usr/bin/env python3
"""Numerical check of the 'one real line' lemma on census accidents.

Lemma.  Let B, C be disjoint, w = 1_C - 1_B, R = Z_C/Z_B, and X a set of sites of one parity q
outside B u C.  Put v(j) = w(j) - w(j + n/2) for j of parity 1 - q (antiperiodic), and
F(k) = sum_j v(j) zeta^{-kj}.  If prod_{x in X} R(x)^{c_x} is a root of unity (c in Z^X), then
Re( beta_k(c) F(k) ) = 0 for every odd k, where beta_k(c) = sum_x c_x zeta^{kx}.
(Apply zeta -> -zeta, which fixes zeta^x for x of the parity of the even class after rotation,
divide, use the independence of 1 - zeta^t for odd t, and take Fourier coefficients.)

The script takes every accidental class of a penum census file, every fibre and parity class,
computes an integer basis of the relations among the values R(x) (exact exponent vectors, torsion
ignored), and reports the largest |Re(beta_k(c) F(k))| / (|beta_k(c)| |F(k)|) over all relations
and odd k.  It should be at rounding level.
Usage: line_lemma_check.py RAWFILE n
"""
import cmath
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "transfer_separating_inputs"))
sys.path.insert(0, HERE)
from acc_rank import load_raw  # noqa: E402
from pencil_tools import char0_pencil  # noqa: E402
from pog import Dyadic  # noqa: E402
from multdep_show import kernel  # noqa: E402


def main():
    if len(sys.argv) != 3 or sys.argv[1] in ("-h", "--help"):
        sys.exit(__doc__)
    f, n = sys.argv[1], int(sys.argv[2])
    dy = Dyadic(n)
    z = cmath.exp(2j * cmath.pi / n)
    worst, nrel = 0.0, 0
    nontriv = [0]
    for T in load_raw(f, n):
        if char0_pencil(*T, n):
            continue
        A, B, C = T
        for test, num, den in ((A, C, B), (B, C, A), (C, A, B)):
            w = [0] * n
            for x in num:
                w[x] += 1
            for x in den:
                w[x] -= 1
            for q in (0, 1):
                X = [x for x in test if x % 2 == q]
                if len(X) < 2:
                    continue
                cols = [dy.ratio_value(x, list(num), list(den))[0] for x in X]
                # relations: c with sum c_x E(x) = 0
                rows = [[cols[i][r] for i in range(len(X))] for r in range(dy.m)]
                ker = kernel([list(col) for col in cols])  # kernel of map c -> sum c_i cols_i
                v = {j: w[j] - w[(j + n // 2) % n] for j in range(n) if j % 2 != q}
                for kv in ker:
                    den_l = 1
                    for t in kv:
                        den_l = den_l * t.denominator // __import__("math").gcd(den_l, t.denominator)
                    c = [int(t * den_l) for t in kv]
                    nrel += 1
                    if abs(sum(ci * z ** x for ci, x in zip(c, X))) > 1e-9 and any(v.values()):
                        nontriv[0] += 1
                    for k in range(1, n, 2):
                        Fk = sum(vj * z ** (-k * j) for j, vj in v.items())
                        bk = sum(ci * z ** (k * x) for ci, x in zip(c, X))
                        if abs(Fk) < 1e-9 or abs(bk) < 1e-9:
                            continue
                        worst = max(worst, abs((bk * Fk).real) / (abs(bk) * abs(Fk)))
                del rows
    print("%s: relations checked %d (beta != 0 and v != 0: %d), worst normalised |Re(beta F)| = %.3g"
          % (os.path.basename(f), nrel, nontriv[0], worst))


if __name__ == "__main__":
    main()
