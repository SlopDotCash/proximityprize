#!/usr/bin/env python3
"""Show non-symmetric accidents whose least-rank fibre has a multiplicative dependency among
distinct values (rank < #values - 1): the fibre, its values' exponent vectors, the integer
dependency, and the affine (Galois x rotation) stabiliser of the triple.
Usage: multdep_show.py RAWFILE n d [max]
"""
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "transfer_separating_inputs"))
sys.path.insert(0, HERE)
from acc_rank import load_raw, stabilizer  # noqa: E402
from pencil_tools import char0_pencil  # noqa: E402
from pog import Dyadic  # noqa: E402
from lowrank import affine_stab  # noqa: E402


def kernel(rows):
    """Rational kernel of the map c -> sum c_i rows_i (rows as vectors)."""
    k = len(rows)
    M = [[Fraction(rows[i][j]) for i in range(k)] for j in range(len(rows[0]))]
    piv, r = [], 0
    for c in range(k):
        q = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if q is None:
            continue
        M[r], M[q] = M[q], M[r]
        M[r] = [x / M[r][c] for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                M[i] = [a - M[i][c] * b for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    free = [c for c in range(k) if c not in piv]
    out = []
    for f in free:
        v = [Fraction(0)] * k
        v[f] = Fraction(1)
        for i, c in enumerate(piv):
            v[c] = -M[i][f]
        out.append(v)
    return out


def main():
    if len(sys.argv) < 4 or sys.argv[1] in ("-h", "--help"):
        sys.exit(__doc__)
    f, n, d = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    mx = int(sys.argv[4]) if len(sys.argv) > 4 else 5
    dy = Dyadic(n)
    shown = 0
    for T in sorted(load_raw(f, n)):
        if char0_pencil(*T, n) or stabilizer(T, n) > 1:
            continue
        A, B, C = T
        for test, num, den in ((A, C, B), (B, C, A), (C, A, B)):
            vals = {}
            for x in test:
                E, t = dy.ratio_value(x, list(num), list(den))
                vals.setdefault((tuple(E), t), []).append(x)
            keys = list(vals)
            rows = [[a - b for a, b in zip(k[0], keys[0][0])] for k in keys[1:]]
            if not rows:
                continue
            ker = kernel(rows)
            if ker:
                print("T=%s fibre=%s affine_stab=%s" % (T, test, affine_stab(T, n)))
                for k in keys:
                    print("   points %s E=%s tor=%d" % (vals[k], list(k[0]), k[1]))
                for v in ker:
                    print("   dependency among value differences:", [str(x) for x in v])
                shown += 1
                break
        if shown >= mx:
            break


if __name__ == "__main__":
    main()
