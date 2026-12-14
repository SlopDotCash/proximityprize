"""Exact check of the odd-prime lemma on a reconstructed extra root beta in K = Q(zeta_32):
N_{K/Q}(x - beta) for every grid point x.  Prediction: on the test set A3 (where V(x) = x - beta
takes values in one coset of the S-units), the odd part of N(x - beta) is the same for all x."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: check_oddprime.py")

import json, os, sys
from fractions import Fraction
from beta_exact import extra_root_images, reconstruct, ratrec
from cb_lib import prime_1_mod, primitive_nth_root

def mulmat(alpha, h):
    """matrix of multiplication by alpha (coeff list length h) on Q[z]/(z^h + 1)"""
    M = [[Fraction(0)] * h for _ in range(h)]
    for j in range(h):          # alpha * z^j
        for i, a in enumerate(alpha):
            k = i + j
            if k < h: M[k][j] += a
            else: M[k - h][j] -= a
    return M

def det(M):
    M = [row[:] for row in M]; n = len(M); d = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None: return Fraction(0)
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            if M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return d

def oddpart(q):
    q = abs(q)
    num, den = q.numerator, q.denominator
    while num % 2 == 0: num //= 2
    while den % 2 == 0: den //= 2
    return Fraction(num, den)

n, m = 32, 5
h = n // 2
S1, S2, S3 = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sel544.json')))[0]
p = prime_1_mod(n, 2 ** 120); g = primitive_nth_root(n, p)
beta = [ratrec(c, p) for c in reconstruct(extra_root_images(S1, S2, S3, m, n, p, g), n, p, g)]
print("configuration", S1, S2, S3)
for x in range(n):
    xz = [Fraction(0)] * h
    if x < h: xz[x] = Fraction(1)
    else: xz[x - h] = Fraction(-1)
    alpha = [a - b for a, b in zip(xz, beta)]
    N = det(mulmat(alpha, h))
    tag = "A1" if x in S1 else "A2" if x in S2 else "A3(test)" if x in S3 else "-"
    print(f"x={x:2d} {tag:8s} odd part of N(x - beta) = {oddpart(N)}")
