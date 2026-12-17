
if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: texception3.py")

import math
from common import *
from invariants import nu_plus, vp
n, p = 32, 97
g = None
for h in range(2, p):
    gg = pow(h, (p-1)//n, p)
    if pow(gg, n//2, p) != 1: g = gg; break
cyc = Cyc(n)
E = ((0, 1, 2, 13, 17, 21), (3, 5, 18, 19, 23, 25), (9, 11, 15, 16, 29, 31))
A, B, C = E
sA, sB, sC = sum(A) % n, sum(B) % n, sum(C) % n
def esym(X, i):
    coeffs = poly_from_roots_cyc(cyc, X); c = coeffs[len(X) - i]
    return c if i % 2 == 0 else cyc.scal(-1, c)
kA = cyc.sub(cyc.mono(sA), cyc.mono(sB)); kC = cyc.sub(cyc.mono(sC), cyc.mono(sB))
for i in range(1, 6):
    Ei = cyc.sub(cyc.mul(kA, cyc.sub(esym(C, i), esym(B, i))), cyc.mul(kC, cyc.sub(esym(A, i), esym(B, i))))
    J = [k for k in range(1, n, 2) if cyc.evalp(Ei, pow(g, k, p), p) == 0]
    N = abs(cyc.norm(Ei)) if not cyc.is_zero(Ei) else 0; v2 = 0
    if N == 0:
        print(f"E_{i} = 0 in char 0"); continue
    while N % 2 == 0: N //= 2; v2 += 1
    vpp = vp(N, p); rest = N // p**vpp
    print(f"E_{i}: J={J}  N = 2^{v2} * 97^{vpp} * {rest}  (log_97 of total ~ {math.log(abs(cyc.norm(Ei)))/math.log(97):.2f})")
