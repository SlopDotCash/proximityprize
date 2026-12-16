"""Check (I1) on accidental and char-0 pencils: with P = Z_B, Q = Z_A - Z_B (member through infinity),
F_c = P - c Q gives c_A = -1, c_B = 0, c_C = -alpha (Z_C = alpha Z_A + (1-alpha) Z_B), X^n - 1 = Z_A Z_B Z_C S.
Claim: for every root x of F_i, x W(x) Q(x)^{r-2} S(x) = -n / prod_{l != i}(c_i - c_l), W = P Q' - P' Q."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: verify_I1.py")

import json
from common import *
from invariants import pencil_coeffs, solve_alpha
def ev(P, x, p):
    r = 0
    for c in reversed(P): r = (r * x + c) % p
    return r
def deriv(P, p): return [(i * c) % p for i, c in enumerate(P)][1:]
def mul(P, Q, p):
    r = [0] * (len(P) + len(Q) - 1)
    for i, a in enumerate(P):
        for j, b in enumerate(Q): r[i + j] = (r[i + j] + a * b) % p
    return r
def sub(P, Q, p):
    L = max(len(P), len(Q)); P = P + [0] * (L - len(P)); Q = Q + [0] * (L - len(Q))
    return [(a - b) % p for a, b in zip(P, Q)]
n = 16; ok = 0; tot = 0
import sys as _sys
try:
    with open('scan16_a.json', encoding="utf-8") as _source:
        rows = json.load(_source)
except (OSError, ValueError) as _error:
    _sys.exit(f"usage: verify_I1.py (run from the directory containing scan16_a.json: {_error})")
if not isinstance(rows, list) or not any(
        isinstance(_r, dict) and _r.get('acc_classes') for _r in rows):
    _sys.exit("usage: verify_I1.py (scan16_a.json must be a list of rows with acc_classes)")
for r in rows:
    p, g = r['p'], r['g']
    for cl in r['acc_classes']:
        A, B, C = [tuple(S) for S in cl]
        pts, ZA, ZB, ZC = pencil_coeffs(p, n, g, A, B, C)
        al = solve_alpha(ZA, ZB, ZC, p)
        P = ZB; Q = sub(ZA, ZB, p)
        W = sub(mul(P, deriv(Q, p), p), mul(deriv(P, p), Q, p), p)
        holes = [e for e in range(n) if e not in set(A) | set(B) | set(C)]
        S = poly_from_roots_p([pts[h] for h in holes], p)
        cs = {'A': p - 1, 'B': 0, 'C': (-al) % p}
        good = True
        for lab, X in (('A', A), ('B', B), ('C', C)):
            ci = cs[lab]; den = 1
            for l2, cl2 in cs.items():
                if l2 != lab: den = den * (ci - cl2) % p
            target = (-n) * pow(den, p - 2, p) % p
            for e in X:
                x = pts[e]
                val = x * ev(W, x, p) % p * ev(Q, x, p) % p * ev(S, x, p) % p
                if val != target: good = False
        tot += 1; ok += good
print(f"(I1) with r = 3 verified on {ok} of {tot} accidental n=16 classes")
