#!/usr/bin/env python3
"""Identify the irreducible saturated (2,2)-curves on mu_8^2 over Q(zeta_8): express each normalised
coefficient as a small Z-combination of 1, z, z^2, z^3 (z = chosen primitive 8th root mod p), and check
the identified characteristic-0 curve at a second prime.  Usage: python3 tpc_saturated22_identify.py"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: tpc_saturated22_identify.py")

import itertools, sys
sys.path.insert(0, __import__('os').path.dirname(__file__))
import tpc_saturated22 as T
import tpc_saturated22_classify as Cl

def small_combo(val, z, p, R=3):
    best = None
    for coeffs in itertools.product(range(-R, R + 1), repeat=4):
        for den in range(1, 5):
            s = sum(c * pow(z, k, p) for k, c in enumerate(coeffs)) % p
            if s == val * den % p:
                cand = (sum(abs(c) for c in coeffs) + den, coeffs, den)
                if best is None or cand < best:
                    best = cand
    return best

p = 998244353
ex = None
z = T.root_of_unity(8, p)
import io, contextlib
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    examples = Cl.run(8, p)
irr = [v for k, v in examples.items() if k.startswith('irreducible')]
v = irr[0]
print("normalised coefficients (f2 | f1 | f0):", v)
ident = [small_combo(t, z, p) if t else (0, (0, 0, 0, 0), 1) for t in v]
for t, idt in zip(v, ident):
    print("  ", t, "->", None if idt is None else f"({' + '.join(f'{c}*z^{k}' for k, c in enumerate(idt[1]) if c)})/{idt[2]}")
# check the identified curve at another prime
q = 1000000009
zq = T.root_of_unity(8, q)
# the identification is relative to the embedding z -> zq; try all primitive roots zq^k (Galois)
dom = [pow(zq, i, q) for i in range(8)]
okk = []
for k in (1, 3, 5, 7):
    zk = pow(zq, k, q)
    vq = [0 if idt[2] == 0 else sum(c * pow(zk, e, q) for e, c in enumerate(idt[1])) * pow(idt[2], q - 2, q) % q
          for idt in ident]
    good = True
    for x in dom:
        a = (vq[0] + vq[1] * x + vq[2] * x * x) % q
        b = (vq[3] + vq[4] * x + vq[5] * x * x) % q
        c = (vq[6] + vq[7] * x + vq[8] * x * x) % q
        if a == 0 or len([y for y in dom if (a * y * y + b * y + c) % q == 0]) != 2:
            good = False
    okk.append(good)
print("identified curve saturated at p=1000000009 for Galois embeddings k=1,3,5,7:", okk)
