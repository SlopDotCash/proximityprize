"""Describe the classes with characteristic-0 vanishing pattern Z = {1,3,5} and Z = {3} at (32, 6, 97)."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: zpatterns.py")

from collections import Counter
from common import *
from invariants import pencil_coeffs, ram_inf, ram_0, is_pencil_p
n, d, p = 32, 6, 97
g = None
for h in range(2, p):
    gg = pow(h, (p-1)//n, p)
    if pow(gg, n//2, p) != 1: g = gg; break
cyc = Cyc(n)
classes = set()
import sys as _sys
try:
    with open('out32/p97_d6.txt', encoding="utf-8") as _source:
        _lines = _source.readlines()
except OSError as _error:
    _sys.exit(f"usage: zpatterns.py (run from the directory containing out32/p97_d6.txt: {_error})")
if not any(_line.strip() for _line in _lines):
    _sys.exit("usage: zpatterns.py (out32/p97_d6.txt must contain class rows)")
for line in _lines:
    if not line.strip(): continue
    ms = [int(x, 16) for x in line.split()]
    classes.add(dihedral_canon(tuple(tuple(e for e in range(n) if m >> e & 1) for m in ms), n))
def esym(coeffs, d, i):
    c = coeffs[d - i]
    return c if i % 2 == 0 else cyc.scal(-1, c)
stat = Counter(); ex = {}
for (A, B, C) in sorted(classes):
    sA, sB, sC = sum(A) % n, sum(B) % n, sum(C) % n
    if len({sA, sB, sC}) < 3: continue
    PA, PB, PC = (poly_from_roots_cyc(cyc, X) for X in (A, B, C))
    kA = cyc.sub(cyc.mono(sA), cyc.mono(sB)); kC = cyc.sub(cyc.mono(sC), cyc.mono(sB))
    Z = tuple(i for i in range(1, d) if cyc.is_zero(cyc.sub(cyc.mul(kA, cyc.sub(esym(PC, d, i), esym(PB, d, i))), cyc.mul(kC, cyc.sub(esym(PA, d, i), esym(PB, d, i))))))
    if Z not in [(1, 3, 5), (3,)]: continue
    anti = tuple(set((x + 16) % n for x in X) == set(X) for X in (A, B, C))
    pts, ZA, ZB, ZC = pencil_coeffs(p, n, g, A, B, C)
    key = (Z, anti, ram_0(ZA, ZB, p), ram_inf(ZA, ZB, p, d), ((sA - sB) % n, (sA - sC) % n))
    stat[key[:4]] += 1
    ex.setdefault(key[:4], (A, B, C, key[4]))
for k, v in sorted(stat.items()):
    print("Z=%s antipodal=%s e0=%s einf=%s" % k, "->", v, " example", ex[k])
