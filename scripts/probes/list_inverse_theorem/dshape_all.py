#!/usr/bin/env python3
"""All 540 maximal 6-lists (k = 2, agreement 5, mu_16): for every torus-anchored decomposition (a, c, W) with
a + c >= 2, |W| <= 6 and degree a + c + |W| <= N - 2, test D-shapedness of the list.  Counts lists that are D-shaped
for at least one decomposition."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: dshape_all.py")
    try:
        with open('k2_t5_L6_p62.out', encoding="utf-8") as _source:
            _rows = [_line for _line in _source if _line.startswith('FEAS')]
    except OSError as _error:
        _sys.exit(f"usage: dshape_all.py (run from the directory containing k2_t5_L6_p62.out: {_error})")
    if not _rows:
        _sys.exit("usage: dshape_all.py (k2_t5_L6_p62.out contains no FEAS census rows)")

from pgtools import Fld, P62, exact_list
import torus_anchored_test as TAT
from dshape_test import shape
from analyze_k2_configs import best_w
F = Fld(P62, 16); TAT.F = F; TAT.p = F.p
tot = dsh = withdec = 0
for line in open('k2_t5_L6_p62.out'):
    if not line.startswith('FEAS'): continue
    tot += 1
    cw = [tuple(int(t) for t in tok.split(':')) for tok in line.split('|')[1].split()]
    w, _ = best_w(F, cw, 5)
    phi = F.phi_from_w(w, 2)
    mem = exact_list(F, phi, 2, 3, return_sets=True)
    d = TAT.decomps(phi, 2, 6)
    if d: withdec += 1
    if any(len({shape(F, T, W, a, c) for T in mem}) == 1 for (a, c, W) in d):
        dsh += 1
print(f"maximal 6-lists: {tot}; with some apolar X^aY^cZ_W (a+c>=2, |W|<=6, deg<=N-2): {withdec}; D-shaped for one of them: {dsh}")
