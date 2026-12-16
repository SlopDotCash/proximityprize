#!/usr/bin/env python3
"""Search for torus-anchored decompositions (a, c, W): the binary form X^a Y^c Z_W of degree D = a+c+|W| <= N-2 is
apolar to Phi iff Phi(X^j X^a Z_W) = 0 for 0 <= j <= N-1-D.  Reports the decompositions of largest depth a+c with
|W| <= wmax.  Positive controls: the anchored centres of anchored.py; test set: maximal 6-lists at k=2, t=5."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: torus_anchored_test.py")
    try:
        with open('k2_t5_L6_p62.out', encoding="utf-8") as _source:
            _rows = [_line for _line in _source if _line.startswith('FEAS')]
    except OSError as _error:
        _sys.exit(f"usage: torus_anchored_test.py (run from the directory containing k2_t5_L6_p62.out: {_error})")
    if not _rows:
        _sys.exit("usage: torus_anchored_test.py (k2_t5_L6_p62.out contains no FEAS census rows)")

import sys
from itertools import combinations
from pgtools import Fld, P62
sys.path.insert(0, '/tmp/claude-1000/-home-shaw-Work-proximityprize/9f99de5c-9ef9-41ce-a1ab-8576d47d5ad2/scratchpad/research')
F = Fld(P62, 16); p = F.p; n = 16
def decomps(phi, k, wmax, need_depth=2):
    N = n - k
    found = []
    loc = {}
    for wsz in range(0, wmax + 1):
        for W in combinations(range(n), wsz):
            Z = F.locator(W)
            for a in range(0, N):
                for c in range(0, N):
                    if a + c < need_depth: continue
                    D = a + c + wsz
                    if D > N - 2: break
                    poly = [0] * a + Z            # X^a Z_W, degree a + |W| = D - c
                    ok = True
                    for j in range(0, N - D):
                        s = sum(cf * phi[i + j] for i, cf in enumerate(poly)) % p
                        if s: ok = False; break
                    if ok: found.append((a, c, W))
    return found
import os
os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
from anchored import greedy_multi_anchor
for (s, k) in [(16, 8), (16, 4)]:
    G, ov = greedy_multi_anchor(s, k, 1)
    w = ov[3]
    phi = F.phi_from_w(w, k)
    d = decomps(phi, k, 3)
    print(f"control k={k} anchored 8-list: decompositions of depth >= 2 with |W| <= 3: {d[:6]} (total {len(d)})")
from analyze_k2_configs import best_w
cnt = 0; withdec = 0
for line in open('k2_t5_L6_p62.out'):
    if not line.startswith('FEAS'): continue
    cnt += 1
    if cnt > 40: break
    cw = [tuple(int(t) for t in tok.split(':')) for tok in line.split('|')[1].split()]
    w, _ = best_w(F, cw, 5)
    d = decomps(F.phi_from_w(w, 2), 2, 6)
    if d: withdec += 1; print("  6-list with a decomposition:", d[:3])
print(f"maximal 6-lists tested: {min(cnt,40)}; with a torus-anchored decomposition of depth >= 2, |W| <= 6, degree <= N-2: {withdec}")
