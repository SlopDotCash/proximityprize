#!/usr/bin/env python3
"""D-shapedness test.  For a list (members = minimal error sets T) and a candidate decomposition (a, c, W), the members
are D-shaped iff the monic Z_{T u W} have equal a lowest coefficients (normalised by the constant term when a >= 1)
and equal c highest coefficients.  Positive control: anchored 8-lists (field P1 of the profile); test: maximal
6-lists at k = 2, t = 5 with the decompositions found by torus_anchored_test.py."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: dshape_test.py")
    try:
        with open('k2_t5_L6_p62.out', encoding="utf-8") as _source:
            _rows = [_line for _line in _source if _line.startswith('FEAS')]
    except OSError as _error:
        _sys.exit(f"usage: dshape_test.py (run from the directory containing k2_t5_L6_p62.out: {_error})")
    if not _rows:
        _sys.exit("usage: dshape_test.py (k2_t5_L6_p62.out contains no FEAS census rows)")

import sys
sys.path.insert(0, '/tmp/claude-1000/-home-shaw-Work-proximityprize/9f99de5c-9ef9-41ce-a1ab-8576d47d5ad2/scratchpad/research')
from pgtools import Fld, P62, P1, exact_list
from torus_anchored_test import decomps
import torus_anchored_test as TAT
def shape(F, T, W, a, c):
    S = sorted(set(T) | set(W))
    Z = F.locator(S)
    d = len(Z) - 1
    p = F.p
    bot = tuple(x * F.inv(Z[0]) % p for x in Z[:a]) if a else ()
    top = tuple(Z[d - c + 1: d + 1]) if c else ()
    return bot, top
def run(F, w, k, r, W_list, label):
    phi = F.phi_from_w(w, k)
    mem = exact_list(F, phi, k, r, return_sets=True)
    for (a, c, W) in W_list:
        shapes = {shape(F, T, W, a, c) for T in mem}
        print(f"{label}: list {len(mem)}, decomposition (a,c,W)={(a,c,W)}: distinct torus traces among members = {len(shapes)}"
              f" ({'D-shaped' if len(shapes) == 1 else 'NOT D-shaped'})")
# control: anchored 8-lists in the P1 field
from anchored import greedy_multi_anchor
for (s, k) in [(16, 8), (16, 4)]:
    G0, ov = greedy_multi_anchor(s, k, 1)
    w = ov[3]
    F = Fld(P1, 16); TAT.F = F; TAT.p = F.p
    d = decomps(F.phi_from_w(w, k), k, 3)
    print(f"control k={k}: decompositions of depth >= 2 with |W| <= 3: {d[:4]} (total {len(d)})")
    run(F, w, k, 2, d[:2], f"control k={k}")
# sporadic 6-lists
F = Fld(P62, 16); TAT.F = F; TAT.p = F.p
from analyze_k2_configs import best_w
cnt = 0
for line in open('k2_t5_L6_p62.out'):
    if not line.startswith('FEAS'): continue
    cw = [tuple(int(t) for t in tok.split(':')) for tok in line.split('|')[1].split()]
    w, _ = best_w(F, cw, 5)
    d = decomps(F.phi_from_w(w, 2), 2, 6)
    if d:
        run(F, w, 2, 3, d[:3], "6-list")
        cnt += 1
    if cnt >= 6: break
