#!/usr/bin/env python3
"""Lemma R2 check: at agreement exactly k+r (r >= 2), any (e_r - r)-set lies in at most one minimal member.
Tested on the 6-lists (k=2, r=3), anchored centres at r=2 and sparse centres on mu_16."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: verify_R2.py")
    try:
        with open('k2_t5_L6_p62.out', encoding="utf-8") as _source:
            _rows = [_line for _line in _source if _line.startswith('FEAS')]
    except OSError as _error:
        _sys.exit(f"usage: verify_R2.py (run from the directory containing k2_t5_L6_p62.out: {_error})")
    if not _rows:
        _sys.exit("usage: verify_R2.py (k2_t5_L6_p62.out contains no FEAS census rows)")

import random
from itertools import combinations
from collections import Counter
from pgtools import Fld, P62, exact_list
n = 16; F = Fld(P62, n); p = F.p; rng = random.Random(9)
def check(k, phi, r, label):
    N = n - k; er = N - r
    mem = [T for T in exact_list(F, phi, k, r, return_sets=True) if len(T) == er]
    cnt = Counter()
    for T in mem:
        for S in combinations(T, er - r):
            cnt[S] += 1
    mx = max(cnt.values()) if cnt else 0
    print(f"{label}: members at exact agreement k+{r}: {len(mem)}; max members through an (e_r-r)-set: {mx}")
    return mx <= 1
ok = True
# 6-list at k=2, t=5 from the census
line = next(l for l in open('k2_t5_L6_p62.out') if l.startswith('FEAS'))
cw = [tuple(int(t) for t in tok.split(':')) for tok in line.split('|')[1].split()]
from analyze_k2_configs import best_w
w, _ = best_w(F, cw, 5)
ok &= check(2, F.phi_from_w(w, 2), 3, "k=2 six-list")
for k in [8, 4, 2]:
    for r in [2, 3]:
        for tr in range(2):
            w = [(pow(x, k, p) + F.inv(x)) % p for x in F.pts]
            for y in rng.sample(range(n), 3):
                w[y] = rng.randrange(p)
            ok &= check(k, F.phi_from_w(w, k), r, f"k={k} r={r} product+3 anchors #{tr}")
print("ALL OK" if ok else "FAIL")
