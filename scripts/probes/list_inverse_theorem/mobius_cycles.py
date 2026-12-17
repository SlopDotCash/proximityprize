#!/usr/bin/env python3
"""Max number of 2-cycles inside mu_s of a Moebius involution g, split by type:
 dihedral c/x (c in mu_s), x -> -x, and all others ("non-dihedral").  Exact mod P1 (and P2)."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: mobius_cycles.py")

import os, sys
from itertools import combinations
from collections import Counter
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'structured_list_profile'))
from smallq import Field, P1, P2

def cycles(F, al, be, ga):
    p, pts = F.p, F.pts
    idx = {v: j for j, v in enumerate(pts)}
    cyc = set()
    for j, x in enumerate(pts):
        den = (ga * x - al) % p
        if den == 0:
            continue
        y = (al * x + be) * pow(den, p - 2, p) % p
        if y in idx and idx[y] != j:
            cyc.add(frozenset((j, idx[y])))
    return cyc

def run(s, p):
    F = Field(p, s)
    pts = F.pts
    best = Counter()
    examples = {}
    seen = set()
    pairs = list(combinations(range(s), 2))
    for i1 in range(len(pairs)):
        a, b = pairs[i1]
        if a != 0:   # rotate so that the first pair contains index 0 (rotation x->zeta x maps involutions to involutions)
            continue
        for (c, d) in pairs:
            if len({a, b, c, d}) < 4:
                continue
            A, B, C, D = pts[a], pts[b], pts[c], pts[d]
            al = (A * B - C * D) % p
            ga = (A + B - C - D) % p
            be = (ga * A * B - al * (A + B)) % p
            if al == 0 and ga == 0:
                continue
            cyc = frozenset(cycles(F, al, be, ga))
            if cyc in seen:
                continue
            seen.add(cyc)
            # classify
            if ga != 0 and al == 0:
                typ = "c/x"
            elif ga == 0 and be == 0:
                typ = "-x"
            else:
                typ = "other"
            n = len(cyc)
            if n > best[typ]:
                best[typ] = n
                examples[typ] = sorted(tuple(sorted(e)) for e in cyc)
    return best, examples

if __name__ == "__main__":
    for s in [8, 16, 32]:
        for p in [P1, P2]:
            best, ex = run(s, p)
            print(f"s={s} p={'P1' if p == P1 else 'P2'}: max 2-cycles by type {dict(best)}")
            print(f"    non-dihedral example cycles: {ex.get('other')}")
            sys.stdout.flush()
