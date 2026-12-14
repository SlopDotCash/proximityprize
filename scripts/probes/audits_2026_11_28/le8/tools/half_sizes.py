#!/usr/bin/env python3
"""Count half-tree configurations (size<=17) for each selected mode, to size an exact enumerator."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: half_sizes.py")

import sys
sys.path.insert(0, '/tmp/claude-1000/-home-shaw-Work-proximityprize/9f99de5c-9ef9-41ce-a1ab-8576d47d5ad2/scratchpad/audit/le8/tools')
from functools import lru_cache
from collections import defaultdict
import indep_populations as ip
M=128; SIZE=17
def make(banned):
    banned=frozenset(banned)
    @lru_cache(None)
    def orient(node): return tuple(s for s in (node, M-node) if s not in banned)
    @lru_cache(None)
    def ncfg(node, rem):
        # returns tuple counts by size 0..SIZE of configurations
        out=[0]*(SIZE+1)
        opts=orient(node); mx=min(len(opts), min(rem))
        for occ in range(mx+1):
            mult = 1 if occ==0 else (len(opts) if occ==1 else 1)
            if node%2:
                if rem[0]==occ: out[occ]+=mult
                continue
            r2=tuple(x-occ for x in rem); h=len(r2)//2
            L=ncfg(node//2, r2[:h]); R=ncfg((M-node)//2, r2[h:])
            for s1,w1 in enumerate(L):
                if not w1: continue
                for s2,w2 in enumerate(R):
                    s=occ+s1+s2
                    if w2 and s<=SIZE: out[s]+=mult*w1*w2
        return tuple(out)
    return orient, ncfg
regular=list(range(0,M,16)); extra=[8,72]; anchors=sorted(regular+extra)
for a in anchors:
    banned={(s-a)%M for s in anchors}
    orient, ncfg = make(banned)
    vecs = ip.extra_vectors() if a in extra else ip.primary_vectors()
    worst=0
    for v in vecs:
        L=sum(ncfg(16, tuple(v[:16]))); R=sum(ncfg(48, tuple(v[16:])))
        # with root occupancy 1 or 2 the halves shrink; report occupancy-0 halves
        worst=max(worst, L, R)
        if sum(v)>=62: print(a, sum(v), 'half configs', L, R)
    print('anchor', a, 'max half configs (root occ 0)', worst, 'root orientations', orient(32))
