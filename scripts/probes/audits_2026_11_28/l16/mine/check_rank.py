
if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: check_rank.py")

# Independent brute-force check of the local contact rank C(r,h):
# dimension of span of images of (X-x)^i (Y-y)^j V^k under X=x+u, Y=y+u z, V=z+u w, mod u^r,
# over all i,j>=0 and 0<=k<=h. Computed by exact Gaussian elimination mod a large prime.
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))
from math import comb
from probe_sixteenth_list_adaptive_quotient import rank as rank_closed
from probe_sixteenth_list_quotient_jets import local as rank_sum
P = (1<<61) - 1
def brute(r, h):
    rows = []
    for i in range(r):
        for j in range(r - i):
            for k in range(h + 1):
                # u^(i+j) z^j (z+u w)^k = sum_l C(k,l) u^(i+j+l) z^(j+k-l) w^l
                vec = {}
                for l in range(k + 1):
                    m = i + j + l
                    if m >= r: break
                    key = (m, j + k - l, l)
                    vec[key] = (vec.get(key, 0) + comb(k, l)) % P
                if vec: rows.append(vec)
    # gaussian elimination on sparse dict rows
    pivots = {}
    rk = 0
    for vec in rows:
        v = dict(vec)
        while v:
            key = max(v)
            if key in pivots:
                pv = pivots[key]
                c = v[key]
                for kk, val in pv.items():
                    v[kk] = (v.get(kk, 0) - c * val) % P
                    if v[kk] == 0: del v[kk]
            else:
                inv = pow(v[key], P - 2, P)
                v = {kk: val * inv % P for kk, val in v.items()}
                pivots[key] = v
                rk += 1
                break
    return rk
def note_formula(r, h):
    if r <= 0: return 0
    return (h+1)*r*(r+1)//2 - sum(max(0,2*b+1-r)*max(0,b+h+1-r) for b in range(r))
bad = 0
for r in range(0, 11):
    for h in range(0, 8):
        b = brute(r, h) if r > 0 else 0
        c1, c2, c3 = rank_closed(r, h), rank_sum(r, h), note_formula(r, h)
        if not (b == c1 == c2 == c3):
            bad += 1
            print('MISMATCH r=%d h=%d brute=%d closed=%d sum=%d note=%d' % (r, h, b, c1, c2, c3))
print('brute-force comparisons done, mismatches =', bad)
# closed form vs sum form vs note formula for large parameters
bad2 = 0
for r in list(range(1, 60)) + [2500, 3000, 3001, 4000, 5000, 6000, 10000]:
    for h in [0,1,2,3,4,5,10,100,300,600,625,795,1000,1750,1975,2280,3000,4400,4500,6000]:
        c1, c2, c3 = rank_closed(r, h), rank_sum(r, h), note_formula(r, h)
        if not (c1 == c2 == c3):
            bad2 += 1
            if bad2 < 10: print('closed/sum/note mismatch', r, h, c1, c2, c3)
print('formula comparisons done, mismatches =', bad2)
