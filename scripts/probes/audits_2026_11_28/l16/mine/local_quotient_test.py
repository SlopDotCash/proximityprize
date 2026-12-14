
if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: local_quotient_test.py")

# Brute-force test of the local quotient count used by the site-adapted secondary:
# for a polynomial g(X,Y,V) of V-degree v with local order o at (x,y)=(0,0),
# dim( span of local images of g*G, deg_V G <= h-v, mod u^q ) == C(q-o, h-v),
# and the order bound o <= j + v (j = Y-degree of some nonzero coefficient of g(0,Y,V)).
import os, random, sys
from math import comb
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..'))
from probe_sixteenth_list_adaptive_quotient import rank as Crank
p = 1000003
random.seed(7)
def local_image(poly, q):
    # poly: dict (i,j,k)->coef in (X-x)^i (Y-y)^j V^k ; image u^(i+j) z^j (z+u w)^k mod u^q
    out = {}
    for (i, j, k), c in poly.items():
        for l in range(k + 1):
            m = i + j + l
            if m >= q: break
            key = (m, j + k - l, l)
            out[key] = (out.get(key, 0) + c * comb(k, l)) % p
    return {kk: vv for kk, vv in out.items() if vv}
def order(poly):
    q = 1
    while True:
        if local_image(poly, q):
            return q - 1
        q += 1
        if q > 60: return 60
def mul(a, b):
    out = {}
    for (i1, j1, k1), c1 in a.items():
        for (i2, j2, k2), c2 in b.items():
            key = (i1 + i2, j1 + j2, k1 + k2)
            out[key] = (out.get(key, 0) + c1 * c2) % p
    return {kk: vv for kk, vv in out.items() if vv}
def rank_of(vecs):
    piv = {}
    rk = 0
    for vec in vecs:
        v = dict(vec)
        while v:
            key = max(v)
            if key in piv:
                c = v[key]
                for kk, val in piv[key].items():
                    v[kk] = (v.get(kk, 0) - c * val) % p
                    if v[kk] == 0: del v[kk]
            else:
                inv = pow(v[key], p - 2, p)
                piv[key] = {kk: val * inv % p for kk, val in v.items()}
                rk += 1
                break
    return rk
bad = 0; tested = 0; maxo = 0
for trial in range(60):
    v = random.choice([1, 2, 3])
    # random g with forced vanishing of low-order terms to create contact
    g = {}
    cut = random.choice([0, 1, 2, 3])
    for _ in range(12):
        i, j, k = random.randrange(0, 4), random.randrange(0, 4), random.randrange(0, v + 1)
        if i + j < cut and random.random() < 0.9:
            continue
        g[(i, j, k)] = random.randrange(1, p)
    g[(random.randrange(0, 3), random.randrange(0, 3), v)] = random.randrange(1, p)
    if all(i > 0 for (i, j, k) in g):   # avoid X - x | g
        g[(0, 3, v)] = 1
    o = order(g)
    maxo = max(maxo, o)
    jmin = min(j for (i, j, k) in g if i == 0)
    if o > jmin + v:
        bad += 1; print('order bound violated', g, o)
    for h in (v, v + 1, v + 2):
        for q in range(0, 9):
            Gs = []
            for i in range(q):
                for j in range(q - i):
                    for k in range(h - v + 1):
                        Gs.append(local_image(mul(g, {(i, j, k): 1}), q))
            dim = rank_of([x for x in Gs if x])
            if dim != Crank(q - o, h - v):
                bad += 1; print('quotient count mismatch', v, o, h, q, dim, Crank(q - o, h - v))
            tested += 1
print('tested', tested, 'cases, max order seen', maxo, ', mismatches', bad)
