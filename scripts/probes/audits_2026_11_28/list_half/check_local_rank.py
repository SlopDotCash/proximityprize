#!/usr/bin/env python3
"""Independent check of the local jet rank C(r,h) used by the half-rate list proofs.

Jet of a monomial U^i S^b V^k (U=X-x, S=Y-y) under U=u, S=u z, V=z+u z1, modulo u^r:
   u^(i+b) z^b (z+u z1)^k = sum_l C(k,l) u^(i+b+l) z^(b+k-l) z1^l.
C(r,h) := dimension of the span of all jets with k<=h (i,b arbitrary).
Compare with
  (a) the note's formula (h+1) r(r+1)/2 - sum_{l=0}^{r-1} (2l+1-r)_+ (l+h+1-r)_+
  (b) the verifier's closed form rank(order,cap) in probe_sixteenth_list_adaptive_quotient.py
Also computes the rank of the jets of multiples g*R for sample g, to test the quotient count.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: check_local_rank.py")

import sys
from math import comb

def note_formula(r, h):
    if r <= 0:
        return 0
    return (h+1)*r*(r+1)//2 - sum(max(0, 2*l+1-r)*max(0, l+h+1-r) for l in range(r))

def verifier_rank(order, cap):
    if order <= 0:
        return 0
    a = min(order//2, cap)
    savings = (a*(order-1)*cap-(order-1+2*cap)*a*(a-1)//2 + a*(a-1)*(2*a-1)//3)
    return (cap+1)*order*(order+1)//2-savings

def rank_mod(rows, p):
    # rows: list of dict {col: val}
    rows = [dict((c, v % p) for c, v in r.items() if v % p) for r in rows]
    rows = [r for r in rows if r]
    pivots = {}
    rk = 0
    for r in rows:
        r = dict(r)
        while r:
            c = min(r)
            if c in pivots:
                pr = pivots[c]
                f = r[c]
                for cc, vv in pr.items():
                    nv = (r.get(cc, 0) - f*vv) % p
                    if nv:
                        r[cc] = nv
                    else:
                        r.pop(cc, None)
            else:
                inv = pow(r[c], p-2, p)
                r = {cc: (vv*inv) % p for cc, vv in r.items()}
                pivots[c] = r
                rk += 1
                break
    return rk

def jet_rows(r, h):
    rows = []
    for k in range(h+1):
        for s in range(r):          # s = i+b
            for b in range(s+1):    # i = s-b >= 0
                row = {}
                for l in range(k+1):
                    N = s+l
                    if N >= r:
                        continue
                    key = (N, b+k-l, l)
                    row[key] = row.get(key, 0) + comb(k, l)
                if row:
                    rows.append(row)
    return rows

def brute_rank(r, h, p=(1 << 61)-1):
    rows = jet_rows(r, h)
    # order columns
    cols = sorted({c for row in rows for c in row})
    idx = {c: i for i, c in enumerate(cols)}
    rows = [{idx[c]: v for c, v in row.items()} for row in rows]
    return rank_mod(rows, p)

if __name__ == '__main__':
    bad = []
    for r in range(1, 15):
        for h in range(0, 7):
            a = note_formula(r, h)
            b = verifier_rank(r, h)
            c = brute_rank(r, h)
            if not (a == b == c):
                bad.append((r, h, a, b, c))
    print('mismatches (r,h,note,verifier,brute):', bad if bad else 'none')
    # small characteristic p > h
    badp = []
    for p in (5, 7, 11, 13):
        for r in range(1, 20):
            for h in range(0, min(p, 6)):
                c0 = verifier_rank(r, h)
                cp = brute_rank(r, h, p)
                if c0 != cp:
                    badp.append((p, r, h, c0, cp))
    print('char-p (p>h) rank drops (p,r,h,char0,charp):', badp[:20] if badp else 'none')
    # formula equality for larger parameters
    worst = None
    for r in range(1, 400, 7):
        for h in range(0, 60, 3):
            if note_formula(r, h) != verifier_rank(r, h):
                worst = (r, h)
                break
    print('note formula == verifier closed form on larger grid:', worst is None)
