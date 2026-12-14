#!/usr/bin/env python3
"""Brute-force rank of the local image space of U^i S^j V^k (i+j<r, k<=h) under
S=u z, V = z + u w, truncated mod u^r, over GF(p) for a large prime p; compare with the
closed form used by the verifiers (rank(order, cap)) and with the note's formula."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: check_local_rank.py")

from math import comb
import random
P = (1 << 61) - 1
def rank_mod(rows, p=P):
    rows = [dict(r) for r in rows if r]
    rank = 0
    pivots = {}
    for r in rows:
        r = {k: v % p for k, v in r.items() if v % p}
        while r:
            k = min(r)
            if k in pivots:
                pr = pivots[k]
                f = r[k] * pow(pr[k], -1, p) % p
                for kk, vv in pr.items():
                    r[kk] = (r.get(kk, 0) - f * vv) % p
                    if r[kk] == 0:
                        del r[kk]
            else:
                pivots[k] = r
                rank += 1
                break
    return rank
def brute(r, h):
    rows = []
    for i in range(r):
        for j in range(r - i):
            for k in range(h + 1):
                # u^{i+j} z^j (z+uw)^k = sum_l C(k,l) u^{i+j+l} z^{j+k-l} w^l
                vec = {}
                for l in range(k + 1):
                    e = i + j + l
                    if e >= r:
                        continue
                    key = (e, j + k - l, l)
                    vec[key] = vec.get(key, 0) + comb(k, l)
                rows.append(vec)
    return rank_mod(rows)
def closed(order, cap):
    if order <= 0:
        return 0
    a = min(order // 2, cap)
    savings = (a * (order - 1) * cap - (order - 1 + 2 * cap) * a * (a - 1) // 2 + a * (a - 1) * (2 * a - 1) // 3)
    return (cap + 1) * order * (order + 1) // 2 - savings
def note_formula(r, h):
    return (h + 1) * r * (r + 1) // 2 - sum(max(0, 2 * b + 1 - r) * max(0, b + h + 1 - r) for b in range(r))
bad = []
for r in range(1, 13):
    for h in range(0, 9):
        b = brute(r, h); c = closed(r, h); f = note_formula(r, h)
        if not (b == c == f):
            bad.append((r, h, b, c, f))
print('mismatches', bad[:20])
print('checked r<=12, h<=8')
