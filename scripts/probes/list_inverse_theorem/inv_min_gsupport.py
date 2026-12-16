#!/usr/bin/env python3
"""Minimal G-supported representation length of a centre: least l = a + c + |E| such that
Phi in span(ev_0^{(<a)}, ev_inf^{(<c)}, ev_y (y in E)), E subset mu_n  (ev_0^{(i)} = i-th coefficient,
ev_inf^{(i)} = coefficient of X^{N-1-i}).  A centre is (1,E)-rational with type (a,c) iff it has such a
representation.  Exhaustive over all (a, c, E) with l <= lmax.  Usage: file.jsonl n k r lmax"""

import sys as _sys

if len(_sys.argv) < 6 or (__name__ == "__main__" and len(_sys.argv) > 6):
    _sys.exit("usage: inv_min_gsupport.py FN N K R LMAX")
if __name__ == "__main__":
    import os as _os
    try:
        _n, _k, _r, _lmax = map(int, _sys.argv[2:6])
    except ValueError:
        _sys.exit("usage: inv_min_gsupport.py FN N K R LMAX")
    if not _os.path.isfile(_sys.argv[1]) or _n < 2 or _n & (_n - 1) or not 1 <= _k < _n or _r < 1 or _lmax < 1:
        _sys.exit("usage: inv_min_gsupport.py FN N K R LMAX")

import sys, json
from itertools import combinations
from inv_census_lib import Census
fn, n, k, r, lmax = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
C = Census(n, k); P = C.p; N = n - k
rec = [json.loads(l) for l in open(fn)][0]
s = C.syndrome(rec['w'])          # Phi(X^i) = s_{i+1}
phi = s
def rank(rows):
    A = [list(x) for x in rows]; rk = 0; cols = len(A[0]) if A else 0
    for c in range(cols):
        piv = next((i for i in range(rk, len(A)) if A[i][c] % P), None)
        if piv is None: continue
        A[rk], A[piv] = A[piv], A[rk]; iv = pow(A[rk][c], P - 2, P)
        A[rk] = [x * iv % P for x in A[rk]]
        for i in range(len(A)):
            if i != rk and A[i][c] % P:
                f = A[i][c]; A[i] = [(x - f * y) % P for x, y in zip(A[i], A[rk])]
        rk += 1
    return rk
# functionals as vectors of values on X^0..X^{N-1}; ev_y(X^i) = y^i * (syndrome convention: Phi(X^i)=sum u(x) x^{i+1})
# an error u at y contributes u(y) * y^{i+1}: functional vector (y^{i+1})_i
evy = [[pow(C.pts[j], i + 1, P) for i in range(N)] for j in range(n)]
e0 = [[1 if i == t else 0 for i in range(N)] for t in range(N)]
einf = [[1 if i == N - 1 - t else 0 for i in range(N)] for t in range(N)]
found = None
for l in range(1, lmax + 1):
    for a in range(0, l + 1):
        for c in range(0, l - a + 1):
            m = l - a - c
            base = e0[:a] + einf[:c]
            if a + c > N: continue
            rb = rank(base) if base else 0
            for E in combinations(range(n), m):
                rows = base + [evy[j] for j in E]
                r1 = rank(rows)
                if r1 < l: continue          # dependent, skip (a shorter pattern covers it)
                if rank(rows + [phi]) == r1:
                    found = (l, a, c, E); break
            if found: break
        if found: break
    if found: break
    print(f"no G-supported representation of length {l}", flush=True)
print("minimal representation:", found if found else f"none of length <= {lmax}", "| L =", rec['L'], "| N =", N)
