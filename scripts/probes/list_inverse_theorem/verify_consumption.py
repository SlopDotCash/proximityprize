#!/usr/bin/env python3
"""Check the consumption lemma used in the refined Theorem A count: for every (e-2)-set R of type Z (Phi_R = 0) or
S-in-G (Phi_R singular with root in G \\ R) there is exactly one list member S0 with |S0| <= e-1 and |S0 \\ R| <= 1, and
for every member S0 of size <= e-1 the number of such R is C(n-|S0|, e-2-|S0|) + |S0| C(n-|S0|, e-1-|S0|).
Centres: sparse centres (codeword + few errors) and product + anchors tuned to have members at agreement k+2."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: verify_consumption.py")

import random
from itertools import combinations
from math import comb as _comb
def comb(a, b):
    return _comb(a, b) if 0 <= b <= a else 0
from pgtools import Fld, P62, exact_list
n = 16
F = Fld(P62, n); p = F.p
rng = random.Random(5)
def check(k, phi, label):
    N = n - k; e = N - 1
    mem = exact_list(F, phi, k, 1, return_sets=True)
    low = [S for S in mem if len(S) <= e - 1]
    pred = sum(comb(n - len(S), e - 2 - len(S)) + len(S) * comb(n - len(S), e - 1 - len(S)) for S in low)
    cnt = 0; multi = 0
    for R in combinations(range(n), e - 2):
        Z = F.locator(R)
        A = sum(a * phi[i] for i, a in enumerate(Z)) % p
        B = sum(a * phi[i + 1] for i, a in enumerate(Z)) % p
        C = sum(a * phi[i + 2] for i, a in enumerate(Z)) % p
        typ = None
        if A == B == C == 0:
            typ = "Z"
        elif (A * C - B * B) % p == 0:
            # root x0 of the singular form: (A, B, C) ~ (1, x0, x0^2) or ev_inf
            if A:
                x0 = B * F.inv(A) % p
                if x0 in F.idx and F.idx[x0] not in R:
                    typ = "S"
        if typ:
            cnt += 1
            owners = [S for S in low if len(set(S) - set(R)) <= 1]
            if len(owners) != 1:
                multi += 1
    print(f"{label}: members {len(mem)} (low {len(low)}), consumed R {cnt}, predicted {pred}, R with !=1 owner: {multi}")
    return cnt == pred and multi == 0
ok = True
for k in [8, 4]:
    N = n - k
    for tr in range(3):
        w = [0] * n
        for y in rng.sample(range(n), rng.randrange(2, N - 1)):
            w[y] = rng.randrange(1, p)
        ok &= check(k, F.phi_from_w(w, k), f"k={k} sparse #{tr}")
    # product centre with one anchor tuned so some members reach agreement k+2
    w = [(pow(x, k, p) + F.inv(x)) % p for x in F.pts]
    y = 3
    from collections import Counter
    vals = Counter()
    for A in combinations([i for i in range(n) if i != y], k + 1):
        ZA = F.locator(A)
        if ZA[0] != 1: continue
        xv = F.pts[y]
        vals[(pow(xv, k + 1, p) + ZA[0] - F.evalp(ZA, xv)) * F.inv(xv) % p] += 1
    w[y] = vals.most_common(1)[0][0]
    ok &= check(k, F.phi_from_w(w, k), f"k={k} product + tuned anchor")
print("ALL OK" if ok else "FAIL")
