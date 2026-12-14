#!/usr/bin/env python3
"""Rational-type lists on mu_s: classes of t-subsets S by (bottom a, top b) coefficients of Z_S,
a + b = r + 1, r = t - k.  For the best class of each type, build the centre w = W~/X^a and compute
its exact list (all codewords, all agreement sizes >= t)."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: rational_classes.py")

import os, sys
from itertools import combinations
from collections import Counter
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'structured_list_profile'))
from smallq import Field, P1, word_list_fast

def key_of(F, Z, a, b, t):
    p = F.p
    bot = Z[:a]
    top = Z[t - b + 1: t + 1] if b >= 1 else []
    if b >= 1:
        return tuple(bot) + tuple(top[:-1])  # leading coefficient is 1
    c0inv = pow(bot[0], p - 2, p)
    return tuple(x * c0inv % p for x in bot)

def run(s, k, t, verify=True, p=P1):
    F = Field(p, s)
    r = t - k
    out = []
    Zs = {}
    for S in combinations(range(s), t):
        Zs[S] = F.locator(S)
    for a in range(0, r + 2):
        b = r + 1 - a
        cnt = Counter()
        rep = {}
        for S, Z in Zs.items():
            kk = key_of(F, Z, a, b, t)
            cnt[kk] += 1
            rep.setdefault(kk, S)
        best_key, best = cnt.most_common(1)[0]
        listsize = None
        if verify:
            S0 = rep[best_key]
            Z0 = Zs[S0]
            # W~ = bottom a + top b coefficients of Z_S0
            W = [0] * (t + 1)
            for i in range(a):
                W[i] = Z0[i]
            for i in range(t - b + 1, t + 1):
                W[i] = Z0[i]
            w = []
            for j in range(s):
                x = F.pts[j]
                val = F.evalp(W, x) * pow(pow(x, a, p), p - 2, p) % p
                w.append(val)
            L = word_list_fast(F, w, k, t)
            listsize = len(L)
            sizes = Counter(len(A) for A in L.values())
        out.append((a, b, best, len(cnt), listsize, dict(sizes) if verify else None))
    return out

if __name__ == "__main__":
    cases = []
    for s in [8, 16]:
        for den in [2, 4, 8, 16]:
            if s % den: continue
            k = s // den
            if k < 1: continue
            for r in [1, 2, 3]:
                t = k + r
                e = s - t
                if 2 * e <= s - k:   # unique decoding
                    continue
                cases.append((s, k, t))
    for (s, k, t) in cases:
        res = run(s, k, t, verify=(k <= 8))
        print(f"s={s} k={k} t={t} (e={s-t}):")
        for (a, b, best, ncls, L, sizes) in res:
            print(f"   (bottom a={a}, top b={b}): max class {best} of {ncls} classes; centre list {L} {sizes}")
        sys.stdout.flush()
