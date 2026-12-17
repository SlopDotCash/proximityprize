#!/usr/bin/env python3
"""Apolar structure (d_1, b, torus multiplicities, G-roots) of the best rational-type centre of each shape
(bottom a, top b coefficients shared) on mu_16, and its exact list.  Field P1 (as in the profile)."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: rational_structure.py")

from itertools import combinations
from collections import Counter
from pgtools import Fld, P1, structure, exact_list
def best_rational(F, k, t, a, bb):
    p = F.p
    cnt = Counter(); rep = {}
    for S in combinations(range(16), t):
        Z = F.locator(S)
        bot = tuple(Z[:a]); top = tuple(Z[t - bb + 1: t + 1])
        if bb >= 1:
            key = bot + top[:-1]
        else:
            iv = F.inv(bot[0]); key = tuple(x * iv % p for x in bot)
        cnt[key] += 1; rep.setdefault(key, S)
    key, m = cnt.most_common(1)[0]
    Z0 = F.locator(rep[key])
    Wt = [0] * (t + 1)
    for i in range(a): Wt[i] = Z0[i]
    for i in range(t - bb + 1, t + 1): Wt[i] = Z0[i]
    w = [F.evalp(Wt, x) * F.inv(pow(x, a, p)) % p for x in F.pts]
    return m, w
F = Fld(P1, 16)
for (k, t) in [(8, 9), (8, 11), (4, 5), (4, 7), (2, 3), (2, 4), (2, 5)]:
    r = t - k
    best = None
    for a in range(0, r + 2):
        bb = r + 1 - a
        m, w = best_rational(F, k, t, a, bb)
        if best is None or m > best[0]:
            best = (m, a, bb, w)
    m, a, bb, w = best
    phi = F.phi_from_w(w, k)
    L = exact_list(F, phi, k, r)
    print(f"k={k} t={t} (r={r}): best rational shape (bottom {a}, top {bb}), class {m}, exact list {L}, structure {structure(F, phi, k, r)}")
