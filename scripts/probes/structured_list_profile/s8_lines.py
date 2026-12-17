#!/usr/bin/env python3
"""Examine the maximal lists at s=8, k=2, t=3 (lines through >= 3 of 8 graph points over mu_8)."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: s8_lines.py")

from rich_hyperplanes import Rich
from smallq import P1
from collections import Counter
R = Rich(8, 5, P1)
res, th = R.top(7)
seen = []
for phi, cnt in res.items():
    L, mins = R.true_list(phi)
    if L < 7: continue
    agr = sorted(tuple(j for j in range(8) if not (m >> j & 1)) for m in mins)  # agreement sets = complements
    nz = tuple(i for i, x in enumerate(phi) if x)
    # rational test: all members share bottom a and top b coefficients of agreement locators, a+b=2
    F = R.F; p = R.p
    Zs = [F.locator(S) for S in agr]
    sizes = Counter(len(S) for S in agr)
    def shared(a, b):
        keys = set()
        for S, Z in zip(agr, Zs):
            t = len(S)
            if t != 3: return False
            bot = tuple(Z[:a]); top = tuple(Z[t - b + 1:t + 1]) if b else ()
            if b == 0:
                inv = pow(bot[0], p - 2, p); bot = tuple(x * inv % p for x in bot)
            keys.add(bot + top)
        return len(keys) == 1
    rat = [ (a, 2 - a) for a in range(3) if shared(a, 2 - a)]
    seen.append((nz, agr, dict(sizes), rat))
types = Counter((len(x[0]), tuple(sorted(x[2].items())), tuple(x[3])) for x in seen)
print("maximal (list 7) centres found (top-level y=0 normal form):", len(seen))
for k, v in types.items():
    print("  #nonzero Phi coords, agreement-size profile, rational types:", k, "count", v)
for nz, agr, sz, rat in seen[:6]:
    print("  ", nz, agr, sz, rat)
