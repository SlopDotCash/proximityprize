#!/usr/bin/env python3
"""For non-toric Mobius graphs y = sigma(x) on mu_N^2 (char-0 proxy: large p), tabulate the point
count P against |S| (places with x or y in {0, inf}); chi = |S| - 2.  Reports max P for each |S|.
Usage: python3 tpc_mobius_S.py N p"""

import sys as _sys

if len(_sys.argv) < 3 or (__name__ == "__main__" and len(_sys.argv) > 3):
    _sys.exit("usage: tpc_mobius_S.py N P")

import sys
sys.path.insert(0, __import__('os').path.dirname(__file__))
from tpc_cyclo import valid_field
from tpc_mobius import root_of_unity, mobius_through

try:
    N, p = int(sys.argv[1]), int(sys.argv[2])
except ValueError:
    sys.exit("usage: tpc_mobius_S.py N P")
if N < 4 or not valid_field(N, p):
    sys.exit("usage: tpc_mobius_S.py N P")
z = root_of_unity(N, p)
dom = [pow(z, i, p) for i in range(N)]
idx = {v: i for i, v in enumerate(dom)}
best = {}
seen = set()
for i2 in range(1, N):
    for i3 in range(i2 + 1, N):
        for j2 in range(N):
            for j3 in range(N):
                if len({0, j2, j3}) < 3:
                    continue
                a, b, c, d = mobius_through([1, dom[i2], dom[i3]], [1, dom[j2], dom[j3]], p)
                if (a * d - b * c) % p == 0 or (b == 0 and c == 0) or (a == 0 and d == 0):
                    continue
                for v in (a, b, c, d):
                    if v:
                        iv = pow(v, p - 2, p); key = (a*iv % p, b*iv % p, c*iv % p, d*iv % p); break
                if key in seen:
                    continue
                seen.add(key)
                # S: (0, sigma(0)), (inf, sigma(inf)), (sigma^-1(0), 0), (sigma^-1(inf), inf)
                s0 = 'inf' if d == 0 else (b * pow(d, p - 2, p) % p)
                si = 'inf' if c == 0 else (a * pow(c, p - 2, p) % p)
                pts = {('0', str(s0)), ('inf', str(si))}
                # preimages of 0 and inf
                z0 = 'inf' if a == 0 else ((-b) * pow(a, p - 2, p) % p)
                zi = 'inf' if c == 0 else ((-d) * pow(c, p - 2, p) % p)
                name = lambda t: '0' if t == 0 else ('inf' if t == 'inf' else str(t))
                pts |= {(name(z0), '0'), (name(zi), 'inf')}
                S = len(pts)
                cnt = 0
                for x in dom:
                    den = (c * x + d) % p
                    if den and ((a * x + b) * pow(den, p - 2, p) % p) in idx:
                        cnt += 1
                if cnt > best.get(S, (-1,))[0]:
                    best[S] = (cnt, key)
for S in sorted(best):
    cnt, key = best[S]
    print(f"N={N} p={p}: |S|={S} chi={S-2}: max P = {cnt}; profile x=chi/N={(S-2)/N:.4f}, y=P/N={cnt/N:.4f}")
