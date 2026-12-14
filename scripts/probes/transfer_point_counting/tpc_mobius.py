#!/usr/bin/env python3
"""Maximum number of x in mu_N with sigma(x) in mu_N for a non-toric Mobius sigma.

A curve of bidegree (1,1) in P^1 x P^1 is the graph of a Mobius map sigma.  It is toric
(a torus coset) iff sigma(x) = c x or sigma(x) = c / x.  We enumerate sigma through
three prescribed point images (normalised x1 = y1 = 1 by rotating source and target)
over F_p for large primes p = 1 mod N; the characteristic-0 count is <= the count mod p
for every p, and equals it for all but finitely many p.

Usage: python3 tpc_mobius.py N p [p ...]
"""

import sys as _sys

if __name__ == "__main__" and (len(_sys.argv) < 2):
    _sys.exit("usage: tpc_mobius.py N [P...]")

import sys
from collections import Counter


def root_of_unity(N, p):
    for g in range(2, p):
        z = pow(g, (p - 1) // N, p)
        if pow(z, N // 2, p) != 1:
            return z
    raise ValueError


def mobius_through(xs, ys, p):
    """Return (a,b,c,d) with sigma(x_i) = y_i, sigma(x) = (a x + b)/(c x + d)."""
    # Solve a x - c x y - d y + b = 0 for i = 1..3: unknowns (a, b, c, d) up to scale.
    rows = [[x % p, 1, (-x * y) % p, (-y) % p] for x, y in zip(xs, ys)]
    # kernel of 3x4 matrix via cofactors
    def det3(m):
        return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
                - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
                + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])) % p
    k = []
    for j in range(4):
        minor = [[r[i] for i in range(4) if i != j] for r in rows]
        k.append(((-1) ** j) * det3(minor) % p)
    return tuple(k)


def count(N, p):
    z = root_of_unity(N, p)
    dom = [pow(z, i, p) for i in range(N)]
    idx = {v: i for i, v in enumerate(dom)}
    best = Counter()
    record = {}
    seen = set()
    for i2 in range(1, N):
        for i3 in range(i2 + 1, N):
            for j2 in range(N):
                for j3 in range(N):
                    if len({0, j2, j3}) < 3:
                        continue
                    a, b, c, d = mobius_through([1, dom[i2], dom[i3]], [1, dom[j2], dom[j3]], p)
                    if (a * d - b * c) % p == 0:
                        continue
                    toric = (b == 0 and c == 0) or (a == 0 and d == 0)
                    if toric:
                        continue
                    key = None
                    # normalise to make dedup cheap
                    for v in (a, b, c, d):
                        if v:
                            inv = pow(v, p - 2, p)
                            key = (a * inv % p, b * inv % p, c * inv % p, d * inv % p)
                            break
                    if key in seen:
                        continue
                    seen.add(key)
                    cnt = 0
                    pts = []
                    for e, x in enumerate(dom):
                        den = (c * x + d) % p
                        if den == 0:
                            continue
                        y = (a * x + b) * pow(den, p - 2, p) % p
                        if y in idx:
                            cnt += 1
                            pts.append((e, idx[y]))
                    best[cnt] += 1
                    if cnt not in record:
                        record[cnt] = (key, pts)
    return best, record


if __name__ == "__main__":
    if len(sys.argv) < 3:
        sys.exit("usage: tpc_mobius.py N p [p ...]")
    try:
        N = int(sys.argv[1])
        primes = [int(p) for p in sys.argv[2:]]
    except ValueError:
        sys.exit("usage: tpc_mobius.py N p [p ...]")
    for p in primes:
        best, rec = count(N, p)
        m = max(best)
        print(f"N={N} p={p}: histogram of point counts (non-toric, normalised): {dict(sorted(best.items()))}")
        print(f"   max {m}: example pairs (exponent x -> exponent y): {rec[m][1]}")
