#!/usr/bin/env python3
"""Depth of vanishing sums of n-th roots of unity modulo p (Teichmuller lifts).

For w = 4: count 4-subsets {a,b,c,d} of mu_n in F_p with a+b+c+d = 0 mod p, and how many of
their Teichmuller lifts vanish mod p^2 and mod p^3.  Characteristic-0 vanishing 4-sums in a
2-group are exactly the unions of two antipodal pairs: C(n/2, 2) of them.
usage: sum_depth.py n p [n p ...]
"""
import sys
from itertools import combinations
from math import comb


def elt(n, p):
    for a in range(2, p):
        g = pow(a, (p - 1) // n, p)
        if pow(g, n // 2, p) != 1:
            return g


def run(n, p, K=3):
    q = p ** K
    g = elt(n, p)
    t = g
    for _ in range(K):
        t = pow(t, p, q)
    pts = [pow(t, i, q) for i in range(n)]
    # pair sums mod p -> list of (i, j)
    table = {}
    for i in range(n):
        for j in range(i + 1, n):
            table.setdefault((pts[i] + pts[j]) % p, []).append((i, j))
    hist = {}
    char0 = 0
    seen = 0
    for s, lst in table.items():
        other = table.get((-s) % p)
        if other is None:
            continue
        for (i, j) in lst:
            for (k, l) in other:
                if i < k and len({i, j, k, l}) == 4:
                    # each 4-set is produced once per way of splitting with min element first: 3 splits
                    val = (pts[i] + pts[j] + pts[k] + pts[l]) % q
                    if val == 0:
                        d = K
                    else:
                        d = 0
                        while val % p == 0:
                            val //= p
                            d += 1
                    hist[d] = hist.get(d, 0) + 1
    # i<k with i the smallest of pair (i,j), k smallest of (k,l): the global minimum is i, and the
    # 4-set {i,j,k,l} arises for each of the 3 choices of partner j of i.
    hist = {d: c // 3 for d, c in hist.items()}
    c0 = comb(n // 2, 2)
    tot = sum(hist.values())
    acc = tot - c0
    print("n=%d p=%d: %d vanishing 4-sums mod p; %d characteristic-0 (two antipodal pairs); "
          "depth histogram %s; random model for accidents of depth>=2: %.2f"
          % (n, p, tot, c0, dict(sorted(hist.items())), (comb(n, 4) - c0) / p ** 2))


if __name__ == "__main__":
    a = sys.argv[1:]
    if not a or a[0] in ("-h", "--help"):
        print(__doc__)
    else:
        for i in range(0, len(a), 2):
            run(int(a[i]), int(a[i + 1]))
