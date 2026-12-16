#!/usr/bin/env python3
"""2-adic potential sieve for split pencils on 2-power roots of unity (characteristic 0).

If Z_A, Z_B, Z_G (monic vanishing polynomials of pairwise disjoint m-subsets of mu_n, n = 2^L)
are linearly dependent over a field of characteristic 0, then taking the valuation at the
unique prime above 2 of  lam*Z_A(x) = -(1-lam)*Z_B(x)  (x in G)  gives:
    V_A - V_B is constant on G,   V_B - V_G constant on A,   V_A - V_G constant on B,
where V_S(x) = sum_{s in S} 2^{v_2(x - s)}  (exponents mod n).
We count triples passing this purely combinatorial sieve and compare with the exact pencils.
"""
import sys, itertools
from collections import defaultdict
sys.path.insert(0, '.')
from probe_split_pencil_census_char0 import exact_check

def v2(d, n):
    d %= n
    v = 0
    while d % 2 == 0:
        d //= 2; v += 1
    return v

def main(n, m):
    W = [[0]*n for _ in range(n)]
    for x in range(n):
        for s in range(n):
            if x != s:
                W[x][s] = 2 ** v2(x - s, n)
    def V(S):
        return [sum(W[x][s] for s in S) for x in range(n)]
    sieve_pass = 0; exact_pass = 0; pairs = 0
    seen = set()
    for Arest in itertools.combinations(range(1, n), m - 1):
        A = (0,) + Arest
        As = set(A); VA = V(A)
        rem = [i for i in range(n) if i not in As]
        for B in itertools.combinations(rem, m):
            Bs = set(B); pairs += 1
            VB = None
            comp = [i for i in rem if i not in Bs]
            if len(comp) < m: continue
            VB = V(B)
            buckets = defaultdict(list)
            for x in comp:
                buckets[VA[x] - VB[x]].append(x)
            for key, pts in buckets.items():
                if len(pts) < m: continue
                for G in itertools.combinations(pts, m):
                    VG = V(G)
                    if len({VB[x] - VG[x] for x in A}) != 1: continue
                    if len({VA[x] - VG[x] for x in B}) != 1: continue
                    rec = frozenset([frozenset(A), frozenset(B), frozenset(G)])
                    if rec in seen: continue
                    seen.add(rec)
                    sieve_pass += 1
                    if exact_check(list(A), list(B), list(G), n):
                        exact_pass += 1
    print(f"n={n} m={m}: (A,B) pairs={pairs}; triples passing 2-adic sieve={sieve_pass}; of which exact split pencils={exact_pass}")

if __name__ == "__main__":
    if len(sys.argv) < 3:
        sys.exit("usage: probe_split_pencil_two_adic_sieve.py N M [M ...]")
    if not all(a.isascii() and a.isdigit() for a in sys.argv[1:]):
        sys.exit("usage: probe_split_pencil_two_adic_sieve.py N M [M ...]")
    try:
        n = int(sys.argv[1])
        ms = [int(m) for m in sys.argv[2:]]
    except ValueError:
        sys.exit("usage: probe_split_pencil_two_adic_sieve.py N M [M ...]")
    if len(set(ms)) != len(ms):
        sys.exit("each m must not repeat an earlier m")
    # The valuation formula V_S(x) = sum 2^v2(x - s) is the 2-adic
    # potential only for n = 2^L (the unique prime above 2 in Z[zeta_n]),
    # and the exact check it feeds has the same restriction.  For n=18,
    # m=3 the sieve reported 253 passing triples of which 10 exact, where
    # mu_18 has 604 split-pencil triples.  Three pairwise disjoint
    # m-subsets also need 3m <= n.
    if n < 4 or n & (n - 1):
        sys.exit("n must be a power of two at least 4")
    if any(m < 1 or 3 * m > n for m in ms):
        sys.exit("each m must satisfy 1 <= m and 3m <= n")
    for m in ms:
        main(n, m)
