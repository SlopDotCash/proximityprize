#!/usr/bin/env python3
"""Lane 18: mechanism of the (3,3,2) failures found by s16_l18_dim4_332.py.

For n = 2^nu the numbers |1 - zeta^j| (j odd, 0 < j < n/2) are multiplicatively independent, and
1 - zeta^d = prod over the 2^s solutions j of 2^s j = d (s = v_2(d)).  So a binomial relation
prod_{d in L} (1 - zeta^d) ~ prod_{d in R} (1 - zeta^d) holds up to a root of unity iff the two
multisets of odd classes (+-j) coincide.  For every solution this script
  * checks that multiset identity (an independent exact confirmation of the modulus equation),
  * cancels the differences that agree termwise up to sign, and records the 2-adic valuations of
    what is left on each side (the "profile"): profile () is a termwise solution; ((1,0,0),(1,0,0))
    is one duplication on each side, the mechanism of family T in dimension 3; etc.

usage: s16_l18_dim4_profiles.py N
"""
import sys, itertools, collections
import numpy as np
import s16_l18_dim4_332 as D4

def v2(d):
    s = 0
    while d % 2 == 0:
        d //= 2; s += 1
    return s

def classes(n, d):
    d %= n
    s = v2(d)
    m = d >> s
    step = n >> s
    out = []
    for t in range(1 << s):
        j = (m + t * step) % n
        out.append(min(j, n - j))
    return out

def solutions(n):
    p1 = D4.find_prime(n, 2 ** 31 - 1); p2 = D4.find_prime(n, p1 - n)
    mus = []
    for p in (p1, p2):
        z = D4.root(n, p)
        mus.append([pow(z, i, p) for i in range(n)])
    for b in range(1, n):
        pts = [x for x in range(1, n) if x != b]
        tr = list(itertools.combinations(pts, 3))
        keys = collections.defaultdict(list)
        g = []
        for p, mu in zip((p1, p2), mus):
            gg = {x: (mu[0] - mu[x]) * pow(mu[b] - mu[x], -1, p) % p for x in pts}
            g.append(gg)
        for T in tr:
            k = (g[0][T[0]] * g[0][T[1]] % p1 * g[0][T[2]] % p1,
                 g[1][T[0]] * g[1][T[1]] % p2 * g[1][T[2]] % p2)
            keys[k].append(T)
        for k, lst in keys.items():
            for X, Y in itertools.combinations(lst, 2):
                if set(X) & set(Y):
                    continue
                yield b, X, Y

def main():
    n = int(sys.argv[1])
    prof = collections.Counter(); ex = {}
    bad = 0; tot = 0
    for b, X, Y in solutions(n):
        Xa = np.array([X]); Ya = np.array([Y])
        if not D4.exact_zero(n, 0, b, Xa, Ya)[0]:
            continue
        tot += 1
        L = [(0 - x) % n for x in X] + [(b - y) % n for y in Y]
        R = [(b - x) % n for x in X] + [(0 - y) % n for y in Y]
        cl = collections.Counter(); cr = collections.Counter()
        for d in L: cl.update(classes(n, d))
        for d in R: cr.update(classes(n, d))
        if cl != cr:
            bad += 1
        la = collections.Counter(min(d, n - d) for d in L)
        ra = collections.Counter(min(d, n - d) for d in R)
        lo = sorted((v2(d) for d in (la - ra).elements()), reverse=True)
        ro = sorted((v2(d) for d in (ra - la).elements()), reverse=True)
        key = tuple(sorted([tuple(lo), tuple(ro)]))
        prof[key] += 1
        ex.setdefault(key, (b, X, Y))
    print(f"n = {n}: {tot} solutions (a = 0); odd-class multiset identity fails for {bad}")
    print("profile (valuations of the unmatched differences on the two sides) : count : example")
    for key, c in prof.most_common():
        print(f"  {key} : {c} : (b, J1, J2) = {ex[key]}")

if __name__ == '__main__':
    main()
