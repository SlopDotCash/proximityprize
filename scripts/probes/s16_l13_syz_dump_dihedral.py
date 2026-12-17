#!/usr/bin/env python3
"""Lane 13 (swarm 2026-12-16): dihedral stabilizers of the non-generic triples of a census dump.

usage: s16_l13_syz_dump_dihedral.py n d dumpfile

The dihedral group of order 2n acts on exponents mod n by rotations i -> i + s and reflections
i -> s - i (x -> g^s x and x -> g^s / x on mu_n).  For every dumped triple {A, B, C} (delta1
below generic) this prints, per delta1, the histogram of
   (#rotations, #reflections) that map the unordered triple to itself, and
   (#rotations, #reflections) that fix each of the three sets.
A triple with trivial stabilizer (1, 0) has no dihedral symmetry at all.
"""
import sys
from collections import Counter

def main():
    n, d, path = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    full = (1 << n) - 1
    def rot(m, s):
        s %= n
        return ((m << s) | (m >> (n - s))) & full
    refl0 = {}
    def refl(m, s):
        r = 0
        i = 0
        while m:
            if m & 1: r |= 1 << ((s - i) % n)
            m >>= 1; i += 1
        return r
    hist = {}
    for line in open(path):
        f = line.split()
        if len(f) != 4: continue
        T = [int(f[0], 16), int(f[1], 16), int(f[2], 16)]; d1 = int(f[3])
        S = frozenset(T)
        tr = sum(1 for s in range(n) if frozenset(rot(m, s) for m in T) == S)
        tf = sum(1 for s in range(n) if frozenset(refl(m, s) for m in T) == S)
        sr = sum(1 for s in range(n) if all(rot(m, s) == m for m in T))
        sf = sum(1 for s in range(n) if all(refl(m, s) == m for m in T))
        hist.setdefault(d1, Counter())[(tr, tf, sr, sf)] += 1
    gen = (3 * d) // 2
    for d1 in sorted(hist):
        cls = "floor" if d1 == d else ("MIDDLE" if d1 <= gen - 2 else "near-balance")
        tot = sum(hist[d1].values())
        print(f"n={n} d={d} delta1={d1} ({cls}) total={tot}")
        for k, v in sorted(hist[d1].items()):
            print(f"   triple-stabilizer rot={k[0]} refl={k[1]} | setwise rot={k[2]} refl={k[3]} : {v}")

if __name__ == "__main__":
    main()
