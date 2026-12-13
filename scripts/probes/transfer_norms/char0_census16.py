"""Characteristic-0 census of split pencils (three full fibres) on mu_16.
Enumerate over a prime p > 2^89 (p = 1 mod 16; norm transfer threshold 2^{(2d+1)16/2} <= 2^88
for d <= 5), then verify every configuration exactly in Z[zeta_16]."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: char0_census16.py")

import json, time
from common import *
n = 16
k = (2**89) // n + 1
while not is_probable_prime(k*n+1):
    k += 1
P = k*n+1
print("big prime", P, P.bit_length())
cyc = Cyc(n)
out = {}
for d in [2,3,4,5]:
    t=time.time()
    g, F = enumerate_split_pencils(P, n, d)
    ok = all(is_char0_pencil(cyc, *tr) for tr in F)
    rot = set()
    for tr in F:
        best=None
        for s in range(n):
            img = tuple(sorted(tuple(sorted((e+s)%n for e in S)) for S in tr))
            if best is None or img<best: best=img
        rot.add(best)
    dih = set(dihedral_canon(tr, n) for tr in F)
    gal = set(galois_dihedral_canon(tr, n) for tr in F)
    print(f"d={d}: unordered triples={len(F)}, classes mod rotation={len(rot)}, mod dihedral={len(dih)}, mod Galois*rotation={len(gal)}, all exact char-0: {ok}, {time.time()-t:.1f}s", flush=True)
    out[d] = sorted(F)
json.dump({str(d): v for d, v in out.items()}, open("char0_pencils16.json","w"))
