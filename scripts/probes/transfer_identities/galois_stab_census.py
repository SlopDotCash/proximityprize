"""For every pencil in the given raw files, compute the Galois stabiliser
T = {t odd : (tA,tB,tC) is an F_p-pencil}, the char-0 test, and antipodality pattern.
usage: python3 galois_stab_census.py N d p rawfile [rawfile2 ...]  (all with the same N,d,p)
       python3 galois_stab_census.py --sol N d p solfile   (mitm output; generator = prim-root power)
"""
import sys
from collections import Counter
from pencil_lib import gen_mu, locator_p, mask_to_set, char0_pencil, antipodal
from verify_sol import prim_root, dependent

args = sys.argv[1:]
sol = False
if args[0] == "--sol":
    sol = True
    args = args[1:]
N, d, p = map(int, args[:3])
g = pow(prim_root(p), (p - 1) // N, p) if sol else gen_mu(N, p)
pts = [pow(g, i, p) for i in range(N)]
stats = Counter()
seen = set()
for fn in args[3:]:
    for ln in open(fn):
        if ln.startswith("#") or not ln.strip():
            continue
        parts = ln.split()
        if parts[0] == "SOL":
            parts = parts[1:4]
        masks = tuple(int(x, 16) for x in parts[:3])
        key = tuple(sorted(masks))
        if key in seen:
            continue
        seen.add(key)
        S = [mask_to_set(m, N) for m in masks]
        T = []
        for t in range(1, N, 2):
            Z = [locator_p([pts[(t * i) % N] for i in s], p) for s in S]
            if dependent(*Z, p)[0]:
                T.append(t)
        c0 = char0_pencil(N, *S)
        ap = sum(antipodal(m, N) for m in masks)
        stats[(c0, len(T), ap)] += 1
print("N=%d d=%d p=%d: (char0, |T|, #antipodal fibres) -> count:" % (N, d, p), dict(stats))
