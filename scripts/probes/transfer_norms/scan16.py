"""Scan primes p = 1 mod 16: enumerate split pencils of degrees 2..5 on mu_16 in F_p,
separate reductions of char-0 pencils from accidental ones, record invariants."""

import sys as _sys

if len(_sys.argv) != 5:
    _sys.exit("usage: scan16.py LO HI DEGREES OUTNAME")

import json, sys, time
from common import *
n = 16
cyc = Cyc(n)
try:
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    degs = [int(x) for x in sys.argv[3].split(",")]
except ValueError:
    sys.exit("usage: scan16.py LO HI DEGREES OUTNAME")
if any(d not in (2, 3, 4, 5) for d in degs) or len(set(degs)) != len(degs):
    sys.exit("usage: scan16.py LO HI DEGREES OUTNAME")
outname = sys.argv[4]
if lo < 2 or hi < lo or not outname:
    sys.exit("usage: scan16.py LO HI DEGREES OUTNAME")
char0 = {int(d): set(tuple(tuple(S) for S in tr) for tr in v) for d, v in json.load(open("char0_pencils16.json")).items()}
res = []
for p in primes_1_mod(n, lo, hi):
    t = time.time()
    for d in degs:
        g, F = enumerate_split_pencils(p, n, d)
        acc = [tr for tr in F if tr not in char0[d]]
        nchar0 = len(F) - len(acc)
        cls = sorted(set(dihedral_canon(tr, n) for tr in acc))
        res.append(dict(p=p, d=d, g=g, total=len(F), char0=nchar0, accidental=len(acc), acc_classes=[list(map(list, c)) for c in cls]))
        print(f"p={p} d={d} total={len(F)} char0={nchar0} accidental={len(acc)} classes={len(cls)}", flush=True)
    json.dump(res, open(outname, "w"))
