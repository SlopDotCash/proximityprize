"""Classify an exhaustive census file: char-0 reductions vs mod-p-only, antipodality, parity cosets.
usage: python3 classify_raw.py N d p rawfile
"""
import sys
from collections import Counter
from pencil_lib import mask_to_set, char0_pencil, antipodal, same_parity
N, d, p = map(int, sys.argv[1:4])
lines = [l for l in open(sys.argv[4]) if l.strip() and not l.startswith('#')]
st = Counter()
for ln in lines:
    masks = [int(x, 16) for x in ln.split()]
    S = [mask_to_set(m, N) for m in masks]
    c0 = char0_pencil(N, *S)
    ap = sum(antipodal(m, N) for m in masks)
    sp = sum(same_parity(m, N) for m in masks)
    st[("char0" if c0 else "modp", "antipodal=%d" % ap, "oneparity=%d" % sp)] += 1
print("N=%d d=%d p=%d classes=%d:" % (N, d, p, len(lines)), dict(st))
