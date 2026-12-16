"""Classify an exhaustive census file: char-0 reductions vs mod-p-only, antipodality, parity cosets.
usage: python3 classify_raw.py N d p rawfile
"""
import sys
from collections import Counter
from pencil_lib import read_fibre_census, mask_to_set, char0_pencil, antipodal, same_parity
if len(sys.argv) != 5:
    sys.exit("usage: classify_raw.py N d p rawfile")
if not all(x.isascii() and x.isdigit() for x in sys.argv[1:4]):
    sys.exit("usage: classify_raw.py N d p rawfile")
try:
    N, d, p = map(int, sys.argv[1:4])
except ValueError:
    sys.exit("N, d and p must be integers")
try:
    parsed = read_fibre_census(sys.argv[4], N, d, p)
except (OSError, ValueError) as error:
    sys.exit(str(error))
st = Counter()
for masks in parsed:
    S = [mask_to_set(m, N) for m in masks]
    c0 = char0_pencil(N, *S)
    ap = sum(antipodal(m, N) for m in masks)
    sp = sum(same_parity(m, N) for m in masks)
    st[("char0" if c0 else "modp", "antipodal=%d" % ap, "oneparity=%d" % sp)] += 1
print("N=%d d=%d p=%d classes=%d:" % (N, d, p, len(parsed)), dict(st))
