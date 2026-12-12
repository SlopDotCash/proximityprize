"""Classify an exhaustive census file: char-0 reductions vs mod-p-only, antipodality, parity cosets.
usage: python3 classify_raw.py N d p rawfile
"""
import sys
from collections import Counter
from pencil_lib import mask_to_set, char0_pencil, antipodal, same_parity
if len(sys.argv) != 5:
    sys.exit("usage: classify_raw.py N d p rawfile")
try:
    N, d, p = map(int, sys.argv[1:4])
except ValueError:
    sys.exit("N, d and p must be integers")
if N < 2 or N % 2 or d < 1 or p <= 1:
    sys.exit("N must be even and at least 2, d positive, and p greater than 1")
try:
    lines = [l for l in open(sys.argv[4]) if l.strip() and not l.startswith('#')]
except OSError as error:
    sys.exit(f"cannot read {sys.argv[4]}: {error.strerror or error}")
if not lines:
    sys.exit(f"{sys.argv[4]}: no census lines to classify")
parsed = []
for ln in lines:
    try:
        masks = [int(x, 16) for x in ln.split()]
    except ValueError:
        sys.exit(f"malformed census line: {ln.strip()!r}")
    if len(masks) != 3 or any(not 0 <= m < (1 << N) for m in masks):
        sys.exit(f"census line must have three masks using bits below N: {ln.strip()!r}")
    if any(bin(m).count("1") != d for m in masks):
        sys.exit(f"each fibre mask must have exactly d={d} bits: {ln.strip()!r}")
    if masks[0] & masks[1] or masks[0] & masks[2] or masks[1] & masks[2]:
        sys.exit(f"fibre masks must be disjoint: {ln.strip()!r}")
    parsed.append(masks)
st = Counter()
for masks in parsed:
    S = [mask_to_set(m, N) for m in masks]
    c0 = char0_pencil(N, *S)
    ap = sum(antipodal(m, N) for m in masks)
    sp = sum(same_parity(m, N) for m in masks)
    st[("char0" if c0 else "modp", "antipodal=%d" % ap, "oneparity=%d" % sp)] += 1
print("N=%d d=%d p=%d classes=%d:" % (N, d, p, len(lines)), dict(st))
