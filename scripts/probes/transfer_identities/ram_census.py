"""Distribution of (e_0, e_inf) over all pencils of an exhaustive census file (enum_pencils output).
usage: python3 ram_census.py N d p rawfile"""
import sys
from collections import Counter
from pencil_lib import gen_mu, locator_p, mask_to_set
if len(sys.argv) != 5:
    sys.exit("usage: ram_census.py N d p rawfile")
try:
    N, d, p = map(int, sys.argv[1:4])
except ValueError:
    sys.exit("N, d and p must be integers")
if N < 2 or N % 2 or d < 1 or p <= 1 or (p - 1) % N:
    sys.exit("N must be even and at least 2, d positive, and p a prime "
             "congruent to 1 mod N")
try:
    lines = [ln for ln in open(sys.argv[4])
             if ln.strip() and not ln.startswith('#')]
except OSError as error:
    sys.exit(f"cannot read {sys.argv[4]}: {error.strerror or error}")
if not lines:
    sys.exit(f"{sys.argv[4]}: no census lines to count")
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
    parsed.append(masks)
g = gen_mu(N, p)
pts = [pow(g, i, p) for i in range(N)]
st = Counter()
for masks in parsed:
    S = [mask_to_set(m, N) for m in masks]
    Z = [locator_p([pts[i] for i in s], p) for s in S]
    Zr = [locator_p([pts[(-i) % N] for i in s], p) for s in S]
    ram = lambda Zs: next(k for k in range(1, d + 1) if len(set(Zz[d - k] for Zz in Zs)) > 1)
    st[(ram(Zr), ram(Z))] += 1
print("N=%d d=%d p=%d (e_0, e_inf) -> count:" % (N, d, p), dict(st))
