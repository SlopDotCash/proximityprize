"""Distribution of (e_0, e_inf) over all pencils of an exhaustive census file (enum_pencils output).
usage: python3 ram_census.py N d p rawfile"""
import sys
from collections import Counter
from pencil_lib import read_fibre_census, gen_mu, locator_p, mask_to_set
if len(sys.argv) != 5:
    sys.exit("usage: ram_census.py N d p rawfile")
if not all(x.isascii() and x.isdigit() for x in sys.argv[1:4]):
    sys.exit("usage: ram_census.py N d p rawfile")
try:
    N, d, p = map(int, sys.argv[1:4])
except ValueError:
    sys.exit("N, d and p must be integers")
try:
    parsed = read_fibre_census(sys.argv[4], N, d, p)
except (OSError, ValueError) as error:
    sys.exit(str(error))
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
