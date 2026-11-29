"""Distribution of (e_0, e_inf) over all pencils of an exhaustive census file (enum_pencils output).
usage: python3 ram_census.py N d p rawfile"""
import sys
from collections import Counter
from pencil_lib import gen_mu, locator_p, mask_to_set
N, d, p = map(int, sys.argv[1:4])
g = gen_mu(N, p)
pts = [pow(g, i, p) for i in range(N)]
st = Counter()
for ln in open(sys.argv[4]):
    if ln.startswith('#') or not ln.strip():
        continue
    S = [mask_to_set(int(x, 16), N) for x in ln.split()]
    Z = [locator_p([pts[i] for i in s], p) for s in S]
    Zr = [locator_p([pts[(-i) % N] for i in s], p) for s in S]
    ram = lambda Zs: next(k for k in range(1, d + 1) if len(set(Zz[d - k] for Zz in Zs)) > 1)
    st[(ram(Zr), ram(Z))] += 1
print("N=%d d=%d p=%d (e_0, e_inf) -> count:" % (N, d, p), dict(st))
