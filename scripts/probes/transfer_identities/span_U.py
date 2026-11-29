"""dim U, U = span{Z_A(X), Z_B(X), Z_A(-X), Z_B(-X)} over F_p (the pencil and its antipodal image),
and the number of x in mu_n with x, -x in one fibre (roots of Omega on mu_n).
dim U = 2 <=> the pencil is preserved by x -> -x; dim U = 3 <=> some member of the pencil is even or odd.
usage: python3 span_U.py [--sol] N d p file
"""
import sys
from collections import Counter
from pencil_lib import gen_mu, locator_p, mask_to_set
from verify_sol import prim_root

def rank_mod_p(rows, p):
    rows = [list(r) for r in rows]
    rk, col = 0, 0
    ncol = len(rows[0])
    for col in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] % p), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][col], p - 2, p)
        rows[rk] = [x * inv % p for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col] % p:
                f = rows[i][col]
                rows[i] = [(x - f * y) % p for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk

args = sys.argv[1:]
sol = args[0] == "--sol"
if sol:
    args = args[1:]
N, d, p = map(int, args[:3])
g = pow(prim_root(p), (p - 1) // N, p) if sol else gen_mu(N, p)
pts = [pow(g, i, p) for i in range(N)]
seen = set(); stats = Counter()
for ln in open(args[3]):
    if ln.startswith("#") or not ln.strip():
        continue
    parts = ln.split()
    if parts[0] == "SOL":
        parts = parts[1:4]
    masks = tuple(int(x, 16) for x in parts[:3])
    if tuple(sorted(masks)) in seen:
        continue
    seen.add(tuple(sorted(masks)))
    S = [mask_to_set(m, N) for m in masks]
    ZA, ZB = (locator_p([pts[i] for i in s], p) for s in S[:2])
    neg = lambda P: [(c if k % 2 == 0 else -c) % p for k, c in enumerate(P)]
    r = rank_mod_p([ZA, ZB, neg(ZA), neg(ZB)], p)
    same = sum(1 for s in S for i in s if (i + N // 2) % N in s)
    stats[(r, same)] += 1
print("N=%d d=%d p=%d: (dim U, #{x: x,-x same fibre}) -> count %s" % (N, d, p, dict(stats)))
