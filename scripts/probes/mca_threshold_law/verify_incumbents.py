"""Check that the exact LP capacity model reproduces the five incumbent benchmark attacks."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from head_lp import first_failure_fast as first_failure, collinear_site, noncollinear_site_abstract, lp_capacity

n = 2 ** 30
P1B, P2B = n, 2 * n

def report(name, j, sites, M, k, B, Dq, expect):
    s = n // M
    Rmax = k - 2 - Dq * s
    e = first_failure(j, sites, M, n, k, B, Rmax=Rmax, lo=n // 8)
    print(f"{name:42s} e* = {e}   expected {expect}   {'OK' if e == expect else 'MISMATCH'}")
    return e

# 1. P1 rate 1/4: three collinear heads, cubic pencil on mu_16 (A,B,C three 3-sets)
sites = []
for y in range(16):
    if y in (0, 1, 8):      vals = (0, 0, 'a%d' % y)     # g0=g1 (roots of P)
    elif y in (2, 9, 10):   vals = (0, 'b%d' % y, 0)     # g0=g2
    elif y in (3, 5, 7):    vals = (0, 'c%d' % y, 'c%d' % y)  # g1=g2
    else:                   vals = (0, 'u%d' % y, 'v%d' % y)
    sites.append(collinear_site(vals))
report('P1 rate 1/4 cubic pencil (3 collinear)', 3, sites, 16, n // 4, P1B, 3, 480946859)

# 2. P1 rate 1/2: four collinear heads, septic quartet on mu_16 (table in rate-half-seven-twenty-fourths)
cls = {}
for jj in (0, 1, 8): cls[jj] = [[1, 2, 3], [0]]
for jj in (2, 5, 10): cls[jj] = [[0, 2, 3], [1]]
for jj in (4, 9, 12): cls[jj] = [[0, 1, 3], [2]]
for jj in (6, 13, 14): cls[jj] = [[0, 1, 2], [3]]
cls[3] = [[1, 3], [0], [2]]
cls[11] = [[0, 2], [1], [3]]
cls[15] = [[0, 3], [1, 2]]
cls[7] = [[0], [1], [2], [3]]
sites = []
for y in range(16):
    vals = [None] * 4
    for bi, b in enumerate(cls[y]):
        for h in b:
            vals[h] = 'y%d_%d' % (y, bi)
    sites.append(collinear_site(tuple(vals)))
report('P1 rate 1/2 septic quartet (4 collinear)', 4, sites, 16, n // 2, P1B, 7, 313174699)

# 3. P2 rate 1/4: four noncollinear cubic heads on mu_16
pairs = {(0, 1): (0, 2, 4), (0, 2): (5, 13), (0, 3): (14,), (1, 2): (6,), (1, 3): (7, 15), (2, 3): (8, 10, 12)}
sites = []
for y in range(16):
    blocks = None
    for (a, b), ys in pairs.items():
        if y in ys:
            others = [h for h in range(4) if h not in (a, b)]
            blocks = [(a, b)] + [(h,) for h in others]
    if blocks is None:
        blocks = [(h,) for h in range(4)]
    sites.append(noncollinear_site_abstract(4, blocks))
report('P2 rate 1/4 planar cubic quartet (4 noncoll.)', 4, sites, 16, n // 4, P2B, 3, 553648129)

# 4. P2 rate 1/2: six cyclic Lagrange cubics on mu_8 (vertex v in blocks B_i={i..i+3} mod 6)
sites = []
for y in range(8):
    if y < 6:
        inc = tuple(sorted(i for i in range(6) if (y - i) % 6 in (0, 1, 2, 3)))
        rest = [(h,) for h in range(6) if h not in inc]
        blocks = [inc] + rest
    else:
        blocks = [(h,) for h in range(6)]
    sites.append(noncollinear_site_abstract(6, blocks))
report('P2 rate 1/2 six cyclic cubics (6 noncoll.)', 6, sites, 8, n // 2, P2B, 3, 380283564)
