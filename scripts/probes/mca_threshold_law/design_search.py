"""Generic Lagrange vertex designs on a quotient mu_M (planar, noncollinear heads).

Heads: for each block (a (D+1)-subset of the vertex sites) the unique planar polynomial pair of
degree <= D in t through the prescribed random vertex points.  Pulled back with
t = X^{n/M} and twisted (a J U + b X J V, J V) so that labels at distinct sites are distinct.
Exact head values over a 64-bit prime with 2^32-th roots of unity give the exact coincidence
partition and foreign-direction counts at every quotient site; head_lp gives the threshold.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: design_search.py")

import random, itertools, sys
from head_lp import first_failure, noncollinear_site_from_points, lp_capacity

p = 18446744069414584321  # 2^64 - 2^32 + 1, 7 is a primitive root
def root_of_unity(M):
    return pow(7, (p - 1) // M, p)

def inv(a):
    return pow(a, p - 2, p)

def lagrange_eval(xs, ys, x):
    tot = 0
    for i, (xi, yi) in enumerate(zip(xs, ys)):
        num, den = 1, 1
        for j, xj in enumerate(xs):
            if j != i:
                num = num * (x - xj) % p
                den = den * (xi - xj) % p
        tot = (tot + yi * num * inv(den)) % p
    return tot

def design_sites(M, D, vertices, blocks, rng):
    w = root_of_unity(M)
    pts = {v: (rng.randrange(p), rng.randrange(p)) for v in vertices}
    ys = [pow(w, y, p) for y in range(M)]
    heads = []
    for b in blocks:
        xs = [ys[v] for v in b]
        U = [lagrange_eval(xs, [pts[v][0] for v in b], ys[y]) for y in range(M)]
        V = [lagrange_eval(xs, [pts[v][1] for v in b], ys[y]) for y in range(M)]
        heads.append((U, V))
    sites = []
    for y in range(M):
        points = [(h[0][y], h[1][y]) for h in heads]
        sites.append(noncollinear_site_from_points(points, p))
    return sites

def evaluate(M, D, vertices, blocks, n, k, B, rng, lo=None):
    sites = design_sites(M, D, vertices, blocks, rng)
    s = n // M
    Rmax = k - 2 - D * s
    if Rmax < 0:
        return None
    return first_failure(len(blocks), sites, M, n, k, B, Rmax=Rmax, lo=lo if lo is not None else 0)

if __name__ == '__main__':
    rng = random.Random(1)
    n = 2 ** 30
    # sanity: six cyclic cubics on mu_8 at rate 1/2, B = 2n
    blocks = [tuple(sorted(((i + a) % 6) for a in range(4))) for i in range(6)]
    print('cyclic cubics:', evaluate(8, 3, list(range(6)), blocks, n, n // 2, 2 * n, rng, lo=n // 4))
    # ten secants on five vertex fibres (D = 1) on mu_8
    blocks = list(itertools.combinations(range(5), 2))
    print('ten secants, 5 vertices, mu_8:', evaluate(8, 1, list(range(5)), blocks, n, n // 2, 2 * n, rng, lo=n // 4))
