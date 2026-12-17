"""Exact charges for splitting the plane curve into its pole components.

This uses the same 240 ordinary exponents and 15 high-valuation exponents
as the single-anchor proof, with fewer available positions after exposing
the defects and the disjoint completions. All price computations are exact.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb as C, prod

from probe_list_coupled_directions import coupled, window_budget
from probe_list_uniform_anchor import (
    BLS, BUDGET as B, RADII, PRICE, MOMENT, bound, exact_cap, sqrt_lo, sqrt_hi,
)


def check(condition):
    if not condition:
        raise AssertionError("pole-component calculation failed")


def graphs():
    """Enumerate the candidate incidence graphs on the six poles."""
    vertices = range(6)
    pairs = list(combinations(vertices, 2))
    counts = [0, 0, 0]
    for r in (1, 2):
        for edges in combinations(pairs, 3*r):
            if all(sum(i in edge for edge in edges) == r for i in vertices):
                counts[r] += 1
                check(len(edges) > r*r)
    check(counts == [0, 15, 70])
    print("Candidate lines and conics:", *counts[1:])


def reciprocal_example():
    """A 31-core and 112 distinct scalar messages over the BLS field."""
    p = BLS
    z = pow(7, (p-1)//256, p)
    check(pow(z, 128, p) == p-1)
    root = [pow(z, i, p) for i in range(256)]
    k = root[5]
    pairs = [(root[i], root[(5-i) % 256]) for i in range(256) if i < (5-i) % 256]
    marked = set(root[1:5])
    data = [(x, y) for x, y in pairs if x not in marked]
    check(len(data) == 126 and all(y not in marked and x*y % p == k for x, y in data))
    core = marked | {t for pair in data[:13] for t in pair} | {data[13][0]}
    c = k*prod(core) % p
    poles = {root[i]: (i, root[5-i]) for i in (1, 2)}
    residues = {}
    for a, (index, b) in poles.items():
        residues[a] = index
        residues[b] = -k*index*pow(a, -2, p) % p
    check(len(core) == 31 and set(residues) == marked)

    def locator(xs, t):
        return prod(t-x for x in xs) % p

    def value(t):
        return (t+k*pow(t, -1, p)+sum(u*pow(t-x, -1, p) for x, u in residues.items())) % p

    def polynomial(t, r):
        # Evaluate Y^32-c/Y-L_core(Y)(R(Y)-r) with all poles cancelled.
        base = pow(t, 32, p)-c*pow(t, -1, p)
        error = (t+k*pow(t, -1, p)-r)*locator(core, t)
        error += sum(u*locator(core-{x}, t) for x, u in residues.items())
        return (base-error) % p

    v = {x: (pow(x, 32, p)-c*pow(x, -1, p) -
             residues.get(x, 0)*locator(core-{x}, x)) % p for x in root}
    check(sum(v[x] != (pow(x, 32, p)-c*pow(x, -1, p)) % p for x in root) == 4)
    predictions, directions = set(), []
    for x, y in data[14:]:
        r = value(x)
        check(value(y) == r and r not in predictions)
        predictions.add(r)
        q = {a: (a-x)*(a-y) % p for a in marked}
        check(all(b*q[a] % p == a*q[b] % p for a, (_, b) in poles.items()))
        directions.append([pow(q[a], -1, p) for a in sorted(marked)])
        check(all(polynomial(t, r) == v[t] for t in core | {x, y}))
    check(len(predictions) == 112)
    # Verify the lower bound on rank by one nonsingular two by two minor.
    check(any((directions[0][i]*directions[1][j] -
               directions[0][j]*directions[1][i]) % p for i, j in combinations(range(4), 2)))
    print("BLS reciprocal pairs: 112 disjoint completions of rank two")


def locator_estimator(caps):
    @lru_cache(None)
    def ordinary(n, m):
        if n < 17:
            return ordinary(17, m)*C(m, 17-n)//C(m-n, 17-n)
        candidates = []
        for r, ceiling in caps.items():
            if not r < n:
                continue
            k = n-r
            g = n*sqrt_hi(MOMENT/3)/(1+sqrt_lo(F(k*(n-1), r)))
            theta = (PRICE-g-F(4607, 10**6))/(PRICE+F(1595, 1000))
            if theta > 0:
                candidates.append(C(m, k)*ceiling//(C(n, r)*theta))
        check(candidates)
        return min(candidates)

    @lru_cache(None)
    def estimate(t, m):
        # t selected labels from m allowed. h of the m have valuation >= 16.
        return max(sum(C(h, i)*ordinary(t-i, m-h) for i in range(h+1))
                   for h in range(max(m-240, 0), 16))
    return estimate


def per_million(x):
    return -(-10**6*x//B)


def prices():
    caps = {r: exact_cap(r) for r in RADII}
    u32, u33 = bound(32, caps), bound(33, caps)
    anchor = locator_estimator(caps)
    check(anchor(27, 255) < 716*10**20)
    for d in range(115):
        check(3*d <= 6+d*max(d-2, 0))
        check(162*d <= 1170+d*(d-1)*max(d-5, 0))
        check(766258*d <= 36884358+d*(d-1)*max(d-9, 0)**2)

    for m, cutoff in [(254, 15), (256, 13)]:
        for defects in range(cutoff+2):
            n = m-defects

            def tuples(j):
                return 256*prod(C(n-2*i, 2) for i in range(j))*anchor(31-j, n-2*j)

            one = defects*256*u32
            two = C(defects, 2)*F(6*C(n, 29)+tuples(2), 1350)
            three = C(defects, 3)*F(1170*C(n, 28)+tuples(3), 162*435)
            exceptional = 85*256*anchor(27, min(255, n)) + 3*(C(n, 25)//338)
            four_exc = C(defects, 4)*F(114*exceptional, 406)
            four_main = C(defects, 4)*F(36884358*C(n, 27)+tuples(4), 406*766258)
            rest = sum(F(C(defects, j)*C(n, 32-j), 33-j) for j in range(5, defects+1))
            dirty = one+two+three+four_main+four_exc+rest
            if m == 254:
                clean = 2**30*u33
            else:
                check(243 <= n <= 256 or defects > cutoff)
                clean = coupled(n, window_budget(n))+2**30*u33
            total = clean+dirty
            print("prices", m, defects, *(per_million(x) for x in
                  (one, two, three, four_main, four_exc, rest, dirty, clean, total)))
            if defects <= cutoff:
                check(total < B)
            else:
                check(total > B)


if __name__ == "__main__":
    graphs()
    reciprocal_example()
    prices()
