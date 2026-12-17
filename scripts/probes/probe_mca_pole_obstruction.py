"""Count the excess after arbitrary affine folds at the two anchors.

Import a private copy of the previously
verified recurrence, so that changing its orientation weights cannot
affect any other calculation. The 31-coordinate separation result is
imported from quotient-escape.md and is not re-certified here.
"""
from importlib.util import spec_from_file_location, module_from_spec
from itertools import combinations_with_replacement as pairs
from math import comb, gcd, isqrt, prod
from pathlib import Path

spec = spec_from_file_location("occupancies", Path(__file__).with_name("probe_mca_quarter_slots.py"))
q = module_from_spec(spec)
spec.loader.exec_module(q)
q.W = (1, 1, 1)

def occupancy_bound():
    # Per half the parity of the selected size strictly below the node
    # is fixed by the total cost, since child sums and gaps agree mod 2.
    tables = {
        (P, b): q.maximum(5, (q.bound(5, u, P) for u in range(b, 31, 2)))
        for P in pairs(range(15), 2) for b in (0, 1)
    }
    best = max(
        q.score(tables[A], tables[B], d)
        for A,B in pairs(tables, 2) for d in range(-2, 3)
    )
    assert best == 118747042876
    return best

# Same grid and outward rounding as fourier() in
# scripts/probes/fourth_order_lists/quotient_escape.py.
def fourier():
    """Round upward in the product at each nontrivial character."""
    unit = 2**64

    def root(x):
        v = isqrt(x)
        return v + (v * v < x)

    def cosine(j):
        if j > 128:
            return cosine(256 - j)
        if j > 64:
            lo, hi = cosine(128 - j)
            return -hi, -lo
        if j == 0:
            return unit, unit
        if j == 64:
            return 0, 0
        lo, hi = cosine(2 * j)
        return isqrt((unit + lo) * unit // 2), root((unit + hi) * unit // 2)

    factors = [max(unit, root(2 * (unit + cosine(j)[1]) * unit)) for j in range(256)]
    total = sum(
        prod(factors[(b * j + 128 * c) % 256] for j in range(1, 128))
        for b in range(256)
        for c in range(2)
        if b or c
    )
    denom = 512 * unit**127
    error = (total + denom - 1) // denom
    assert error == 827888100757795642
    return error

def main():
    m = 2**22
    p = 65497 * 2**240 + 1
    assert all(65497 % j for j in range(2, isqrt(65497)+1))
    assert pow(3, p-1, p) == 1
    assert all(gcd(pow(3, (p-1)//r, p)-1, p) == 1 for r in (2,65497))
    A = occupancy_bound()
    E = fourier()
    # Four removed indices per block. At step six we still have 56,
    # guaranteeing a sum with at least seven pairs among 251 sums.
    assert comb(76-5*4, 2) > 6 * 251
    # Active with probability 1/8. The indicator that >=2 are active is
    # bounded below by the pair count minus twice the triple count.
    for h in range(7):
        assert int(h>=2) >= comb(h,2) - 2*comb(h,3)
    penalty512 = (comb(6,2)*8-2*comb(6,3))//4
    assert penalty512 == 20
    error = 1 + comb(6,2) + 4*comb(6,3)
    assert error == 96
    assert penalty512*2**75 < (error-1)*512**2*E
    # Each slot with 20 ordinary opposite hits gets fractional weight
    # 123/128. With >=21 the weight is one.
    assert 128 * 20 <= 123 * 21
    # At most one label per formal slot at each nonconstant opposite site.
    bound = (q.CAP-q.SLOTS*q.CUT)*128*20 + q.CUT*123*m
    labels = 2*m*5**31 + (m//20)*error*A*E + bound//(512*128*20)
    budget = p//2**128
    print("occupancy ceiling", A, "Fourier error", E)
    print("label ceiling", labels)
    print("budget", budget, "deficit", budget-labels)
    assert labels < budget
    assert q.CAP+q.CUT >= 512*(budget+256)
    assert (q.SLOTS+1)*20<=m

if __name__ == "__main__":
    main()
