"""Verify the weighted jet count and all source/rank inequalities over integers.

Run python3 scripts/probes/fourth_order_lists/weighted_separant.py.
The singular intersection proof is in weighted-separant-lists.md.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: weighted_separant.py")
    if not __debug__:
        _sys.exit("Run with assertions enabled")

from fractions import Fraction
from math import prod

from capcore import n, budget_of, dsip, fastBelow3, countBelow3, tiered

# den, agreement, multiplicity, derivative weight cap, total degree cap,
# slope of the jet weights, rank allowance
PROFILES = {
    'bls': [(2, 727003249, 371, 213, 499, 47, 11652708492),
            (4, 480366707, 364, 291, 650, 44, 24033128228),
            (8, 317884145, 393, 379, 930, 50, 56114417545),
            (16, 211818304, 433, 483, 1366, 61, 131818826541)],
    '255': [(2, 726979832, 379, 219, 509, 46, 13158458848),
            (4, 480338724, 373, 298, 667, 44, 27082739659),
            (8, 317862098, 402, 389, 951, 50, 63332510401),
            (16, 211802240, 444, 495, 1401, 61, 149113670919)]}


def verify(den, A, m, W, v, b, allowance, budget):
    k = n//den
    assert k <= A <= n and (k-1)*v < m*A
    rank = source = 0
    prev = [0]*(W+m+1)
    for t in range(v+1):
        # Split the count at b3=0, otherwise remove one copy of the third jet.
        row = []
        for j in range(W+m+1):
            z = min(j, 2*t+1)
            extra = max(0, z-t)
            count = (z-z//2)*(z//2+1)-extra*(extra-1)//2
            if j >= 3:
                count += prev[j-3]
            row.append(count)
        assert row[W+1] == fastBelow3(t, W+1)
        if t in (0, 1, W//3, W//2, W, v):
            assert row[W+1] == countBelow3(t, W+1)
        source += row[W+1]*(m*A-(k-1)*t)
        for y in range(t-m+1, W+1):
            cols = row[W+1]-row[max(0, y)]
            rows = row[m+y-t]-row[max(0, y-t)]
            rank += min(rows, cols)
        prev = row
    assert rank <= allowance and n*allowance < source
    weights = [10+b*i for i in range(4)]
    J = 10*v+b*W
    D = weights[-1]+k*b+2*k*(J-weights[-1])
    T = prod(weights)
    ordinary = 1+2*k*(v-1)
    singular = v*J**2*D**2
    regular = J*D**3
    lower = v*(v+1)*ordinary**2
    charge = dsip(A, k, 3)*(Fraction(regular+singular, T)+lower)
    assert charge <= budget
    assert (regular+singular+T*lower)*prod(n-k+i for i in (1, 2, 3)) <= (
        budget*T*prod(A-k+i for i in (1, 2, 3)))
    assert tiered(A, k, k, v, W//3) > budget
    print(den, 'safe', n-A, 'rank', rank, 'N', source,
          'surplus', source-n*allowance, 'ceil', -(-charge.numerator//charge.denominator),
          'old/new', int(tiered(A, k, k, v, W//3)/charge))


if __name__ == '__main__':
    for name, profiles in PROFILES.items():
        print(name)
        for profile in profiles:
            verify(*profile, budget_of(name))
