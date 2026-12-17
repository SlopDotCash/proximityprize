"""Exact bounds for complementary matching products. Mikhail Izhutkin (@mashingaan)."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")

from fractions import Fraction
from itertools import combinations
from math import isqrt

n = 2**30
pairs = list(combinations(range(4), 2))
for count in (3, 5, 6):
    for edges in combinations(pairs, count):
        colors = {min(edge, tuple(i for i in range(4) if i not in edge)) for edge in edges}
        assert len(colors) >= 2

for profile, expected in [((0,5,0),(26755,26755)), ((0,3,1),(29309,29309)),
                          ((1,6,0),(24770,23170))]:
    zero, two, three = profile
    for reduced in (0, 1):
        r = 1 + two + three + reduced*zero
        s = (isqrt(1 + 16*n//r) - 1)//2
        if r*s*(s+1) < 4*n:
            s += 1
        assert r*(s-1)*s < 4*n <= r*s*(s+1)
        assert s == expected[reduced]
    print(profile, expected)

# An interval constraint on the original integer exponents.
assert 32*Fraction(22,7)+4 < 112
assert 625-9**2 == 544
for r, minimum in [(5,31414),(6,28677),(7,26550),(8,24835)]:
    target = 2500*(n//r)-70000
    assert 544*(minimum-1)**2+1250*(minimum-1) < target
    assert target <= 544*minimum**2+1250*minimum
    print("Block length", r, "requires", minimum, "degrees")

# Both sides are quartics, so five exact evaluations certify the identity.
for numerator in range(5):
    x = Fraction(numerator, 4)
    double = 2*x*x-1
    fourth = 2*double*double-1
    assert 16*x-8*double+fourth-9 == 8*x*(1-x)**2*(x+2)
