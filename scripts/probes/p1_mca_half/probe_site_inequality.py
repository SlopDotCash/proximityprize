#!/usr/bin/env python3
"""Exhaustive mirror of P1HalfAllocationDefect.fin_site_ineq.

For every value pattern v in Fin4^4 and every option o in {hole, head 0..3}:
  3*val + 6*mult + defect <= 15 + pairs
where pairs = ordered equal pairs of distinct heads, defect = 3,2,4,0,3 for pairs = 0,2,4,6,12,
val = #distinct values at a hole and [some head differs] at an occupied site, and mult = number
of heads equal to the chosen head (0 at a hole). Also prints the slack table per equality type.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import itertools
TYPES = {0: "all distinct", 2: "2+1+1", 4: "2+2", 6: "3+1", 12: "all equal"}
def pairs(v):
    return sum(1 for i in range(4) for j in range(4) if i != j and v[i] == v[j])
def defect(v):
    return {0: 3, 2: 2, 4: 4, 6: 0}.get(pairs(v), 3)
def val(v, o):
    if o is None:
        return len(set(v))
    return 1 if any(v[i] != v[o] for i in range(4)) else 0
def mult(v, o):
    return 0 if o is None else sum(1 for i in range(4) if v[i] == v[o])
worst = {}
for v in itertools.product(range(4), repeat=4):
    assert pairs(v) in TYPES
    for o in [None, 0, 1, 2, 3]:
        lhs = 3 * val(v, o) + 6 * mult(v, o) + defect(v)
        rhs = 15 + pairs(v)
        assert lhs <= rhs, (v, o)
        key = (TYPES[pairs(v)], "hole" if o is None else f"block size {mult(v, o)}")
        worst[key] = min(worst.get(key, 99), rhs - lhs)
for key in sorted(worst):
    print(f"{key[0]:13s} {key[1]:13s} slack {worst[key]}")
print("per-site inequality holds on all 256 x 5 cases")
