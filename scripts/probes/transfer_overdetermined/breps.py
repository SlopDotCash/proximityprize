#!/usr/bin/env python3
"""Print hex masks of representatives of d-subsets of Z/n under x -> u x + t (u odd).
Usage: breps.py n d"""
import sys
from itertools import combinations

if len(sys.argv) != 3 or sys.argv[1] in ("-h", "--help"):
    sys.exit(__doc__)
n, d = int(sys.argv[1]), int(sys.argv[2])
seen = set()
for S in combinations(range(n), d):
    m = sum(1 << x for x in S)
    if m in seen:
        continue
    for u in range(1, n, 2):
        for t in range(n):
            seen.add(sum(1 << ((u * x + t) % n) for x in S))
    print("%x" % m)
