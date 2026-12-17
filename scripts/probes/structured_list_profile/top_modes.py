#!/usr/bin/env python3
"""Largest unsigned leaf-vector populations at the anchor 1 for the reserved family at level M
(T a |T|-subset of mu_M minus {+1,-1}), from the in-tree exact counter counts(); the signed,
product-conditioned populations are then computed exactly for the top few with oriented_counter."""
import sys, time
cases = {
  'h128': (128, 65, range(5, 8), 1), 'h256': (256, 129, range(6, 9), 1),
  'q128': (128, 33, range(2, 5), 1), 'q256': (256, 65, range(3, 5), 1),
  'e256': (256, 33, range(1, 3), 1), 'e128': (128, 17, range(1, 3), 2),
  's256': (256, 17, range(0, 2), 1), 's512': (512, 33, range(0, 2), 1),
}
if len(sys.argv) not in (2, 3):
    sys.exit(f"usage: top_modes.py CASE [signed]  (cases: {', '.join(sorted(cases))})")
which = sys.argv[1]
if which not in cases:
    sys.exit(f"unknown case {which!r} (cases: {', '.join(sorted(cases))})")
if len(sys.argv) == 3 and sys.argv[2] != "signed":
    sys.exit("usage: top_modes.py CASE [signed]")
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
sys.dont_write_bytecode = True
from probe_oriented_fiber_lists import signature_pool, oriented_counter
from math import comb, log2
M, size, levels, dev = cases[which]
t0 = time.time()
pool = signature_pool(M // 4, levels, dev, size, 6)
tot = comb(M - 2, size)
print(f"M={M} |T|={size}: subsets avoiding +-1: 2^{log2(tot):.2f}; per product class 2^{log2(tot/M):.2f}")
for pop, sig in pool[:3]:
    print(f"  unsigned top population 2^{log2(pop):.2f}  leaf vector {list(sig)}")
sys.stdout.flush()
if len(sys.argv) > 2:
    count = oriented_counter(M, size)
    best = 0
    for pop, sig in pool[:2]:
        hist = count(sig)
        mx = max(hist)
        best = max(best, mx)
        print(f"  signed product-class populations: max 2^{log2(mx):.2f} (sum check {sum(hist)==pop})")
    print(f"  best signed mode population: {best}  (2^{log2(best):.3f}) [{time.time()-t0:.0f}s]")
