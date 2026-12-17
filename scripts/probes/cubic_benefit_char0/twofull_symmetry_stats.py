"""Fraction of two-full classes (exact censuses, mu_32 |A3|>=4, mu_64 |A3|>=6) whose stabiliser
contains a twisted sigma: i -> (1 + n/2) i + b with b in {0, n/2} (fibres fixed), split by
pullback / primitive and by the parity split of A3.  usage: python3 twofull_symmetry_stats.py"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: twofull_symmetry_stats.py")

from collections import Counter
from analyze_twofull_structure import load

def has_sigma(cfg, n):
    A = [frozenset(s) for s in cfg]
    for b in (0, n // 2):
        if all(frozenset(((1 + n // 2) * x + b) % n for x in S) == S for S in A):
            return True
    return False

for n in (32, 64):
    stats = Counter()
    for m, cfg in load(n):
        A1, A2, A3 = cfg
        pb = all(((x + n // 2) % n) in set(S) for S in (A1, A2) for x in S)
        ev = sum(1 for x in A3 if x % 2 == 0); od = len(A3) - ev
        split = f"{max(ev,od)}/{min(ev,od)}"
        stats[("pullback" if pb else "primitive", split, has_sigma(cfg, n))] += 1
    print(f"n = {n}:")
    for k in sorted(stats):
        print("   ", k, stats[k])
