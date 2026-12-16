#!/usr/bin/env python3
"""Single-anchor refinement at a given budget: smallest K such that the K most populated signed modes
of one product class (from a pool of the most populated unsigned leaf vectors) hold more than B
candidates; then e = n - (size+1)h + 1 - floor(h/K).  Exact integer counts (in-tree counters)."""
import sys, time
import os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); sys.dont_write_bytecode = True
from probe_oriented_fiber_lists import signature_pool, oriented_counter
n = 1 << 30
def run(order, size, levels, dev, limit, B):
    t0 = time.time()
    h = n // order
    count = oriented_counter(order, size)
    rows = [[] for _ in range(order)]
    pool = signature_pool(order // 4, levels, dev, size, limit)
    for population, signature in pool:
        hist = count(signature)
        for exponent, amount in enumerate(hist):
            if amount:
                rows[exponent % order].append(amount)
    best = None
    for r, row in enumerate(rows):
        row.sort(reverse=True)
        acc = 0
        for K, q in enumerate(row, 1):
            acc += q
            if acc > B:
                if best is None or K < best[0]:
                    best = (K, acc, r)
                break
    if best is None:
        print(f"order {order} size {size} B=2^{B.bit_length()-1}: pool of {len(pool)} too small (max class total {max(sum(r) for r in rows)})")
        return
    K, acc, r = best
    g = h // K
    print(f"order {order} size {size} B=2^{B.bit_length()-1}: K = {K} modes (class {r}), words {acc:,}, gain floor(h/K) = {g:,}, errors {n-(size+1)*h+1-g:,}  [pool {len(pool)}, {time.time()-t0:.0f}s]")
if __name__ == "__main__":
    if len(sys.argv) != 8:
        sys.exit("usage: budget_anchor.py ORDER SIZE LO HI DEV LIMIT BL")
    try:
        order, size, lo, hi, dev, limit, bl = map(int, sys.argv[1:8])
    except ValueError:
        sys.exit("usage: budget_anchor.py ORDER SIZE LO HI DEV LIMIT BL")
    if bl < 0:
        sys.exit("usage: budget_anchor.py ORDER SIZE LO HI DEV LIMIT BL (BL must be >= 0)")
    if order < 4 or order & (order - 1) or not 1 <= size < order or not 0 <= lo < hi or dev < 0 or limit < 1:
        sys.exit("usage: budget_anchor.py ORDER SIZE LO HI DEV LIMIT BL")
    run(order, size, range(lo, hi), dev, limit, 1 << bl)
