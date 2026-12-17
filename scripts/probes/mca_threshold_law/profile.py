"""DHCL profile at n = 2^30: active family as a function of B in [0, 2n] (bands)."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: profile.py")

from dhcl import dhcl_lp
n = 2 ** 30
def band(c, steps=400):
    k = n // c
    prev = None
    rows = []
    for i in range(steps + 1):
        B = (2 * n * i) // steps
        e, w, F = dhcl_lp(n, k, B)
        key = tuple(w)
        if key != prev:
            rows.append((B, e, key))
            prev = key
    return rows
for c in (2, 4, 8, 16):
    print(f'rate 1/{c}:')
    for B, e, w in band(c):
        print(f'   from B ~ {B:>13,d} ({B/n:.3f} n): e* = {e:>13,d} ({e/n:.4f} n) via {"+".join(w)}')
