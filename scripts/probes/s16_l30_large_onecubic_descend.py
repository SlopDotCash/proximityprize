#!/usr/bin/env python3
"""Lane 30: coordinate descent on triangular profiles under the 1d charge
(`s16_l30_onecubic_scan.cost`: first top stage at R^3, later ones at deg R^2). Not formalised;
this measures what step 1d would add on large profiles. Usage: RATE in {2,4,8,16}."""
import sys
sys.path.insert(0, "scripts/probes")
import s16_l30_large_scan as L
rate = int(sys.argv[1])
def ev(rate, m, W, e, v):
    if not (0 <= e <= W // 2 and m > 0 and v > e):
        return None
    fs = [W - 2 * b for b in range(e + 1)]
    d = {"rate": rate, "m": m, "W": W, "fs": fs, "cs": [v] * (e + 1)}
    A, H = L.least_onecubic(d, L.ranks_shape(m, W, fs, v))
    return None if A is None else (A, H)
L.evaluate = ev
m, W, v = L.NOTE[rate]
cur, val = L.descend(rate, (m, W, W // 2, v))
print(f"FINAL 1d 1/{rate}: {cur} A={val[0]} H={val[1]} safe={L.N - val[0]} vs_lean={L.N - val[0] - L.LEAN[rate]}")
