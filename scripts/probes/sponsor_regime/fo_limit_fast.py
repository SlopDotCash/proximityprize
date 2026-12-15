"""Unbudgeted first-order list threshold vs m (float screen + exact), for the continuum check."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from fo_fast import *
for (den, k) in RATES:
    R = k/n; a = a1(R); b = beta1(R, a)
    out = []
    for m in [800, 1600, 3200, 6400]:
        best = None
        for frac in [0.7, 0.8, 0.9, 1.0, 1.1, 1.2, 1.3]:
            M0 = round(frac*b*m)
            r = list_scan(k, m, range(max(1, M0-3), M0+4), None)
            if r and (best is None or r[0] < best[0]): best = r
        A, m_, M, mu = best
        # refine M around best
        r = list_scan(k, m, range(max(1, M-m//50), M+m//50+1), None)
        if r and r[0] < best[0]: best = r
        A, m_, M, mu = best
        Ae, h, C = exact_list(k, A, m, M, mu, None)
        out.append((m, (n-Ae)/n, M/m))
    rich = out[-1][1] + (out[-1][1]-out[-2][1])
    print(f"rate 1/{den}: 1-a1={1-a1(R):.6f}; " + "; ".join(f"m={m}: {r:.6f} (M/m={x:.3f})" for m, r, x in out) + f"; Richardson limit ~ {rich:.6f}")
