"""Numerical check of the reality lemma (section 4.1): for every certified configuration with a
one-dimensional solution space, the normalised map f = P/Q (fibres over 0, inf, 1) is real on
the unit circle."""
import sys, cmath, random
import numpy as np
from cb_lib import *
from post import process
from extra_roots import complex_map

def check(n, m, files):
    p = 2013265921; g = primitive_nth_root(n, p)
    out = process(n, m, p, g, files, verbose=False)
    tot = worst = 0; skipped = 0
    random.seed(1)
    for mr, lst in out.items():
        for r, ok, key in lst:
            if not ok: continue
            S1, S2, S3 = [list(s) for s in key]
            Pc, Qc, smin, s2 = complex_map(S1, S2, S3, mr, n)
            if s2 is None or s2 < 1e-6:
                skipped += 1; continue
            tot += 1
            for _ in range(20):
                x = cmath.exp(2j * cmath.pi * random.random())
                f = np.polyval(Pc[::-1], x) / np.polyval(Qc[::-1], x)
                worst = max(worst, abs(f.imag) / max(1.0, abs(f)))
    print(f"n={n} run m={m}: {tot} maps checked at 20 random circle points, max |Im f|/max(1,|f|) = {worst:.2e}; skipped (kernel dim > 1): {skipped}")

if __name__ == "__main__":
    check(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3:])
