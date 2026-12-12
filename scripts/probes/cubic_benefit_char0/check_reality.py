"""Numerical check of the reality lemma (section 4.1): for every certified configuration with a
one-dimensional solution space, the normalised map f = P/Q (fibres over 0, inf, 1) is real on
the unit circle."""
import sys
from post import process, validate_map_inputs

if __name__ == "__main__":
    _args = validate_map_inputs(sys.argv[1:], "check_reality.py")

import cmath, random
import numpy as np
from cb_lib import *
from extra_roots import complex_map

def check(n, m, files):
    p = 2013265921; g = primitive_nth_root(n, p)
    try:
        out = process(n, m, p, g, files, verbose=False)
    except (OSError, ValueError) as error:
        sys.exit(str(error))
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
    if tot == 0:
        sys.exit(f"n={n} run m={m}: no maps checked (all skipped or no "
                 "certified configurations)")
    print(f"n={n} run m={m}: {tot} maps checked at 20 random circle points, max |Im f|/max(1,|f|) = {worst:.2e}; skipped (kernel dim > 1): {skipped}")

if __name__ == "__main__":
    check(*_args)
