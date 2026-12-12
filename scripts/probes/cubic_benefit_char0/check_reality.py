"""Numerical check of the reality lemma (section 4.1): for every certified configuration with a
one-dimensional solution space, the normalised map f = P/Q (fibres over 0, inf, 1) is real on
the unit circle."""
import os
import sys
def _validate(argv):
    if len(argv) < 3:
        sys.exit("usage: check_reality.py N M FILE [FILE ...]")
    try:
        n, m = int(argv[0]), int(argv[1])
    except ValueError:
        sys.exit("N and M must be integers")
    if n < 1 or m < 0:
        sys.exit("N must be positive and M non-negative")
    files = argv[2:]
    if len({os.path.realpath(f) for f in files}) != len(files):
        sys.exit("input files must not repeat an earlier file")
    for f in files:
        if not os.path.isfile(f) or os.path.getsize(f) == 0:
            sys.exit(f"input file is missing or empty: {f}")
    return n, m, files
_args = _validate(sys.argv[1:]) if __name__ == "__main__" else None
import cmath, random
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
    if tot == 0:
        sys.exit(f"n={n} run m={m}: no maps checked (all skipped or no "
                 "certified configurations)")
    print(f"n={n} run m={m}: {tot} maps checked at 20 random circle points, max |Im f|/max(1,|f|) = {worst:.2e}; skipped (kernel dim > 1): {skipped}")

if __name__ == "__main__":
    check(*_args)
