
import sys as _sys

if len(_sys.argv) < 4 or (__name__ == "__main__" and len(_sys.argv) > 4):
    _sys.exit("usage: fo_mca_big.py LOGB DEN MS")

try:
    _logB = int(_sys.argv[1])
    _den = int(_sys.argv[2])
    _ms = [int(x) for x in _sys.argv[3].split(',')]
    if not 0 <= _logB <= 1023 or not 1 <= _den <= 2**30 or not _ms or any(m < 1 for m in _ms):
        raise ValueError
except (ValueError, OverflowError):
    _sys.exit("usage: fo_mca_big.py LOGB DEN MS")

import sys
from fo_mca_opt import *
logB = _logB; B = 2.0**logB
den = _den; k = n//den
for m in _ms:
    r = best_m(k, m, B, Mw=max(6, m//40))
    if r is None:
        sys.exit(f"usage: fo_mca_big.py LOGB DEN MS (no feasible point for m={m} at B=2^{logB})")
    A, m, M, mu = r
    Ae, h, ch = exact_mca(k, A, m, M, mu, 2**logB)
    print(f"MCA rate 1/{den} B=2^{logB}: m={m} M={M} mu={mu} h={h} A={Ae} e={n-Ae} radius={(n-Ae)/n:.6f} charge bits {(ch.numerator//ch.denominator).bit_length()}")
    sys.stdout.flush()
