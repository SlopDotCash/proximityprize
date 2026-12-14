
import sys as _sys

if len(_sys.argv) < 4 or (__name__ == "__main__" and len(_sys.argv) > 4):
    _sys.exit("usage: fo_mca_big.py LOGB DEN MS")

import sys
from fo_mca_opt import *
logB = int(sys.argv[1]); B = 2.0**logB
den = int(sys.argv[2]); k = n//den
for m in [int(x) for x in sys.argv[3].split(',')]:
    r = best_m(k, m, B, Mw=max(6, m//40))
    A, m, M, mu = r
    Ae, h, ch = exact_mca(k, A, m, M, mu, 2**logB)
    print(f"MCA rate 1/{den} B=2^{logB}: m={m} M={M} mu={mu} h={h} A={Ae} e={n-Ae} radius={(n-Ae)/n:.6f} charge bits {(ch.numerator//ch.denominator).bit_length()}")
    sys.stdout.flush()
