"""Unconstrained (no budget) best agreement for the order-d partition-support certificate at
n = 2^30, as m grows: the m -> infinity limit is the continuum reach of the FORMALISED family
(for d = 2; for d >= 3 the same family with the analogous, unformalised block bound)."""
import sys, time

# Validate before the heavy imports and before printing any result: a
# denominator outside the tabulated guesses used to die with a KeyError,
# den=0 / m=0 with ZeroDivisionError, d<=0 / m<0 inside the prefix
# table, and extra arguments were silently ignored.
A_GUESS = {2: 0.70, 4: 0.48, 8: 0.33, 16: 0.23}
if len(sys.argv) != 4:
    sys.exit("usage: so_continuum.py d den m[,m...]")
try:
    d = int(sys.argv[1]); den = int(sys.argv[2])
    ms = [int(x) for x in sys.argv[3].split(',')]
except ValueError:
    sys.exit("d, den and every m must be integers")
if d < 1:
    sys.exit("d must be positive")
if den not in A_GUESS:
    sys.exit(f"den must be one of {sorted(A_GUESS)} (tabulated rate guesses)")
if not ms or any(m < 1 for m in ms):
    sys.exit("every m must be positive")
from so_opt import *
from prefix_tables import PrefixTable
k = n // den
D = k - 1
for m in ms:
    # v ~ m*A/D ; A/n <= 1 so v <= m*den
    a_guess = A_GUESS[den]
    vmax = int(m * a_guess * den) + 5
    t0 = time.time()
    T = PrefixTable(d, vmax)
    best = None
    # coarse scan of W then refine
    Ws = sorted(set([max(1, int(m * f)) for f in [0.1,0.2,0.3,0.4,0.5,0.6,0.7,0.8,1.0,1.2,1.5,2.0]]))
    res = {}
    def evalW(W):
        if W in res: return res[W]
        b = FastBlocks(T, m, W, vmax)
        r = list_Amin(b, D, vmax)
        res[W] = r
        return r
    for W in Ws:
        evalW(W)
    feasible = [w for w in res if res[w]]
    if not feasible:
        sys.exit(f"d={d} rate=1/{den} m={m}: no certificate found within vmax={vmax}")
    Wb = min(feasible, key=lambda w: res[w][0])
    # local refine
    step = max(1, Wb // 10)
    while step >= 1:
        improved = True
        while improved:
            improved = False
            for W in [Wb - step, Wb + step]:
                if W >= 1:
                    r = evalW(W)
                    if r and r[0] < res[Wb][0]:
                        Wb = W; improved = True
        step //= 2
    A, v = res[Wb]
    print(f"d={d} rate=1/{den} m={m}: best W={Wb} v={v} A={A} e={n-A} radius={(n-A)/n:.6f} [{time.time()-t0:.1f}s]")
    sys.stdout.flush()
