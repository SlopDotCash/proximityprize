import sys
from fo_fast import *
Cmax = int(sys.argv[1])
for (den, k) in RATES:
    R = k/n; a = a1(R); b = beta1(R, a)
    lo, hi, step = [int(x) for x in sys.argv[2+RATES.index((den,k))].split(':')]
    best = None
    for m in range(lo, hi+1, step):
        M0 = round(b*m); w = max(6, m//25)
        r = list_scan(k, m, range(max(1,M0-w), M0+w+1), Cmax)
        if r and (best is None or r[0] < best[0]): best = r
    A, m, M, mu = best
    # fine refine around m
    for m2 in range(m-step, m+step+1, max(1, step//10)):
        M0 = round(b*m2); w = max(6, m2//25)
        r = list_scan(k, m2, range(max(1,M0-w), M0+w+1), Cmax)
        if r and r[0] < best[0]: best = r
    A, m, M, mu = best
    Ae, h, C = exact_list(k, A, m, M, mu, Cmax)
    print(f"LIST rate 1/{den} Cmax={Cmax}: m={m} M={M} mu={mu} h={h} A={Ae} e={n-Ae} radius={(n-Ae)/n:.6f} C={C} C<=Cmax {C<=Cmax}")
    sys.stdout.flush()
