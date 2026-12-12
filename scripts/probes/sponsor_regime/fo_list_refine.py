import sys
from fo_fast import *
# Validate every argument before scanning any rate: ranges used to be
# parsed one rate at a time inside the loop, so a bad later range
# tracebacked after earlier rates had printed, step <= 0 / lo > hi /
# lo = 0 crashed the scan, and Cmax <= 0 overflowed on an infinite
# bound. Extra arguments were silently ignored.
if len(sys.argv) != 2 + len(RATES):
    sys.exit(f"usage: fo_list_refine.py Cmax " +
             " ".join(f"lo:hi:step[{den}]" for den, _ in RATES))
try:
    Cmax = int(sys.argv[1])
    ranges = [[int(x) for x in arg.split(':')] for arg in sys.argv[2:]]
except ValueError:
    sys.exit(f"Cmax and ranges must be integers, got {sys.argv[1:]!r}")
if Cmax < 1:
    sys.exit(f"Cmax must be positive, got {Cmax}")
for (den, _), r in zip(RATES, ranges):
    if len(r) != 3 or r[0] < 1 or r[1] < r[0] or r[2] < 1:
        sys.exit(f"rate 1/{den} range must be lo:hi:step with "
                 f"1 <= lo <= hi and step >= 1, got {r}")
def scan(k, m, b, Cmax):
    # At tiny m the M window lies entirely past list_scan's tmax, so
    # its mu range is empty and it crashes on argmin of nothing.
    R = k/n; a = a1(R)
    tmax = int(m * min(1.0, a + 0.05) / R) + 5
    M0 = round(b*m); w = max(6, m//25)
    Ms = [M for M in range(max(1, M0-w), M0+w+1) if M < tmax]
    return list_scan(k, m, Ms, Cmax) if Ms else None

for (den, k), (lo, hi, step) in zip(RATES, ranges):
    R = k/n; a = a1(R); b = beta1(R, a)
    best = None
    for m in range(lo, hi+1, step):
        r = scan(k, m, b, Cmax)
        if r and (best is None or r[0] < best[0]): best = r
    if best is None:
        sys.exit(f"rate 1/{den}: no scannable m in {lo}:{hi}:{step}")
    A, m, M, mu = best
    # fine refine around m (never at m <= 0, where the scan is empty)
    for m2 in range(max(1, m-step), m+step+1, max(1, step//10)):
        r = scan(k, m2, b, Cmax)
        if r and r[0] < best[0]: best = r
    A, m, M, mu = best
    Ae, h, C = exact_list(k, A, m, M, mu, Cmax)
    print(f"LIST rate 1/{den} Cmax={Cmax}: m={m} M={M} mu={mu} h={h} A={Ae} e={n-Ae} radius={(n-Ae)/n:.6f} C={C} C<=Cmax {C<=Cmax}")
    sys.stdout.flush()
