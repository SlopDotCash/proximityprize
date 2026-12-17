"""'Antipodal failures cost benefit' (report 9.7): for a degree-m map with grid parts S1, S2, S3 on
mu_n, beta = r - 2m <= phi_O unless the configuration is sigma-stable, and beta <= phi_E unless
it is tau-stable.  Here phi_O (phi_E) counts the odd (even) grid points x in some S_i with -x not
in S_i; sigma: i -> (1 + n/2) i, tau: i -> (1 + n/2) i + n/2.
(Equivalent to the twist inequality of 4.2 for alpha = sigma, tau.)  Checked on every certified
class of the n = 16 census and of the n = 32, m = 5, r >= 13 run.  Also reports tightness.
usage: python3 check_failure_bound.py
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: check_failure_bound.py")

import collections
from cb_lib import primitive_nth_root
from post import process

def stats(n, m, files):
    p = 2013265921
    g = primitive_nth_root(n, p)
    out = process(n, m, p, g, files, verbose=False)
    res = collections.Counter()
    tight = collections.Counter()
    for mr in out:
        for r, ok, key in out[mr]:
            if not ok:
                continue
            S = [set(s) for s in key]
            beta = r - 2 * mr
            phiO = sum(1 for s in S for x in s if x % 2 == 1 and (x + n // 2) % n not in s)
            phiE = sum(1 for s in S for x in s if x % 2 == 0 and (x + n // 2) % n not in s)
            sig = all({((1 + n // 2) * x) % n for x in s} == s for s in S)
            tau = all({((1 + n // 2) * x + n // 2) % n for x in s} == s for s in S)
            res["classes"] += 1
            if not sig:
                res["not sigma-stable"] += 1
                if beta > phiO: res["VIOLATION beta > phi_O"] += 1
                if beta == phiO: tight["beta = phi_O"] += 1
            if not tau:
                res["not tau-stable"] += 1
                if beta > phiE: res["VIOLATION beta > phi_E"] += 1
                if beta == phiE: tight["beta = phi_E"] += 1
            if sig and tau:
                res["both (pullback)"] += 1
    print(f"n={n} m<={m}: {dict(res)}; tight cases {dict(tight)}")

if __name__ == "__main__":
    for mm in range(3, 8):
        stats(16, mm, [f"runs/f16_m{mm}.txt"])
    stats(32, 5, ["runs/k32_m5_r13.txt"])
