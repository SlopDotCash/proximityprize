"""First-order squarefree MCA optimum at n = 2^30 under bad-scalar budget B (float screen + exact)."""

import sys as _sys

if __name__ == "__main__" and (len(_sys.argv) < 6):
    _sys.exit("usage: fo_mca_opt.py LOGB SPEC1 SPEC2 SPEC3 SPEC4")

import sys
import numpy as np
from fo_fast import arrays, exact_mca, a1, beta1, RATES, n

def feas_A(k, m, M, mu, ar, B):
    Rm = ar['R'][mu]; RT = ar['RT'][mu]; S0 = ar['S0'][mu]; S1 = ar['S1'][mu]; S2 = ar['S2'][mu]
    def charge_ok(A):
        if m*A <= k*mu: return False
        d0 = m*A*S0 - k*S1 - n*Rm
        if d0 <= 0: return False
        d1 = m*A*S1 - k*S2 - n*RT
        h = max(mu, np.floor(d1/d0)+1)
        th = (n-k)/(A-k)
        f = mu*(2*M+1); g = h*(2*M+1)
        ch = ((2*f-1)*g + th*(g+f+4*k*f*g) + n*f + (48*k*k*h+16*k)*th*th*mu*M + 8*k*n*th*mu*M)
        return ch <= B
    lo = max(np.floor((n*Rm + k*S1)/(m*S0)) + 1, np.floor(k*mu/m)+1)
    hi = lo; step = 1.0
    while not charge_ok(hi):
        hi += step; step *= 2
        if hi > n: return None
    while hi - lo > 1:
        mid = np.floor((lo+hi)/2)
        if charge_ok(mid): hi = mid
        else: lo = mid
    return hi

def best_m(k, m, B, Mw=None, mustep=None):
    R = k/n; a = a1(R); b = beta1(R, a)
    tmax = int(m*min(1.0, a+0.05)/R) + 5
    M0 = round(b*m)
    Mw = Mw or max(6, m//15)
    best = None
    for M in range(max(1, M0-Mw), M0+Mw+1, max(1, Mw//6)):
        ar = arrays(m, M, tmax)
        ms = mustep or max(1, tmax//60)
        for mu in range(M+1, tmax+1, ms):
            A = feas_A(k, m, M, mu, ar, B)
            if A is not None and (best is None or A < best[0]): best = (A, M, mu)
    if best is None:
        return None
    # local refinement in (M, mu)
    A, M, mu = best
    improved = True
    stepM, stepmu = max(1, Mw//6), max(1, (mustep or max(1, tmax//60)))
    while stepM >= 1 or stepmu >= 1:
        improved = False
        for dM, dmu in [(stepM,0),(-stepM,0),(0,stepmu),(0,-stepmu),(stepM,stepmu),(-stepM,-stepmu),(stepM,-stepmu),(-stepM,stepmu)]:
            M2, mu2 = M+dM, mu+dmu
            if M2 < 1 or mu2 <= M2 or mu2 > tmax or (dM == 0 and dmu == 0): continue
            ar = arrays(m, M2, tmax)
            A2 = feas_A(k, m, M2, mu2, ar, B)
            if A2 is not None and A2 < A:
                A, M, mu = A2, M2, mu2; improved = True
        if not improved:
            if stepM == 0 and stepmu == 0: break
            stepM //= 2; stepmu //= 2
    return A, m, M, mu

if __name__ == "__main__":
    if len(sys.argv) != 6:
        sys.exit("usage: fo_mca_opt.py LOGB SPEC1 SPEC2 SPEC3 SPEC4")
    try:
        logB = int(sys.argv[1]); B = 2.0**logB
        specs = [[int(x) for x in spec.split(':')] for spec in sys.argv[2:]]
        if any(len(spec) != 3 for spec in specs):
            raise ValueError
        if any(lo < 1 or lo > hi or st < 1 for lo, hi, st in specs):
            raise ValueError
    except (ValueError, OverflowError):
        sys.exit("usage: fo_mca_opt.py LOGB SPEC1 SPEC2 SPEC3 SPEC4")
    for i, (den, k) in enumerate(RATES):
        lo, hi, st = specs[i]
        best = None
        for m in range(lo, hi+1, st):
            r = best_m(k, m, B)
            if r and (best is None or r[0] < best[0]): best = r
        # refine m
        A, m, M, mu = best
        for m2 in range(max(2, m-st), m+st+1, max(1, st//8)):
            r = best_m(k, m2, B)
            if r and r[0] < best[0]: best = r
        A, m, M, mu = best
        Ae, h, ch = exact_mca(k, A, m, M, mu, 2**logB)
        print(f"MCA rate 1/{den} B=2^{logB}: m={m} M={M} mu={mu} h={h} A={Ae} e={n-Ae} radius={(n-Ae)/n:.6f} charge bits {(ch.numerator//ch.denominator).bit_length()}")
        sys.stdout.flush()
