"""Replay in-tree certificates with hdcore to validate the replicas."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: validate.py")

from hdcore import *
from fractions import Fraction as Fr

ok = True
def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name)
    ok = ok and cond

# FineGridFirstOrderSecurity.slot_certificates / wide_slot_certificates
for (n,m,M,mu,h,k,A) in [(4096,116,35,160,10333,2048,2834),(4096,112,50,210,13205,1024,1930),
                         (4096,108,59,277,16613,512,1316),(4096,104,67,365,22123,256,901),
                         (4096,824,254,1137,471498,2048,2827),(4096,612,278,1148,360879,1024,1922),
                         (4096,876,483,2237,1058306,512,1308),(4096,488,321,1705,470485,256,895)]:
    check(f"slots n={n} k={k} A={A}", rowSlots(n,m,M,mu,h) < columnSlots(k,A,m,M,mu,h))

# CarbonListTightFirstOrder.ultra_fine_65536_slot_certificates and costs
uf = [(65536,1650,495,2274,121442956,32768,45222,1254436992),
      (65536,1200,540,2249,2046046579,16384,30735,944087037),
      (65536,850,467,2164,144172924,8192,20925,455358934),
      (65536,650,422,2268,467160053,4096,14310,266313397)]
for (n,m,M,mu,h,k,A,C) in uf:
    check(f"ultra slots k={k}", rowSlots(n,m,M,mu,h) < columnSlots(k,A,m,M,mu,h))
    Cmin = tight_cost_C(n,k,A,mu,M)
    check(f"ultra cost k={k}: Cmin={Cmin} <= {C}", Cmin <= C)

# ScaledSquarefreeSafety cases: slots and charge <= 2^bits*4096^2
cases = [(2048,2830,251,77,346,31113,36),(1024,1925,251,113,471,43219,37),(512,1311,251,138,642,71065,37),(256,897,235,154,822,80393,37),
         (2048,2827,888,275,1225,392510,44),(1024,1922,635,288,1191,327767,42),(512,1308,950,523,2426,877596,45),(256,895,520,343,1817,400286,41),
         (2048,2826,5874,1825,8105,17350380,55),(1024,1921,1424,647,2671,1546424,47),(512,1307,7697,4236,19648,75007065,58),(256,894,1331,878,4647,2753034,47)]
for (k,A,m,M,v,h,bits) in cases:
    s = rowSlots(4096,m,M,v,h) < columnSlots(k,A,m,M,v,h)
    th = Fr(4096-k, A-k)
    ch = sq_charge(4096,k,v,M,h,th)
    check(f"sq k={k} A={A}: slots {s}, charge/2^bits/N^2 = {float(ch/(2**bits*4096**2)):.4f}", s and ch <= 2**bits*4096**2)

# SecondOrderPrimeFieldCuts counts
for (n,k,A,m,W,v,H,r,N) in [(1024,512,700,112,49,153,287261,2732779,2799856150),
                            (262144,131072,180224,54,23,74,25988,156586,41164959316),
                            (262144,131072,180160,58,25,79,25467,209400,55063229494)]:
    bb = blockBudget2(m,W,v); sb = sourceBudget2(k-1, m*A, W, v)
    check(f"SO cuts n={n}: blockBudget {bb}=={r}, source {sb}=={N}", bb==r and sb==N)
    check(f"   surplus n*r<N and height", n*r < N and n*r*v//(N-n*r) <= H)
    bd = blockBudget_d(2,m,W,v); sd = sourceBudget_d(2,k-1,m*A,W,v)
    check(f"   general-d replica at d=2 agrees", bd==r and sd==N)

# SecondOrderAllWidthLists profiles (D = k at reference 4096)
for (k,A,m,W,v,r,N,LF) in [(2048,2803,107,45,146,2149848,8805812660,13190740336),(1024,1876,107,67,196,3982844,16314045580,8440423840),
                            (512,1258,99,74,243,3879239,15889778888,6515819463),(256,851,72,63,239,1438025,5891028352,2395867711)]:
    bb = blockBudget2(m,W,v); sb = sourceBudget2(k, m*A, W, v)
    check(f"SO lists k={k}: {bb}=={r} {sb}=={N} surplus {4096*r<N}", bb==r and sb==N and 4096*r < N)
    check(f"   weight (v(1+2k(v-1)))^2 <= LF (A-k)^2", (v*(1+2*k*(v-1)))**2 <= LF*(A-k)**2)

# Stratified profiles: counts and stage caps at n = 2^30
n=2**30
strat = [(268435456,503316480,25,15,46,4619,277595815,14274,15479196428160,131867474288427096598998387355817),
         (134217728,339738624,26,19,65,4164,143877210,21972,23960507090025,33491491052962906402121734728001),
         (67108864,230686720,24,21,82,5071,75451334,21426,23377977195342,13306541040299928649223197084567)]
P_BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
for (k,A,m,W,v,H,L,r,N,cap) in strat:
    bb = blockBudget2(m,W,v); sb = sourceBudget2(k-1,m*A,W,v)
    check(f"strat k={k}: {bb}=={r} {sb}=={N} surplus {n*r<N}", bb==r and sb==N and n*r<N)
    check(f"   height n r v/(N-nr)={n*r*v//(N-n*r)} <= {H}", n*r*v//(N-n*r) <= H)
    su = max(stageUnit(s,n,k,L,A,H) for s in range(3))
    check(f"   stage units <= cap ({float(su):.4e} <= {cap:.4e})", su <= cap)
    tot = H + cap*sum(t**3 for t in range(v+1))
    check(f"   total {tot.bit_length()} bits <= BLS/2^128 ({(P_BLS>>128).bit_length()} bits)", tot <= P_BLS//2**128)
print("ALL OK" if ok else "SOME FAILED")
