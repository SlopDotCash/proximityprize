#!/usr/bin/env python3
"""z*-distribution over many primes: for each prime p == 1 (mod 2m), find the rigidity
threshold z* (least z with no nonzero {-W..W} vector in a_r) by exact meet-in-the-middle
counting at z near z_fm, and compare to round(z_fm). Tests whether any prime (including
near-Fermat p = g^m + c) has the list floor shifted: z* > round(z_fm) + 1 would mean
structured non-rigidity persists past the counting line. Standard library, exact, deterministic."""
import argparse, itertools, random, math
from collections import defaultdict
import sys
sys.path.insert(0,".")
from probe_norm_band_surplus import is_prime, order_gen, count_vectors

def zstar(m,p,g,W,zlo,zhi):
    # count at increasing z until 0; return first z with count 0 (search zlo..zhi)
    for z in range(max(1,zlo),zhi+1):
        if count_vectors(m,p,g,z,W)==0:
            return z
    return None

def main():
    # allow_abbrev=False: --np must not be silently accepted as --nprimes, or a
    # truncated flag quietly changes how many primes the scan reports on.
    ap=argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    ap.add_argument("--nu",type=int,required=True); ap.add_argument("--W",type=int,default=2)
    ap.add_argument("--nprimes",type=int,default=300); ap.add_argument("--around",type=int,default=14)
    ap.add_argument("--seed",type=int,default=7)
    a=ap.parse_args()
    # Out-of-domain arguments must refuse instead of reporting a vacuous or
    # trivial scan as a result: --nprimes 0 printed an empty histogram with
    # zero anomalies, --W 0 counts only the zero vector, --nu 0 makes
    # order_gen search forever for an element of order 1 other than 1, and a
    # negative --nu/--around crashed on the shift.
    if a.nu<1: ap.error("--nu must be at least 1")
    if a.W<1: ap.error("--W must be at least 1")
    if a.nprimes<1: ap.error("--nprimes must be at least 1")
    if a.around<0: ap.error("--around must be at least 0")
    n=1<<a.nu; m=n//2; fm_log=math.log2(2*a.W+1)
    base=1<<a.around; kk=(base-1)//n+1; primes=[]
    while len(primes)<a.nprimes:
        p=kk*n+1
        if is_prime(p): primes.append(p)
        kk+=1
    hist=defaultdict(int); anomalies=[]
    for p in primes:
        g=order_gen(p,n,a.seed)
        zfm=m*fm_log/math.log2(p); rz=round(zfm)
        zs=zstar(m,p,g,a.W,max(1,rz-2),rz+3)
        if zs is None:
            # No zero count through round(z_fm)+3 means z* lies past the
            # window, which is exactly the shifted-floor anomaly this probe
            # exists to report; skipping it printed zero anomalies instead.
            anomalies.append((p,g,f">{rz+3}",round(zfm,2)))
            continue
        d=zs-rz; hist[d]+=1
        if zs> rz+1 or zs< rz-1:
            anomalies.append((p,g,zs,round(zfm,2)))
    print(f"# n={n} m={m} W={a.W} primes={len(primes)} around 2^{a.around}")
    print(f"# histogram of (z* - round(z_fm)):")
    for d in sorted(hist): print(f"    {d:+d}: {hist[d]}")
    print(f"# anomalies (|z* - round(z_fm)| >= 2): {len(anomalies)}")
    for p,g,zs,zf in anomalies[:20]: print(f"    p={p} g={g} z*={zs} z_fm={zf}")
if __name__=="__main__": main()
