"""S16 lane 11: pooled statistics over the ROW lines written by s16_l11_brw_rem.py.

Usage: python s16_l11_brw_rem_pool.py _out_s16_l11_brw_rem_full.txt
"""
import sys, re, math
import numpy as np
from scipy import stats
rows=[]
for line in open(sys.argv[1]):
    if line.startswith("ROW"):
        d=dict(kv.split("=") for kv in line.split()[1:])
        rows.append({k:float(v) for k,v in d.items()})
for nmin in (64,):
    for sel,name in ((lambda r: r["n"]>=64,"all n>=64"),(lambda r:r["n"]>=64 and r["J"]>=8,"n>=64, J>=8"),(lambda r:r["n"]>=64 and math.log(r["p"])/math.log(r["n"])>=3,"n>=64, beta>=3"),(lambda r:r["n"]>=64 and math.log(r["p"])/math.log(r["n"])<2.2,"n>=64, beta<2.2")):
        u=np.array([r["u"] for r in rows if sel(r)])
        print("POOLED %s: N=%d mean_u=%.4f (se %.4f) median=%.4f KS_p=%.4f ; mean log u=%.4f (Exp(1): -0.5772)"%(name,len(u),u.mean(),u.std()/math.sqrt(len(u)),np.median(u),stats.kstest(u,"expon").pvalue,np.log(u).mean()))
tr=[r for r in rows if r["n"]>=64 and r["J"]>=1]
sib=np.array([r["sib"] for r in tr]); st=np.array([r["sibtop"] for r in tr if "sibtop" in r])
print("POOLED tree n>=64: N=%d sibling-of-max mean=%.4f se=%.4f sd=%.4f ; signed sibling of 32 largest: mean=%.5f se=%.5f"%(len(sib),sib.mean(),sib.std()/math.sqrt(len(sib)),sib.std(),st.mean(),st.std()/math.sqrt(len(st))))
tw=np.array([r["twist"] for r in tr]); print("POOLED max|D|/max|P|: mean=%.4f sd=%.4f"%(tw.mean(),tw.std()))
for n in (64,256,1024,4096):
    rr=[r for r in rows if r["n"]==n]
    z2=np.array([r["z2"] for r in rr]); n4=np.array([r["N4"] for r in rr]); n4p=np.array([r["N4pred"] for r in rr])
    print("n=%d: N4 total=%.0f predicted total=%.0f ratio=%.3f ; fraction of primes with N4=0: %.3f ; z2 sd=%.3f (Poisson model with orbits of size 24n: 0.5; iid sampling: 1)"%(n,n4.sum(),n4p.sum(),n4.sum()/n4p.sum(),(np.abs(n4)<0.5).mean(),z2.std()))
    for lo,hi in ((0,2.2),(2.2,3.2),(3.2,9)):
        s=[r for r in rr if lo<=math.log(r["p"])/math.log(n)<hi]
        if s:
            a=np.array([r["N4"] for r in s]); b=np.array([r["N4pred"] for r in s])
            print("    beta in [%.1f,%.1f): primes=%d N4 mean=%.1f pred=%.1f zero-fraction=%.2f Poisson prediction exp(-n^3/24p) mean=%.2f"%(lo,hi,len(s),a.mean(),b.mean(),(np.abs(a)<0.5).mean(),np.mean([math.exp(-n**3/24/r["p"]) for r in s])))
