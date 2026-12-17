# Test of the char-0 "real structure" lemma: a rigid list's centre satisfies Phi' = lambda Phi,
# Phi'(X^m) = conj(Phi(X^{N-1-m})).  Members' error sets come from an F_p search; the centre is
# re-realised over C as the null space of the member conditions.
import sys, numpy as np
from s16_l28_lib import Field
n,k,r=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); fn=sys.argv[4]; L0=int(sys.argv[5]); maxw=int(sys.argv[6])
p=2013265921; F=Field(n,p); N=n-k; t=k+r; e=N-r
zeta=np.exp(2j*np.pi/n)
# map F_p root z^i -> zeta^{i}: our Field uses G[i]=z^i with z primitive; fine (Galois conjugate choice irrelevant)
def loc_c(T):
    c=np.array([1+0j])
    for i in T: c=np.convolve(c,np.array([-zeta**i,1]))
    return c  # low->high
def analyse(mem_sets,label):
    rows=[]
    for A in mem_sets:
        T=[x for x in range(n) if x not in A]
        if len(T)!=e: continue
        z=loc_c(T)
        for j in range(r):
            row=np.zeros(N,complex)
            for i in range(e+1): row[i+j]+=z[i]
            rows.append(row)
    M=np.array(rows)
    U,S,Vh=np.linalg.svd(M)
    sv=S/S[0]
    nullity=sum(1 for x in sv if x<1e-9)+max(0,N-len(S))
    phi=Vh[-1].conj()
    res=np.abs(M@phi).max()
    phiP=np.conj(phi[::-1])
    lam=np.vdot(phi,phiP)/np.vdot(phi,phi)
    dev=np.linalg.norm(phiP-lam*phi)/np.linalg.norm(phi)
    print("%s exact members used=%d  nullity=%d  residual=%.1e  |Phi'-lam Phi|=%.2e |lam|=%.6f"%(label,len(rows)//r,nullity,res,dev,abs(lam)))
lines=open(fn).read().splitlines()
if any(l.startswith('A') for l in lines):   # member file from s16_l28_climb.c verbose mode
    analyse([set(map(int,l.split()[1:])) for l in lines if l.startswith('A')],"L=%d"%sum(1 for l in lines if l.startswith('A')))
    sys.exit(0)
done=0
for line in lines:
    a=line.split()
    if int(a[1])!=L0: continue
    w=list(map(int,a[3:3+n]))
    mem=F.list_members(w,k,t)
    rows=[]
    for A,cw in mem:
        T=[x for x in range(n) if x not in A]
        # raw-member conditions for a superset of size e (short members: take all supersets? use exact ones only)
        if len(T)!=e: continue
        z=loc_c(T)
        for j in range(r):
            row=np.zeros(N,complex)
            for i in range(e+1): row[i+j]+=z[i]
            rows.append(row)
    M=np.array(rows)
    U,S,Vh=np.linalg.svd(M)
    sv=S/S[0]
    nullity=sum(1 for x in sv if x<1e-9)+max(0,N-len(S))
    phi=Vh[-1].conj()   # Phi with M phi = 0 -> phi = conj(last row of Vh)
    res=np.abs(M@phi).max()
    phiP=np.conj(phi[::-1])
    lam=np.vdot(phi,phiP)/np.vdot(phi,phi)
    dev=np.linalg.norm(phiP-lam*phi)/np.linalg.norm(phi)
    print("L=%d exact members used=%d  nullity=%d  residual=%.1e  |Phi'-lam Phi|=%.2e |lam|=%.6f  smallest sv=%s"%(len(mem),len(rows)//r,nullity,res,dev,abs(lam),np.round(sv[-3:],12)))
    done+=1
    if done>=maxw: break
