"""Lane 28: middle-segment apolar test (as inv_structure_detect.py of the 2026-11-29 survey).
For each rational type (a, c) the middle segment u_m = Phi(X^m), a <= m <= N-1-c, of the centre's
syndrome is an exponential sum over the anchor set J iff its minimal recurrence (Berlekamp-Massey)
has all roots in mu_n and length <= half the segment.  Prints the shortest representations.
usage: s16_l28_structure.py n k word...   (word over p = 2013265921)"""
import sys
from s16_l28_lib import Field
def bm(seq, p):
    C=[1]; B=[1]; L=0; m=1; b=1
    for i in range(len(seq)):
        d=seq[i]
        for j in range(1,L+1): d=(d+C[j]*seq[i-j])%p
        if d==0: m+=1; continue
        T=C[:]; coef=d*pow(b,p-2,p)%p
        C=C+[0]*(len(B)+m-len(C))
        for j in range(len(B)): C[j+m]=(C[j+m]-coef*B[j])%p
        if 2*L<=i: L=i+1-L; B=T; b=d; m=1
        else: m+=1
    return C[:L+1],L
def structure(F,k,w,maxac=5):
    p=F.p; n=F.n; N=n-k
    s=F.syndrome(w,N)
    out=[]
    for a in range(0,maxac+1):
        for c in range(0,maxac+1-a):
            u=[s[m] for m in range(a,N-c)]
            M=len(u)
            if M<2: continue
            if all(v==0 for v in u): out.append((a+c,a,c,())); continue
            C,L=bm(u,p)
            if 2*L>M: continue
            # connection polynomial C(x) = 1 + c1 x + ... ; roots of reversed poly x^L + c1 x^{L-1} + ... are the J
            J=[]
            for i,y in enumerate(F.G):
                v=0
                for coef in C: v=(v*y+coef)%p   # evaluates y^L + c1 y^{L-1} + ... (C read high->low reversed)
                if v==0: J.append(i)
            if len(J)==L: out.append((a+c+L,a,c,tuple(J)))
    out.sort()
    return out
if __name__=="__main__":
    n,k=int(sys.argv[1]),int(sys.argv[2]); w=list(map(int,sys.argv[3:3+n]))
    F=Field(n,2013265921)
    for tot,a,c,J in structure(F,k,w)[:6]:
        print("length %d: rational (%d,%d) + %d anchors %s"%(tot,a,c,len(J),J))
