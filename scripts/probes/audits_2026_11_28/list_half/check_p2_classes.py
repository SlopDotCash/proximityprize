
if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: check_p2_classes.py")

# Independent recomputation (own N, C) of the P2 exceptional-class bound J(b) and the cofactor nullity.
import sys
sys.path.insert(0,'/tmp/claude-1000/-home-shaw-Work-proximityprize/9f99de5c-9ef9-41ce-a1ab-8576d47d5ad2/scratchpad/audit')
from fractions import Fraction as F
from math import isqrt
from check_local_rank import note_formula as C
n=2**30; d=n//2-1; t=-(-701*n//1000); s=F(701,1000)
L=n//64; b0=(16*t-1)//(d-1); M=2*n-4*L-b0
def Ncount(W,cap):  # monomials X^i Y^j V^k, k<=cap, i+d j+(d-1)k < W
    tot=0
    for k in range(cap+1):
        room=W-(d-1)*k
        if room<=0: break
        hgt=(room+d-1)//d
        tot+=hgt*room-d*hgt*(hgt-1)//2
    return tot
r=20000
caps=[r*i//12 for i in range(1,13)]
Ccache={}
def CC(a,b):
    if (a,b) not in Ccache: Ccache[(a,b)]=C(a,b)
    return Ccache[(a,b)]
def Z(w,h):
    gain=Ncount(r*t,h)-Ncount(r*t-w,h-1)
    res=n*(CC(r,h)-CC(r,h-1)); jump=CC(r,h-1)-CC(r-1,h-1)
    return F(gain-res,n*jump)
def K(w,b): return F((b-1)*w+b*(w-d+1)-b*(b-1)*d,n)
def usqrt(x,scale=10**9):
    y=x*scale*scale
    return F(isqrt(y.numerator//y.denominator)+1,scale)
mu=usqrt(F(d,n)+F(1,M))
for b,J in [(3,F(9,10)),(4,F(1)),(5,F(63,100)),(6,F(15,100)),(7,F(0))]:
    lo,hi=b*d-1,min(16*t-1,(b+1)*d-2)
    cuts=[lo+(hi-lo)*i//16 for i in range(17)]
    worst=None
    for x,y in zip(cuts,cuts[1:]):
        zs={h:(Z(x,h),Z(y,h)) for h in caps}
        best=min(max(K(w,b)+j*(j+1)+1-2*j*z for w,z in zip((x,y),zs[h])) for j in range(2,b+2) for h in caps)
        worst=best if worst is None else max(worst,best)
    print(f'b={b}: max over subintervals of certified #classes/n = {float(worst):.6f}  (claimed limit {float(J)})')
    if b<=6:
        rr=b-1; eta=F(d,n)-s*s+(1+J)/M
        union=1-(1-mu)**rr+F(rr*(rr-1),2*M)
        dim=int(n*(union+rr*usqrt(J*eta)))+rr+1
        k0=M-dim
        print(f'    dim cap {dim:,}, nullity {k0:,}, (M-1)/(k0-1) = {float(F(M-1,k0-1)):.4f}')
