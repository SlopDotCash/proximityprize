"""Replay the finite comparisons using only integers and rational arithmetic."""
from fractions import Fraction as F
from math import prod

n = 2**30
a = 722350000
def check(ok):
    if not ok:
        raise ValueError('failed certificate')

def parts(L, top=100):
    if not L:
        yield ()
    for c in range(1,min(top,L)+1):
        for tail in parts(L-c,c):
            yield (c,)+tail

def shift(q,L,A,B,C,cap):
    # Minimum over the nonzero vote counts. Unused observations may
    # always be put on fresh symbols, incurring zero extra pairs.
    for votes in parts(L):
        best = [0] + [10**12]*q
        for c in votes:
            best = [min(best[i-b]+b*(b-1)-A*b*c for b in range(i+1))
                    for i in range(q+1)]
        check(min(best)+B*sum(c*(c-1) for c in votes) >= C)
    z = F(A*L*q*a - n*(B*(L*(L-1)//2)-C), n*q*(q-1))
    t = (cap or 0)+1
    j = next(j for j in range(1,t) if 4*j*t*z>2*j*(j+1)+t*(t-1)) if cap else '-'
    print('shift',q,L,z,float(z),'packing',cap,j)
    return z

def first(N,T,r,b,v,cap):
    d=N//2-1
    S=sum(max(0,r*T-d*i+j) for i in range(b+1) for j in range(min(i,v)+1))
    C=sum(min(r-i,min(i,j)-max(0,j-v)+1) for i in range(r) for j in range(i+v+1))
    check(T>d and S>N*C)
    cost=2*b*v-v*v+b+d*(4*b*v-2*b-2*v*v)+F(v*(N-d),T-d)
    check(cost<=cap*N)

def rank(r,W,v):
    # dp[j][l] counts weight < l, sum <= t in j positive slots.
    length=r+W+2
    dp=[[0]+[1]*length for _ in range(5)]
    u=w=R=0
    for t in range(v+1):
        if t:
            for j in range(1,5):
                dp[j]=[x+y for x,y in zip(dp[j-1],[0]*j+dp[j][:-j])]
        c=dp[4]
        k=c[W+1]
        u+=k
        w+=t*k
        R+=sum(min(c[max(0,i+r-t)]-c[max(0,i-t)],k-c[max(0,i)]) for i in range(1-r,W+1))
    print('rank',r,W,v,u,w,R)
    return r,W,v,u,w,R

def count(N,data):
    r,W,v,u,w,per_site=data
    D=N//2-1
    T=N*a//n
    check(T>D and r*T*u-D*w>N*per_site)
    J=v+5*W
    M=prod(1+5*i for i in range(5))
    R=F((D+1)*N*(5+2*(J-21)),T)
    P=F((D+1)*N*2*(v-1),T)
    check(R>=M and P>=1)
    bound=2*((J*R**4+v*J**2*R**3)/M+4*v*v*P**3)
    check(bound<(434 if a==722350000 else 610)*10**35)
    print('class',N,'surplus',r*T*u-D*w-N*per_site,'cap',int(bound))
    return bound

def run():
    new=a==722292558
    L,d,c,e=(16,12,42,72) if new else (15,11,36,60)
    check((d+1)**2//4==c and (2*d+1)**2//4==2*c+e)
    check(2*(4*d*L*a-(L*(L-1)+4*c)*n)>3*e*n)
    check(9*8*a*a>32*n*n)
    check(2*a-n>n//4)
    z4=shift(4,4,3,2,-12,None)
    z5=shift(4,5,2,1,-8,4)
    z6=shift(4,6,2,1,-8,1)
    z10=shift(4,10,F(7,6),F(1,3),F(-20,3),1)
    check(z4+z10>F(3,2) and z5+z6>F(3,2))
    shift(8,5,F(14,3),5,F(-100,3),1)
    shift(8,4,5,6,-32,256 if new else 202)
    shift(16,4,11,F(82,3),-136,8)
    shift(32,4,23,116,-560,5)
    shift(64,4,45,450,-2088,4)
    # An order-four average gives some shift among three. The positive differences are 1, 2 and 3.
    first(n,int(z4*n),222,306,68,36686)
    for L,r,b,v,cap in ((8,22,30,5,245) if new else (8,20,27,5,218),(9,14,19,3,86)):
        s=F(24*L*a-(L*(L-1)+48)*n,36*n)
        print('edge',L,s,float(s))
        for j in range(2,30):
            N=2**j
            T=int(N*s+F(L*(L-1),18))
            if T<=N:
                first(N,T,r,b,v,cap)
    data=rank(530,375,715) if new else rank(500,350,675)
    extra=data if new else rank(800,560,1080)
    last=0
    for e in range(4,21):
        value=count(2**e,extra if e==10 else data)
        if e>10:
            check(value>last)
        last=value
if __name__=='__main__':
    for a in (722350000,722292558):
        print('threshold',a)
        check(3*a>2*n)
        run()
    for h,p,u,v in [(F(49,100),F(91,100),F(455,1000),F(455,1000)),
                    (F(24,100),1,F(71,100),F(29,100))]:
        L=2 if p<1 else 3
        hit=h*p+(1-h)*((L-1)*u+v)/L
        pairs=h+(1-h)*F(L-2,L)
        shift_freq=h*(p*p+(1-p)**2)+(1-h)*(u*u+v*v+(1-u-v)**2)
        print('relaxation',L,hit,pairs,shift_freq)
        check(hit*n>=722350000 and 2*pairs<1 and 2*shift_freq**2<1)
