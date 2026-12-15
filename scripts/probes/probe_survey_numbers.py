
import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from math import comb, log2, sqrt, lgamma, log, ceil, floor, exp, isqrt
def lg2comb(n,k):
    return (lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1))/log(2)
def H(x): return 0 if x in (0,1) else -x*log2(x)-(1-x)*log2(1-x)
n=2**30
print("== Johnson / UDR / capacity error counts at n=2^30")
for j in (1,2,3,4):
    k=n>>j
    J=n-sqrt(n*(k-1))
    print(f"rate 1/{2**j}: k={k}  UDR floor((n-k)/2)={(n-k)//2}  Johnson n-sqrt(n(k-1))={J:.2f} ({J/n:.6f})  capacity n-k+1={n-k+1}")
print("== a_1(rho) of DKT26 (first-order hidden-derivative curve)")
rc=11-3*sqrt(13)
def a1(r):
    if r>=rc: return (3*r+2*sqrt(r*(5-r)*(2-r)))/(8-r)
    lo,hi=0.0,1.0
    t=sqrt(r/2)
    for _ in range(200):
        m=(lo+hi)/2
        if m*m*(m+3)<t: lo=m
        else: hi=m
    return t*(1+lo)
for j in (1,2,3,4):
    r=2.0**-j
    print(f"rate 1/{2**j}: a1={a1(r):.6f}  radius 1-a1={1-a1(r):.6f}  Johnson radius {1-sqrt(r):.6f}  capacity {1-r:.6f}; errors at n=2^30: {int((1-a1(r))*n)}")
print("rho_c =",rc)
print("== Al Kindi-type structured list lower bound: n=h*s, kappa=m*h, list >= C(s-1,m+1)/s at errors n-(m+2)h+1")
def alk(n, j, B):
    out=[]
    a=j+1
    while True:
        s=2**a
        if s>n: return None
        m=s>>j
        if 1<=m<=s-2:
            L=lg2comb(s-1,m+1)-log2(s)
            if L>log2(B):   # strictly more than B codewords
                h=n//s
                e=n-(m+2)*h+1
                return s,m,L,e
        a+=1
for name,B in (("B=2^30 (first prime)",2**30),("B=2^31 (second prime)",2**31),("B=2^128 (q~2^256)",2**128),("B=2^98 ",2**98)):
    for j in (1,2,3,4):
        s,m,L,e=alk(n,j,B)
        print(f"{name} rate 1/{2**j}: s={s} m={m} log2(list)>={L:.1f}  first failure <= {e}  ({e/n:.6f}; gap to capacity {(1-2.0**-j)-e/n:.6f})")
print("== better.codes instance n=2^18, k=2^17, q=p^6, p=2130706433")
p=2130706433; q=p**6
print("log2 q =",log2(q)," B=floor(q/2^128) log2 =",log2(q//2**128))
print(alk(2**18,1,q//2**128))
print("== Elias radius gap H(rho)/log2 q")
for lq in (158,159,186,256):
    print(lq,[round(H(2.0**-j)/lq,5) for j in (1,2,3,4)])
print("== S-two type prediction eta = c2*H(rho)/log2(B/n) (MCA) and c2*H(rho)/log2(B) (list), c2=1,2")
for name,lB in (("q~2^256, B=2^128",128),("better.codes B=2^58, n=2^18",58)):
    nn=30 if lB==128 else 18
    for c2 in (1,2):
        print(name,"c2=",c2,"list eta:",[round(c2*H(2.0**-j)/lB,4) for j in (1,2,3,4)],"mca eta:",[round(c2*H(2.0**-j)/(lB-nn),4) for j in (1,2,3,4)])
print("== cost of the support-rank tests at n=2^30")
for name,B in (("first prime B=n",2**30),("second prime B=2n",2**31)):
    for j,e in ((1,268435457),(2,447392428)):
        k=n>>j; t=n-e; s=max(t,k+1)
        lsup=lg2comb(n,s)
        print(f"{name} rate 1/{2**j} e={e}: log2 C(n,s)={lsup:.3e}; log2 #support assignments = (B+1)*that = {(B+1)*lsup:.3e}; log2 #scalar sets C(q-2,B-1) ~ {(B-1)*(158+log2(exp(1))-log2(B-1)):.3e}")
    # list
    for j,e in ((1,314491700),):
        t=n-e
        print(f"{name} list rate 1/2 e={e}: log2 C(n,t)^(B+1) = {(B+1)*lg2comb(n,t):.3e};  general IE sum has 2^C(B+1,2) terms, log2 = {comb(B+1,2):.3e}")
print("== DKT Thm 5.12 constant at minimum multiplicity m=3: (8/3) t^3 / rho_- with t=3.5")
for j in (1,2,3,4):
    r=2.0**-j
    print(f"rate 1/{2**j}: {(8/3)*3.5**3/r:.1f} n ; valid when ceil(sqrt(rho)/(2 eta))<=3 i.e. eta >= {sqrt(r)/6:.4f}")
print("== DKT Thm 5.13 at gap 0.24: list<=307n, MCA count<=1325775 n^2: log2 =", log2(1325775)+60, " -> needs q >= 2^", 128+log2(1325775)+60)
