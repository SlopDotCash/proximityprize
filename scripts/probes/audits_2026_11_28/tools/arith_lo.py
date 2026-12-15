"""Exact lo-witness arithmetic (n = 2^30, k = 2^28, e = 447392427); takes no arguments."""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

n=2**30; k=2**28; d=k-1; e=447392427; t=n-e
print("t",t, t==626349397)
D=3*t-3*d-n; print("Delta",D)
h=1+(n-2*d)//2; print("h",h)
coef1=sum((h+1-j)*(t-j*d) for j in range(3)); cond1=(h+1)*n
print("Q1 surplus", coef1-cond1, "formula hD-(n-2d)=", h*D-(n-2*d))
coef2=sum((17-j)*(2*t-j*d) for j in range(4)); print("Q2 coef - 50n", coef2-50*n)
# conditions 17+17+16 per site
for i in (0,1):
    print("i",i, i*(e+1)+(3-i)*h+32+16+2*4128, "< n+1:", i*(e+1)+(3-i)*h+32+16+2*4128 < n+1)
print("per secant", n+1-(e+1)-(h+16), "e/2+1", e/2+1)
print("2(e+1)",2*(e+1))
print("outside both cores", n-2*(t-1)+d)
print("check n-2(t-1)+3d == t", n-2*(t-1)+3*d==t)
# Lean numbers
print("w-d", 1252698793-268435455, "2(w-d)", 2*(1252698793-268435455))
print("t ok for TwoRichFloor ht",t==626349397)
P=2**30*(2**128+192)+1
print("2^30*2^128 <= P", 2**30*2**128<=P, " 894784856*2^128<=P", 894784856*2**128<=P)
print("(N+2)*2^128 > P", (n+2)*2**128>P)
# Hi witness arithmetic
m=2**26; r=(m-1)//3; dd=(m-2)//2
core=8*m+r+dd; thr=core+1; print("r",r,"d",dd,"core",core,"thr",thr,"radiusNum",n-thr)
print("safe coords", n-2*dd-(dd+1), "labels", n-2*dd-(dd+1)+3*(dd+1))
print("degree budget 3m+2d+1", 3*m+2*dd+1, "k-1", k-1)
from fractions import Fraction as Fr
print(Fr(n-thr,n), Fr(43,96)+Fr(1,3*n), Fr(n-thr,n)==Fr(43,96)+Fr(1,3*n))
