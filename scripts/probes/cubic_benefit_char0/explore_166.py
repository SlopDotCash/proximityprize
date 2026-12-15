
import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import numpy as np, cmath
n=16
z=cmath.exp(2j*cmath.pi/n)
A1=[0,1,2,4,9,12]; A2=[3,7,8,10,11,15]; A3=[5,13,14]
P=np.poly([z**a for a in A1]); Q=np.poly([z**a for a in A2])
x=z**A3[0]
lam=np.polyval(P,x)/np.polyval(Q,x)
for a in A3: print(a, np.polyval(P,z**a)/np.polyval(Q,z**a))
R=P-lam*Q
rts=np.roots(R)
for t in rts:
    ang=cmath.phase(t)/(2*cmath.pi)*n
    print(abs(t), ang%n)
print("lambda",lam,abs(lam), cmath.phase(lam)/(2*cmath.pi)*n)
print("--- root of unity test for non-grid roots")
for t in rts:
    ang=(cmath.phase(t)/(2*cmath.pi)*n)%n
    if min(abs(ang-a) for a in range(n+1))<1e-6: continue
    best=None
    for k in range(1,5000):
        if abs(t**k-1)<1e-7:
            best=k;break
    print(t, "order", best)
