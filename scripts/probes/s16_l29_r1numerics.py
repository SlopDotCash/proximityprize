"""Lane 29 (swarm 2026-12-16): numerics of Corollary R1 at agreement k+1, rate 1/2, c = 3.

`run`: the survey's bound (P_J <= P_2 for j >= 2).  `run1`: the bound actually formalised in
_S16L29R1Rate12N64.lean (one anchor, P_J <= P_1 for every j).  Ratios are max_j B_j / P with
P = C(n, e)/n.  Exact integer arithmetic.  Usage: python3 s16_l29_r1numerics.py 64 128
"""
import sys
from math import comb
from fractions import Fraction as Fr
def counts_excl(n, excl, m):
    # number of m-subsets of Z/n \ excl with each sum s
    tab=[[0]*n for _ in range(m+1)]; tab[0][0]=1
    for a in range(n):
        if a in excl: continue
        for mm in range(m,0,-1):
            row=tab[mm]; prev=tab[mm-1]
            for s in range(n):
                row[(s+a)%n]+=prev[s]
    return tab[m]
def run(n,k,c=3):
    e=n-k-1; P=Fr(comb(n,e),n); C=comb(n,e-2); L2=comb(n,k)//comb(k+2,2)
    P1=max(counts_excl(n,{0},e-1))
    P2=max(max(counts_excl(n,{0,y},e-2)) for y in range(1,n//2+1))
    print(f"n={n} k={k} e={e} P={P} C={C} L2={L2} P1/P={float(P1/P):.4f} P2/P={float(P2/P):.4f} 3C/P={float(c*C/P):.3f} L2/P={float(L2/P):.4f}")
    worst=0
    for j in range(1,e):
        lam=min(j,e-j); nu=Fr(e*(e-1-lam),2); w=j*(e-j)-j
        PJ = P1 if j==1 else min(P2, comb(n-j,e-j))
        full = max(0, PJ*(1-w/nu))
        B = full + c*C/nu + L2
        worst=max(worst,B/P)
        if j<6 or j>e-4 or abs(j-e//2)<2: print(j, lam, float(nu), w, f"{float(B/P):.4f}", f"full={float(full/P):.3f} nf={float(c*C/nu/P):.3f}")
    print("max ratio", float(worst))

def run1(n,k,c=3):
    e=n-k-1; P=Fr(comb(n,e),n); C=comb(n,e-2); L2=comb(n,k)//comb(k+2,k)
    P1=max(counts_excl(n,{0},e-1))
    worst=0;wj=None
    for j in range(1,e):
        lam=min(j,e-j); a=2*(j*(e-j)-j); b=e*(e-1-lam)
        B=Fr(max(P1*(b-a),0)+2*c*C,b)+L2
        if B/P>worst: worst=B/P; wj=j
    print(n,k,"P1-only worst",float(worst),"at j",wj,"P1=",P1, "P=",P)

for n in map(int, sys.argv[1:]):
    run(n, n // 2)
    run1(n, n // 2)
