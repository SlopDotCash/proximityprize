"""Exact half-rate allocations for ordinary layers and mixed slope equations.

Run with assertions enabled. The geometric inequalities are written in
mca-half-layers.md, mca-mixed-slopes.md, and their references.
"""

import argparse
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from math import comb

from probe_mca_center_layers import ranges
from probe_mca_uncovered import (
    N, P, auxiliary, charges, conditioned, derivative, determinant, union,
)


@dataclass(frozen=True)
class Profile:
    mixed: bool
    errors: int
    rich: int
    orders: tuple
    companion: int
    plane: int
    cutoffs: tuple
    expected: int

    def bands(self, j):
        if not self.mixed:
            return (90,75,70,65,62,60,57,53,45,30) if j in (4,5,8) else ()
        if j == 4:
            return (90,75,70,68,66,65,64,62,60,57,53,45,30)
        return (93,80,65,43) if 5 <= j <= 8 else ()

    def base(self,j):
        if j == 0:
            return 590000
        if j == 1:
            return 210000 if self.mixed else 340000
        if j == 4 and self.mixed:
            return 120000
        return 160000


LAYERS = Profile(
    False, 313987000, 146000, (260,245,235,230,227,224,223,222,221,220),
    423, 321, (10,15,18,20,22,24,26,27,28), 2147483614,
)
MIXED = Profile(
    True, 314000000, 110000, (269,257,248,239,233,230,229,228,227,226,225),
    444, 323, (10,15,*range(18,29)), 2147483580,
)


def replay(profile):
    E = profile.errors
    T, D, K = N - E, N // 2 - 1, profile.rich
    C = T - 1 - E // K
    R, COMPANION = profile.orders[0], profile.companion
    A, Y = 15, profile.plane
    assert K>0 and E>0 and COMPANION>R and min(profile.orders)>=40
    assert all(x>y for x,y in zip(profile.orders,profile.orders[1:]))

    @lru_cache(None)
    def layers(h):
        out = []
        for r in profile.orders:
            w = r*T - h*D
            v = (w-1)//D
            assert v>=r>=h
            if (v+1)*w - comb(v+1, 2)*D <= N*comb(r+1, 2)-h*C*r+comb(h, 2)*D:
                continue
            s, value = conditioned(T, D, C, h, r, 1)
            assert value == v
            out.append((r, s, v))
        assert out[0][0] == R
        return out


    @lru_cache(None)
    def terms(h,r,v):
        out = [[] for _ in range(v+1)]
        for b,H,F in charges(T,D,r,h,C,N-(C if h>=2 else D),11,A,Y,v):
            if not profile.mixed or b<=118:
                out[b].append((H,F))
        if profile.mixed:
            for b,H,F in charges(T,D,r,h,C,N-(C if h>=2 else D),10,14,97,v):
                if b>118:
                    w = min(b*T,r*T-h*D)-1
                    out[b].append((H+10*T+1,F+b*b*(10*T+1)+2*b*14*(w-b*D)))
        assert all(len(out[b]) == (1 if b<=A else 2) for b in range(2,v+1))
        return out


    def cutoffs(L):
        """Supply boards at several thresholds. Check the winner by the full column sum."""
        if not L:
            return []
        out = []
        for pct in profile.cutoffs:
            q = L*pct//100
            def score(r, u, q=q):
                w = r*T+u*(L-q)
                v = (w-1)//D
                gap = (v+1)*w-D*comb(v+1,2)-(N-L)*comb(r+1,2)-L*comb(r+u+1,2)
                bill = (w*comb(v+1,2)-v*(v+1)*(2*v+1)*D//6
                        -(N-L)*comb(r+1,3)-L*comb(r+u+1,3))
                s = max(v,r+u,bill//gap) if gap>0 and v>=r+u else 10**12
                return s,v,r,u

            def best(r, q=q, score=score):
                den = L*(T-L+q)
                num = r*((L-q)*(N-L)-den)
                u = max(1,(2*num+den)//(2*den))
                return min(score(r,i) for i in range(max(u-2,1),u+3))

            s,v,r,u = min((best(r) for r in range(10,275,4)),key=lambda row:row[0]+245*row[1])
            if s < 130000:
                assert auxiliary(T,D,L,q,r,u)==(s,v) and v>=r+u
                out.append((q,s,v))
        return out


    def band(j,O,L,stats):
        h = min(j,40)
        boards = layers(h)
        _,s,v = boards[0]
        S,B = conditioned(T,D,C,h,COMPANION,2)
        assert s>=S>=B>=v and P>max(2*R*T*max(v,S),2*v*S,S*S)
        J = min(j*(E+1),N+(j-1)*O)
        beta = max(profile.base(j),K,Y,s-S)
        alpha = (2*N-J-(s-S)*(B-v)-beta*v)//S
        assert alpha>=max(25,4*v+A,B+v) and beta>=max(K,Y,s-S)
        if profile.mixed:
            assert alpha>=10*v+24 and beta>=980
        bill = J+(s-S)*(B-v)+alpha*S+beta*v
        assert bill == max(J+(s-m)*(B-b)+(v-b)*(S-m)+alpha*m+beta*b
                           for m in (0,S) for b in (0,v)) <= 2*N
        aux = cutoffs(L)
        stats["auxiliary"] += len(aux)
        if j<3:
            flat = list(determinant(T,D,C,j,S,24 if j==0 else 1))
        else:
            den = j*(j-1)
            g = max(N-O-E-D-((N-O)*i*(i+1)-2*i*j*C+den*D)//den for i in range(1,j))
            assert g>0
        for b in range(2,v+1):
            for lo,hi,r,value in ranges(boards,b,S,alpha,beta):
                stats["ranges"] += 1
                for H,F in terms(h,r,value)[b]:
                    if j<3:
                        for ml,mh,ga,Bc,Cc,w in flat:
                            if ml>hi or mh<lo:
                                continue
                            rebate = 2*ga if b>A and w*D>=ga else 0
                            slope = (Bc-rebate)*b+Cc+w*H
                            for m in (max(ml,lo), min(mh,hi)):
                                assert slope*m+w*F<=ga*(alpha*m+beta*b),(j,m,b,r)
                                stats["determinant"] += 1
                    else:
                        plane = cost = last = 0
                        for q,ss,vv in aux:
                            if b<=vv and lo<=ss:
                                continue
                            assert q>last
                            plane += (q-last)*vv
                            cost += (q-last)*ss
                            last = q
                        price = min(D,g+last)
                        slope = H+plane+(4 if b<=A else 2)*b*price
                        for m in (lo,hi):
                            assert slope*m+F+cost*b<=price*(alpha*m+beta*b),(j,O,L,m,b,r)
                            stats["transverse"] += 1
        return bill,j,O,L,alpha,beta,s,S,v,B


    def slope(l,a,y,q):
        assert a==(l*T-1)//D==(l*T+q-1)//D and y>=max(a,l+q)
        cols = sum((y+1-w)*(l*T-D*w+i) for w in range(a+1) for i in range(min(w,q)+1))
        rows = sum((y+1-w)*min(l-k,min(w,q)+1-max(0,w-k))
                   for k in range(l) for w in range(k+q+1))
        assert cols>N*rows
        print("slope",l,a,y,q,rows,cols-N*rows)


    if profile.mixed:
        slope(10,14,980,2)
        slope(17,24,96,5)
        assert 2*24+5*14==118
        # Check the common factor caps for every actual pair of slope degrees.
        for k in (1,2):
            c,y,t0,q = 15-k,98-k,10*T-1+k-(k-1)*D,10-k
            assert y>c>q>0 and t0>=c*D and y*D>=q*N
            for h in range(1,k+1):
                u = k-h
                assert 96 <= y+h-1 and c+h-1 == 14-u
                assert t0+(h-1)*D == 10*T-1+k-u*D
    assert P//2**128 == 2*N
    assert C>D and 3*C>N+2*D and 6*(T-D)>=N and C*C>N*D
    print("derivative",derivative(T,D,11,Y),"C",C)
    assert derivative(T,D,11,Y)[0]==A
    S0,B0 = conditioned(T,D,C,0,COMPANION,2)
    assert S0<=K
    stats,peak = Counter(),()
    for j in range(B0+1):
        top = N-union(j,C,D)
        if top<0:
            continue
        stats["heads"] += 1
        O = top
        for pct in (*profile.bands(j),0):
            L = top*pct//100
            assert 0<=L<=O
            peak = max(peak,band(j,O,L,stats))
            stats["bands"] += 1
            O = L-1
        assert O==-1
    print("unconditioned",S0,B0,dict(stats),"peak",peak,"floor",E+1)
    assert peak[0] == profile.expected <= 2*N
    terms.cache_clear()
    layers.cache_clear()
    charges.cache_clear()
    conditioned.cache_clear()


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for case in (LAYERS,MIXED):
        replay(case)
