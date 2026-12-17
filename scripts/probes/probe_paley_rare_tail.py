"""Small exhaustive checks of the lower bound in the exceptional-tail comparison."""
from itertools import combinations, product
from math import comb,perm
from fractions import Fraction
from functools import lru_cache

def replay(p,M,N):
    square={x*x%p for x in range(1,p)}
    K=[[0 if x==y else 1 if (x-y)%p in square else -1 for y in range(p)] for x in range(p)]
    @lru_cache(None)
    def cost(A,B):
        return max(sum(abs(sum(u*K[x][y] for u,x in zip(signs,A))) for y in B)
                   for signs in product((-1,1),repeat=len(A)))
    def rect(s,t):
        for A in combinations(range(p),s):
            for B in combinations([y for y in range(p) if y not in A],t):
                yield A,B
    full=list(rect(M,N))
    assert len(full)==comb(p,M)*comb(p-M,N)
    maxima={}
    n=0
    for s,t in product(range(1,M+1),range(1,N+1)):
        U,V=max(rect(s,t),key=lambda x:cost(*x))
        maxima[s,t]=cost(U,V)
        containing=[(A,B) for A,B in full if set(U)<=set(A) and set(V)<=set(B)]
        assert Fraction(len(containing),len(full))==Fraction(perm(M,s)*perm(N,t),perm(p,s+t))
        assert all(cost(A,B)>=cost(U,V) for A,B in containing)
        for A,B in full:
            total=sum(K[x][y] for x,y in product(A,B))
            summed=sum(sum(K[x][y] for x,y in product(a,b)) for a,b in product(combinations(A,s),combinations(B,t)))
            assert summed*M*N==total*comb(M,s)*comb(N,t)*s*t
            n+=1
    for j in range(1,M*N+1):
        I=min((s+t for (s,t),w in maxima.items() if w>=j),default=None)
        tail=sum(cost(A,B)>=j for A,B in full)
        assert (tail==0) if I is None else tail*p**I>=len(full)
    return n

print(sum(replay(*params) for params in [(5,2,2),(7,2,3),(11,3,3)]),'signed subset averages and all integer cut thresholds checked')
