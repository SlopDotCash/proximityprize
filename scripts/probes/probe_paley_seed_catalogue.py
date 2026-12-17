"""Exact finite checks for the two directed selectors and weighted containers."""
from itertools import combinations, product
from collections import Counter
from math import comb, prod
from fractions import Fraction
from random import Random
rng=Random(20261217)
counts=Counter()

def kernel(p):
    residues={a*a%p for a in range(1,p)}
    return [[0 if x==y else 1 if (x-y)%p in residues else -1 for y in range(p)] for x in range(p)]

def check_pivot(P):
    p=len(P)
    for x,y in combinations(range(p),2):
        assert sum(a*b for a,b in zip(P[x],P[y]))==-1
        for a,b in ((x,y),(y,x)):
            freq=sum(P[a][t]==1 and P[b][t]==-1 for t in range(p))
            assert 4*freq==p-1+P[b][a]-P[a][b]
        for e in (-1,1):
            same=sum(P[x][t]==P[y][t]==e for t in range(p))
            assert 4*same==p-3-e*(P[x][y]+P[y][x])
    return comb(p,2)

def check_selector(P):
    p=len(P)
    t=rng.randrange(p)
    U=[x for x in range(p) if P[x][t]==1]
    V=[x for x in range(p) if P[x][t]==-1]
    m,n=rng.randrange(1,len(U)+1),rng.randrange(1,len(V)+1)
    A,B=rng.sample(U,m),rng.sample(V,n)
    orientation=rng.choice([-1,1])
    counts[orientation]+=1
    def bias(X,Y):
        return Fraction(orientation*sum(P[x][y] for x,y in product(X,Y)),len(X)*len(Y))
    C=rng.choices(B,k=13)
    X=sorted(U,key=lambda x:(-bias([x],C),x))[:m]
    error=max(abs(bias([x],C)-bias([x],B)) for x in range(p))
    assert bias(X,B)>=bias(A,B)-2*error
    R=rng.choices(X,k=13)
    Y=sorted(V,key=lambda y:(y not in C,-bias(R,[y]),y))[:n]
    err=max(abs(bias(R,[y])-bias(X,[y])) for y in range(p))
    assert bias(X,Y)>=bias(X,B)-2*err
    assert not set(X).intersection(Y) and set(C)<=set(Y) and set(R)<=set(X)

def check_weights(P):
    p=len(P)
    n=rng.randint(1,p)
    S=rng.sample(range(p),n)
    w=[rng.randrange(-4,5) if x in S else 0 for x in range(p)]
    h=[sum(a*b for a,b in zip(row,w)) for row in P]
    v=sum(z*z for z in w)
    assert sum(z*z for z in h)==p*v-sum(w)**2
    for r in range(1,5):
        excess=sum(z**(2*r) for z in h)-prod(range(1,2*r,2))*p*v**r
        assert excess<=0 or excess**2<=p*((2*r-1)*sum(map(abs,w))**(2*r))**2
    M=rng.randint(1,p)
    A=rng.sample(range(p),M)
    u=[rng.randrange(-4,5) if x in A else 0 for x in range(p)]
    def cut(X,Y):
        return sum(u[x]*P[x][y]*w[y] for x,y in product(X,Y))
    tau=Fraction(rng.randint(1,6),1000)
    for spectral in (False,True):
        # Compute threshold crossings with integer squares.
        a=M*sum(t*t for t in u) if spectral else (4*M)**2
        b=n*v if spectral else (4*n)**2
        X=[x for x in A if h[x]**2>=tau*tau*b]
        Y=[y for y in S if sum(u[x]*P[x][y] for x in X)**2>=tau*tau*a]
        assert (cut(A,S)-cut(X,Y))**2<=4*tau*tau*a*b
        area=len(X)*len(Y)
        assert cut(X,Y)**2*(M*n)**(1 if spectral else 2)<=a*b*area**(1 if spectral else 2)
        if a*b and cut(A,S)**2>=144*tau*tau*a*b:
            if spectral:
                assert 4*area*a*b>=cut(A,S)**2*M*n
                counts['spectral']+=1
            else:
                assert 32*area>=abs(cut(A,S))
                counts['cut']+=1

def check_coloring(P):
    p=len(P)
    # Exhaust all colors, allowing the two input sets to share labels.
    A=set(range(p-1))
    B=set(range(1,p))
    projected=0
    for coloring in product((0,1),repeat=p):
        X=[a for a in A if coloring[a]]
        Y=[b for b in B if not coloring[b]]
        assert set(X).isdisjoint(Y)
        projected+=sum(P[a][b] for a,b in product(X,Y))
    assert 4*projected==2**p*sum(P[a][b] for a,b in product(A,B))
    counts['colorings']+=2**p

def relabel(P):
    p=len(P)
    c=next(i for i in range(p) if P[i][0]==-1)
    slots=[x for x in range(1,p) if x!=c]
    small=slots[:max((p-5)//4,0)]
    pos=[i for i in slots if P[i][0]==P[i][c]==1]
    neg=[i for i in slots if P[i][0]==1 and P[i][c]==-1]
    n=0
    for X in combinations(small,2):
        permutation={0:0,c:c}
        xx,yy=list(pos),list(neg)
        for i in small:
            permutation[i]=xx.pop() if i in X else yy.pop()
        permutation.update(zip(slots[len(small):],sorted(set(slots)-set(permutation.values()))))
        assert sorted(permutation.values())==list(range(p))
        U=[i for i in slots if P[permutation[i]][0]==1]
        result=sorted(U,key=lambda i:(-P[permutation[i]][c],i))[:2]
        assert result==list(X)
        n+=1
    return n

if __name__=='__main__':
    pairs=menus=tests=0
    for p in [5,7,11,13,17,19,23,29,31,37,41,43,47]:
        P=kernel(p)
        pairs+=check_pivot(P)
        if p<=13:check_coloring(P)
        menus+=relabel(P)
        for i in range(80):
            check_selector(P)
            check_weights(P)
            tests+=1
    print('exact pivot pairs',pairs,'relabeled outputs',menus)
    print('two-step replacements',tests,'weighted moment checks',4*tests,'area checks',2*tests)
    assert all(counts[key] for key in [1,-1,'cut','spectral','colorings'])
    print('orientations positive/negative',counts[1],counts[-1])
    print('nonvacuous cut and spectral comparisons',counts['cut'],counts['spectral'])
    print('overlapping to disjoint colorings',counts['colorings'])
