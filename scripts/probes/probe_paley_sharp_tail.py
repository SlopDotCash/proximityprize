"""Exact checks for ordered conditional entropies and Paley tail counting.
All comparisons use integer or rational arithmetic. No external dependencies.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product, combinations
from math import prod, comb, perm
from random import Random

rng=Random(17401)

def chi(p,x):
    u=pow(x,(p-1)//2,p)
    return -1 if u==p-1 else u

def check_gram(p):
    P=[[chi(p,x-y) for y in range(p)] for x in range(p)]
    count=0
    for j in range(70):
        m=rng.randint(2,(p+1)//2)
        A=rng.sample(range(p),m)
        a=[rng.choice((-1,1)) for _ in A]
        W=[sum(s*P[x][y] for x,s in zip(A,a)) for y in range(p)]
        assert sum(w*w for w in W)==p*m-sum(a)**2
        minority=(m-abs(sum(a)))//2
        for r in range(1,m//2+1):
            cap=r*((p-1)//2+m-2*r)-max(0,r-minority)*max(0,m-r-minority)
            assert sum(max(0,w*w-(m-(y in A)-2*r)**2) for y,w in enumerate(W))<=4*cap
            count+=1
    return P,count

def volume(seq):
    # Product n_i^n_i for the multiplicities on a list.
    return prod(n**n for n in Counter(seq).values())

def ch(X,Z):
    # exp(#observations times the empirical conditional entropy)
    return F(volume(Z),volume(zip(X,Z)))

def checks(P):
    n=len(P)
    U=rng.sample(range(n),min(6,n))
    V=rng.sample(range(n),min(6,n))
    f=[rng.choice((-1,1)) for _ in range(n)]
    g=[rng.choice((-1,1)) for _ in range(n)]
    a,b=rng.choice([(2,3),(3,2),(3,3)])
    K=lambda x,y:P[x][y]*f[x]*g[y]
    vals=[(sum(K(x,y) for x in A for y in B),A,B)
          for A in combinations(U,a) for B in combinations(V,b) if not set(A)&set(B)]
    if not vals:return 0
    top=max(v for v,_,_ in vals)
    family=[(X,Y) for v,A,B in vals if v==top for X in permutations(A) for Y in permutations(B)]
    N=len(family)
    X=[a[0] for a,b in family]
    assert a*b*sum(K(x[0],y[0]) for x,y in family)==N*top
    old=ch(X,[()]*N)
    ratios=[]
    for j in range(b):
        Z=[y[:j] for x,y in family]
        Y=[y[j] for x,y in family]
        hx,hy=ch(X,Z),ch(Y,Z)
        assert old==hx
        new=ch(X,list(zip(Y,Z)))
        info=hx/new
        assert info>=1
        ratios.append(info)
        old=new
        assert N**N <= n**(j*N)*hx**a*hy**(b-j)
        joint=Counter(zip(Z,X,Y))
        cx,cy,c=Counter(zip(Z,X)),Counter(zip(Z,Y)),Counter(Z)
        delta=F(0)
        tv=F(0)
        for z in c:
            # $mu$ and $nu$ are empirical conditional marginals.
            for x,y in product(U,V):
                yx=joint[z,x,y]
                uv=F(cx[z,x]*cy[z,y],c[z])
                delta+=(yx-uv)*K(x,y)
                tv+=abs(yx-uv)
        assert abs(delta)<=tv
    assert prod(ratios)<=n**N
    assert min(ratios)**b<=n**N
    return N

def squarefield(p,L,s):
    Q=p*p
    assert 2*s<=p
    D=next(d for d in range(2,p) if chi(p,d)==-1)
    sq={((x*x+D*y*y)%p,2*x*y%p) for x,y in product(range(p),repeat=2)}
    assert all((z,0) in sq for z in range(1,p))
    # Sequentially choose each side as an unordered set.
    i=comb(p,s)*comb(Q-p,L-s)
    j=comb(p-s,s)*comb(Q-p-L+s,L-s)
    lhs=F(i*j,comb(Q,L)*comb(Q-L,L))
    rhs=F(comb(L,s)**2*perm(p,2*s)*perm(Q-p,2*L-2*s),perm(Q,2*L))
    assert lhs==rhs>0
    return lhs

def check_truncation(P):
    n=len(P)
    a=rng.sample(range(n),min(7,n))
    b=rng.sample(range(n),min(7,n))
    v=[rng.randint(1,10) for _ in a]
    w=[rng.randint(1,10) for _ in b]
    K=lambda x,y:P[x][y]
    delta=F(sum(i*j*(1-K(x,y)) for x,i in zip(a,v) for y,j in zip(b,w)),sum(v)*sum(w))
    alpha=F(1,3)
    X=[x for x,i in zip(a,v) if n*i*i>=sum(v)**2*alpha**2]
    Y=[y for y,j in zip(b,w) if n*j*j>=sum(w)**2*alpha**2]
    assert alpha**2*sum(1-K(x,y) for x,y in product(X,Y))<=n*delta

if __name__=='__main__':
    nr=tuples=instances=0
    for p in (7,11,13,17,19,23,29,31):
        P,n=check_gram(p)
        nr+=n
        for _ in range(16):
            t=checks(P)
            tuples+=t
            instances+=bool(t)
            check_truncation(P)
    print(nr,'signed determinant tests')
    print(instances,'conditional entropy tests over',tuples,'ordered tuples')
    print('128 truncation tests')
    square=0
    for p in (3,5,7,11,13,17,19,23,29,31):
        for L in range(1,p+1):
            for s in range(1,min(L,p//2)+1):
                squarefield(p,L,s)
                square+=1
    print(square,'exact square field probabilities')
