"""Integer and rational checks of the asymmetric Paley entropy argument."""
from fractions import Fraction as F
from itertools import product,permutations
from math import comb,perm,prod
from collections import Counter
from random import Random
rng=Random(1640317)

def matrix(q):
    sq={x*x%q for x in range(1,q)}
    return [[0 if x==y else 1 if (x-y)%q in sq else -1 for y in range(q)] for x in range(q)]

def labels(P,M,N):
    # Rational product law on three states. Directly total the first two moments.
    q=len(P)
    L=rng.randint(2,min(q,6))
    D=8
    f,g=[[rng.choice((1,-1)) for i in range(L)] for _ in range(2)]
    K=[[P[i][j]*f[i]*g[j] for j in range(L)] for i in range(L)]
    u,v=[0]*L,[0]*L
    for _ in range(D*M):
        i=rng.randrange(L)
        if u[i]+v[i]<D and rng.randrange(2):u[i]+=1
    for _ in range(D*N):
        i=rng.randrange(L)
        if u[i]+v[i]<D and rng.randrange(2):v[i]+=1
    n=sum(u);m=sum(v)
    if n*m==0:return 0
    pairs=list(product(range(L),repeat=2))
    E=F(sum(u[i]*v[j]*K[i][j] for i,j in pairs),D*D)
    tot=first=second=0
    for seq in product(range(3),repeat=L):
        w=prod((D-a-b,a,b)[s] for s,a,b in zip(seq,u,v))
        if not w:continue
        T=sum(K[i][j] for i,j in pairs if seq[i]==1 and seq[j]==2)
        tot+=w
        first+=w*T
        second+=w*T*T
    assert tot==D**L and F(first,tot)==E
    s,t=F(n,D),F(m,D)
    assert 0<=F(second,tot)-E*E<=2*(s*t*t+s*s*t)+s*t+2*s*t*min(s,t)
    for W in (u,v):
        a=sorted(W,reverse=True)
        n=sum(a)
        weights=[i*(x-y) for i,(x,y) in enumerate(zip(a,a[1:]+[0]),1)]
        assert sum(weights)==n
        for j in range(L):
            assert sum(F(w,i+1) for i,w in enumerate(weights) if i>=j)==a[j]
        # Exponentiate n times the entropy inequalities.
        H=F(n**n,prod(x**x for x in a))
        Hq=sum(F(1,i) for i in range(1,q+1))
        size=prod(i**w for i,w in enumerate(weights,1))
        assert size<=H<=size*Hq**n
    return 1

def conditional(P,s,t):
    q=len(P)
    U=range(min(q,5))
    V=range(max(0,q-5),q)
    signed=[]
    for x,y in product(permutations(U,s),permutations(V,t)):
        if set(x)&set(y):continue
        for f in product((-1,1),repeat=s):
            for g in product((-1,1),repeat=t):
                val=sum(P[a][b]*i*j for a,i in zip(x,f) for b,j in zip(y,g))
                if val*2>=s*t:signed.append((tuple(zip(x,f)),tuple(zip(y,g))))
    assert signed
    cases=0
    for j in range(t):
        by={}
        for x,y in signed:by.setdefault(y[:j],[]).append((x,y[j:]))
        for z,seq in by.items():
            n=len(seq)
            X=Counter(x[0] for x,y in seq);Y=Counter(y[0] for x,y in seq)
            for a in range(q):
                occurrence=sum(a in dict(x) or a in dict(y) for x,y in seq)
                assert occurrence==sum(s*X[a,i]+(t-j)*Y[a,i] for i in (-1,1))<=n
            joint=Counter((x[0],y[0]) for x,y in seq)
            E=Delta=0
            for (a,f),(b,g) in product(X,Y):
                w=X[a,f]*Y[b,g]
                E+=w*f*g*P[a][b]
                Delta+=abs(n*joint[(a,f),(b,g)]-w)
            assert 2*s*(t-j)*(E+Delta)>=n*n*s*(t-2*j)
            cases+=1
    return cases

def padding(q,M,N):
    count=0
    for h in range(q+1):
        for s,t in product(range(M+1),range(N+1)):
            if s+t>h or M+N-s-t>q-h:continue
            ways=comb(q-h,M-s)*comb(q-h-M+s,N-t)
            lhs=F(ways,comb(q,M)*comb(q-M,N))
            rhs=F(perm(M,s)*perm(N,t)*perm(q-h,M+N-s-t),perm(q,M+N))
            assert lhs==rhs
            count+=1
    return count

if __name__=='__main__':
    cnt=cond=pad=0
    for q in (7,11,13,17):
        P=matrix(q)
        for M,N in ((2,3),(3,2),(2,2)):
            cnt+=sum(labels(P,M,N) for _ in range(30))
            cond+=conditional(P,M,N)
            pad+=padding(q,M,N)
    print('three-state means/variances',cnt,'prefix entropy checks',2*cnt)
    print('signed conditional fibres',cond,'exclusive padding checks',pad)
