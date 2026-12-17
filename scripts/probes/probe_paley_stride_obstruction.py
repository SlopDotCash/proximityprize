"""Finite controls for the correlated-stride no-go model. No third-party modules."""
from math import gcd
from random import Random

rng=Random(20261217)

def run(p,M,N,H):
    m=p-1
    units=[i for i in range(m) if gcd(i,m)==1]
    avoid={a%m for a in range(-2*N*N,2*N*N+1)}
    B={}
    plants=set()
    bydiff={}
    for g in units:
        for attempt in range(50000):
            rows=rng.sample(range(N,m),M)
            delta=[(a-b)%m for a in rows for b in rows if a!=b]
            if len(set(delta))!=M*(M-1):
                continue
            if any(k*d%m in avoid for d in delta for k in range(1,H+1)):
                continue
            B[g]=[a*g%m for a in rows]
            break
        assert g in B
        for x in B[g]:
            for y in B[g]:
                if x==y:
                    continue
                assert all((k*(x-y)-g*t)%m for k in range(1,H+1) for t in range(-2*N*N,2*N*N+1))
                for t in range(N):
                    a,b=(x-t*g)%m,(y-t*g)%m
                    assert a and b
                    plants.add((a,b))
                    bydiff.setdefault((a-b)%m,set()).add(b)
    assert all((y,x) in plants for x,y in plants)
    def F(x,y,z):
        if x==z or y==z:
            return 0
        a,b=sorted(((x-z)%m,(y-z)%m))
        if (a,b) in plants or a==b:
            return 1
        return 1-2*((17*a*b+5*a+3*b)%7%2)
    tested=0
    strides=[a for a in range(1,N//(4*H)+1) if gcd(a,m)==1]
    for g,rows in B.items():
        for a in strides:
            for b in strides:
                hits=set()
                for x in rows:
                    for y in rows:
                        if x==y:
                            continue
                        assert all(F(x,y,t*g%m)==1 for t in range(N))
                        for t in range(N//4,3*N//4):
                            u,v=(x-t*g)%m,(y-t*g)%m
                            hits.add((u,v))
                            assert all(F(u,v,s*g*j%m)==1 for s in (a,b) for j in range(1-H,H))
                            assert all(F(x,y,g*(t+a*i+b*j)%m)==1 for i in range(H) for j in range(H))
                assert len(hits)==M*(M-1)*(N//2)
                tested+=1
    # Exact incidences for one fixed difference, including nonunits and wrapping.
    diff=max(bydiff,key=lambda d:len(bydiff[d]))
    hits=bydiff[diff]
    direct=sum(1 for u in range(m) if (H==1 or (H-1)*u%m) for v in hits if (v+u)%m in hits)
    assert direct==len(hits)*(len(hits)-1)
    # Expose incompatibility with a single product of signs.
    assert any(F(x,y,0)*F(y,z,0)*F(z,x,0)==-1 for x,y,z in (rng.sample(range(1,m),3) for _ in range(100)))
    print(f'p={p}, |generators|={len(B)}, M={M}, N={N}, H={H}, planted keys={len(plants)}, stride tests={tested}, max fixed-difference support={len(hits)}')

run(1019,3,8,2)
run(5003,3,12,2)
