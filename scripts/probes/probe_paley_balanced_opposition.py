"""Verify balanced four-sign coefficients over odd prime fields."""
from cmath import exp, pi
from itertools import combinations, product
from math import prod, sqrt
from random import Random


def check(p, rng):
    m = p - 1
    g = next(x for x in range(2, p) if len({pow(x,i,p) for i in range(m)}) == m)
    vals = [pow(g,i,p) for i in range(m)]
    log = {x:i for i,x in enumerate(vals)}
    root = [exp(2j*pi*i/m) for i in range(m)]
    f = [(-1)**log[(1-x)%p] if x!=1 else 0 for x in vals]
    c = [sum(f[i]*root[(-i*j)%m] for i in range(m))/m for j in range(m)]
    counts = [0,0]

    def orient(a,r,b,s):
        x=(a-b)*(r-s)*pow((a-s)*(r-b),-1,p)%p
        return log[(1-x)%p],log[(1-pow(x,-1,p))%p]

    for trial in range(8):
        a,r,b,s = [None]*4
        sites = rng.sample(range(p),10)
        coef = [0]*m
        numerator = [0]*m
        all_values=[]
        for bits in product(range(2),repeat=4):
            mask = prod(1-2*t for t in bits)
            a,r,b,s = [sites[2*i+t] for i,t in enumerate(bits)]
            o=orient(a,r,b,s)
            all_values.extend(o)
            all_terms=[z for x,y in combinations((a,r,sites[8]),2)
                       for u,v in combinations((b,s,sites[9]),2)
                       for z in orient(x,y,u,v)]
            for i in range(m):
                coef[i]+=mask*c[i]*2*sum(root[(i*z)%m] for z in all_terms)/(16*36)
                numerator[i]+=mask*c[i]*sum(root[(i*z)%m] for z in o)
        assert all(abs(v-z/(8*36))<1e-9 for v,z in zip(coef,numerator))
        assert abs(sum(z*z for z in numerator))<32**2*2*sqrt(p)/m+1e-8
        counts[0]+=m
        if len(set(all_values))==32:
            counts[1]+=1
            assert abs(sum(abs(z)**2 for z in numerator)-32*p/m)<=2*32**2/m+1e-8
    return counts


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    rng=Random(749)
    pairs=[check(p,rng) for p in (31,47,73,101,127,191,251,337,503,751)]
    print('coefficients, good designations:',*map(sum,zip(*pairs)))
