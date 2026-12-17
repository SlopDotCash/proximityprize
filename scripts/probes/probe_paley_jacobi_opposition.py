"""Check Jacobi signed squares and arbitrary frequency difference sets."""
from cmath import exp, pi
from itertools import permutations
from random import Random
from math import sqrt


def check(p, rng):
    m = p - 1
    g = next(x for x in range(2, p) if len({pow(x,i,p) for i in range(m)}) == m)
    vals = [pow(g,i,p) for i in range(m)]
    omega = [exp(2j*pi*i/m) for i in range(m)]
    signs = [0]*p
    for i,x in enumerate(vals):
        signs[x] = (-1)**i
    f = [signs[(1-x)%p] for x in vals]
    c = [sum(f[i]*omega[(-i*j)%m] for i in range(m))/m for j in range(m)]
    cubic = [sum(signs[(u*(1-u)*(u-x))%p] for u in vals) for x in vals]
    assert max(map(abs,cubic)) <= 2*sqrt(p)
    assert abs(cubic[0])==1
    for i in range(m):
        assert abs(sum(c[j]**2*omega[(i*j)%m] for j in range(m))-cubic[i]/m)<1e-9
    for trial in range(24):
        n = 2+trial%min(3,int(sqrt(p))-1)
        sites = rng.sample(range(p),2*n)
        nu = [0]*m
        for a,r in permutations(sites[:n],2):
            for b,s in permutations(sites[n:],2):
                y = ((a-r)*(s-b)*pow((a-s)*(r-b),-1,p))%p
                nu[vals.index(y)] += 1/(n*(n-1))**2
        V = [sum(nu[i]*omega[(i*j)%m] for i in range(m)) for j in range(m)]
        b = [c[j]*V[j] for j in range(m)]
        B = set(rng.sample(range(m),rng.randint(1,m)))
        w = [sum((u-j)%m in B for u in B)/len(B) for j in range(m)]
        K = [abs(sum(omega[(i*j)%m] for j in B))**2/(m*len(B)) for i in range(m)]
        assert abs(sum(K)-1)<1e-9
        assert abs(K[0]-len(B)/m)<1e-9
        assert abs(sum(w[i]*b[i] for i in range(m))) <= 1+1e-9
        assert abs(sum(w[i]*b[i]**2 for i in range(m))) <= 2*sqrt(p)/m+1e-9
        mass = sum(nu[i]*nu[j]*K[(i-j)%m] for i in range(m) for j in range(m))
        energy = sum(w[i]*abs(b[i])**2 for i in range(m))
        assert abs(energy-(p*mass-1-w[m//2]*abs(V[m//2])**2)/m)<1e-9
        for sign in (-1,1):
            total = sum(w[i]*max(0,sign*b[i].real) for i in range(m))
            assert total >= sqrt(p)*mass/4-1-1/(2*sqrt(p))-1e-9
    return 24


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    rng = Random(1214)
    primes = [p for p in range(11,151) if all(p%d for d in range(2,int(sqrt(p))+1))]
    print(len(primes),'primes,',sum(p-1 for p in primes),'cubics,',
          sum(check(p,rng) for p in primes),'weighted rectangle tests')
