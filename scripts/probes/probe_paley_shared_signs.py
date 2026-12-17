"""Finite exact checks of the identities behind the simultaneous shared-word estimate."""
from itertools import product
from math import gcd

def replay(m):
    # Characteristic of the original field is irrelevant to the cyclic argument.
    G=[g for g in range(m) if gcd(m,g)==1]
    H,N=2,4
    M=2
    n=0
    for signs in product((-1,1),repeat=m-1):
        f=(0,)+signs
        W=[[f[x]*f[y] for y in range(m)] for x in range(m)]
        for v in range(1,m):
            assert all(W[x][y]==W[x][v]*W[v][y] for x in range(m) for y in range(m))
        for g in G:
            def kernel(x,y,L):
                return sum(W[(x-j*g)%m][(y-j*g)%m] for j in range(L))
            mat=[[kernel(x,y,N)**2 for y in range(m)] for x in range(m)]
            total=sum(map(sum,mat))
            diag=sum(mat[x][x] for x in range(m))
            scores=[[mat[x][x]+mat[y][y]+mat[x][y]+mat[y][x] for y in range(m)] for x in range(m)]
            assert sum(map(sum,scores))==2*total+2*m*diag
            assert all(max(row)-min(row)<=2*M*N*N for row in scores)
            assert all(max(row)-min(row)<=2*M*N*N for row in zip(*scores))
            for x,y in product(range(m),repeat=2):
                W0=sum(kernel((x-s*g)%m,(y-s*g)%m,H) for s in range(N))
                assert abs(W0-H*kernel(x,y,N))<=H*(H-1)
            assert total*H*H<=2*N*N*sum(kernel(x,y,H)**2 for x,y in product(range(m),repeat=2))+8*m*m*H**4
            n+=1
    return n

print(sum(replay(m) for m in (4,6,8,10)), 'exact shared-word and generator tests passed')
