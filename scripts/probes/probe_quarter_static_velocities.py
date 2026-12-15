"""Degree accounting and finite controls for the ordered-triple velocity formula."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import permutations
from math import prod

N = 2**30
for m in [2**28 - 2, 2**28 - 1, 2**28 + 1]:
    assert 5*m>N and 15*m<=4*N and N%m
    k = N-4*m
    q = (5*m-N-1)//8
    assert k+8*q<m and k+8*(q+1)>=m
    assert 24*q<N and 288*N+24*q<350*N
    print(m,q+1)


def determinant(mat):
    return sum((-1)**sum(a>b for i,a in enumerate(perm) for b in perm[i+1:]) *
               prod(r[j] for r,j in zip(mat,perm))
               for perm in permutations(range(len(mat)))) % 101


def minors(ys,rs):
    rows = [(y,1,-r*y,-r) for y,r in zip(ys,rs)]
    return [(-1)**j*determinant([r[:j]+r[j+1:] for r in rows]) for j in range(4)]


def test():
    # Use the moving frame Z over F_101. Prescribe an arbitrary tangent
    # matrix M, and a local pencil whose roots follow Z^{-1} to first order.
    p = 101
    def div(x,y):
        return x*pow(y,-1,p)%p
    for ys in permutations([2,3,5,7],3):
        rs = [div(3*y+1,2*y+9) for y in ys]
        a,b,c,d = minors(ys,rs)
        assert (a*d-b*c)%p
        for y,r in zip(ys,rs):
            assert div(a*y+b,c*y+d)==r
            for j in range(4):
                # Compute the infinitesimal transformed root equation
                # (1,-r) (I+eps*M) Z (y,1)^t = 0.
                A,B,C,D = [int(i==j) for i in range(4)]
                delta = (A-r*C)*(3*y+1)+(B-r*D)*(2*y+9)
                velocity = div((a*d-b*c)*delta,(c*y+d)**2*(3-2*r))
                assert velocity==(A*r+B-r*(C*r+D))%p
    print("288 ordered-triple derivative checks passed")


if __name__=='__main__':
    test()
