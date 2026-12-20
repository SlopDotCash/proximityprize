"""Exact interpolation ranks for two split-pencil tests."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from math import prod


def rank(rows,p):
    r=0
    for col in range(len(rows[0])):
        pivot=next((j for j in range(r,len(rows)) if rows[j][col]%p),None)
        if pivot is None:
            continue
        rows[pivot],rows[r]=rows[r],rows[pivot]
        for j in range(r+1,len(rows)):
            u=rows[j][col]*pow(rows[r][col],-1,p)%p
            rows[j]=[(a-u*b)%p for a,b in zip(rows[j],rows[r])]
        r+=1
    return r


def check(p,n,A,B,C):
    w=next(pow(i,(p-1)//n,p) for i in range(2,100) if pow(i,(p-1)//2,p)==p-1)
    assert pow(w,n//2,p)==p-1
    A,B,C=({pow(w,i,p) for i in T} for T in (A,B,C))
    assert len(A|B|C)==3*len(A)
    def loc(S,x):
        return prod(x-y for y in S)%p
    c,={loc(A,x)*pow(loc(B,x),-1,p)%p for x in C}
    points=[]
    for x in A:
        points.append((x,x*loc(A-{x},x)*pow(c*loc(B,x),-1,p)%p,1,0))
    for x in B:
        points.append((x,c*x*loc(B-{x},x)*pow(loc(A,x),-1,p)%p,0,1))
    for q in range(2*len(A)//3+1):
        rows=[[a*pow(x,i,p)%p for a in (v,-b,-d) for i in range(q+1)] for x,v,b,d in points]
        r=rank(rows,p)
        print(n,q,r,min(2*len(A),3*(q+1)))
        assert r==min(2*len(A),3*(q+1))


if __name__=='__main__':
    check(2**30*(2**128+192)+1,16,[0,1,8],[2,9,10],[3,5,7])
    check(97,32,[3,4,17,19,21,24,25],[2,11,14,22,23,28,31],[0,5,6,12,18,27,30])
    # Both full triangle pencils of the missing-edge and triple controls.
    def exps(T):
        return [i for i in range(16) if pow(3,i,17) in T]
    for A,B,C in [
        ({10,15,13},{2,4,3},{6,8,16}),
        ({10,15,5},{2,4,11},{9,12,14}),
        ({4,6,13},{8,12,5},{2,11,14}),
        ({4,6,13},{8,12,16},{3,7,10}),
    ]:
        check(17,16,exps(A),exps(B),exps(C))
