"""Production bounds and six finite controls for the moving binary quartic."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")

from math import comb,prod

P=17
H=set(range(1,P))
EXAMPLES=[
    ("complete",(2,3,6,9,4,13,1,8),({5,14},{7,15},{11,12},{10,16})),
    ("missing",(5,13,11,3,7,1),({10,15},{2,4},{6,8,16},{9,12,14})),
    ("triple",(16,5,15,9,1),({4,6,13},{8,12},{2,11,14},{3,7,10})),
]


def loc(S,x):
    return prod(x-r for r in S)%P


def div(a,b):
    return a*pow(b,-1,P)%P


def check(shape,marks,private):
    if shape=="complete":
        a,b,c,d,e,f,_,_=marks
        u,v,w,z,extra={b},{d},{a},{c},{f}
    elif shape=="missing":
        a,b,c,d,e,_=marks
        u,v,w,z,extra={b},{d},{a},{c},set()
    else:
        c,d,e,_,_=marks
        u,v,w,z,extra=set(),{d},set(),{c},set()
    m=2**28-1
    for u0,u1,g0,g1,k in [(u,v,w,z,2),(w,z,u,v,3)]:
        den,num=g0|u1,g1|u0
        D=len(den)
        J=u0|u1|extra
        K=set(marks)-J
        L=len(K)+D
        least=(m-L-2*len(J)+1)//2
        assert least=={"complete":134217721,"missing":134217723,"triple":134217724}[shape]
        terms=next(i for i in range(1,500) if (1+D)*comb(i+3,4)>=2**28)
        assert terms==(214 if D==2 else 237)
        scale=div(loc(den,e),loc(num,e))
        zeros=private[0]|u0
        poles=private[1]|u1
        alpha,={div(loc(poles,x),loc(zeros,x)) for x in private[k]|extra}
        def form(x):
            a=alpha*loc(zeros,x)
            b=loc(poles,x)
            return (a*b*(a-b)*(loc(den,x)*a-b*scale*loc(num,x)))%P
        # Both sides have degree <16. Compare at all 16 grid points.
        assert {x for x in H if form(x)}==K
        assert len({div(form(x),loc(J,x)*loc(H-K,x)) for x in K})==1
        print(shape,k,least,terms)


if __name__=="__main__":
    for example in EXAMPLES:
        check(*example)
