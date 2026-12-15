"""Exact checks on three F17 markings. The production inequalities use large characteristic."""
from math import prod

p = 17
grid = set(range(1, p))
examples = [
    ("complete", (2,3,6,9,4,13,1,8), ({5,14},{7,15},{11,12},{10,16})),
    ("missing", (5,13,11,3,7,1), ({10,15},{2,4},{6,8,16},{9,12,14})),
    ("triple", (16,5,15,9,1), ({4,6,13},{8,12},{2,11,14},{3,7,10})),
]


def loc(roots, x):
    return prod(x-s for s in roots) % p


def div(a,b):
    return a*pow(b,-1,p) % p


def diff(roots, x):
    return sum(loc(roots-{s},x) for s in roots) % p


def test(shape, marks, private):
    u,v,w,y = private
    if shape == 'complete':
        a,b,c,d,e,f,z,t = marks
        zeros,poles,unit = u|{b},v|{d},w|{f}
        nr,dr,k = {b,c},{a,d},{c,z,t,d,f}
    elif shape == 'missing':
        a,b,c,d,e,z = marks
        zeros,poles,unit = u|{b},v|{d},w
        nr,dr,k = {b,c},{a,d},{c,z,d}
    else:
        c,d,e,t,z = marks
        zeros,poles,unit = u,v|{d},w
        nr,dr,k = {c},{d},{c,t,z,d}
    scale = div(loc(dr,e),loc(nr,e))
    alpha, = {div(loc(poles,x),loc(zeros,x)) for x in unit}
    delta = int(shape=='complete')
    beta = int(shape!='triple')
    r = len(nr)
    j = {'complete':3,'missing':5,'triple':1}[shape]
    m = 2**28-1
    floor = (m-delta+beta-len(k)-r-2*j+1)//2-3*r-2*beta
    pair = 2*(m-delta)-floor
    assert pair == {'complete':402653195,'missing':402653197,'triple':402653189}[shape]
    if shape!='missing':
        triple = 2*(m+1-beta)+3*r-5
        assert triple == (536870911 if beta else 536870910)
        if beta:
            assert 4*triple//3 == 715827881
    ps,qs = (w|{a}, y|{b}) if beta else (w,y)
    zs = {d,f} if delta else {d}
    def rows(x):
        return (alpha*loc(zeros,x)%p, loc(poles,x), scale*loc(nr,x)%p,loc(dr,x))
    scales = set()
    for x in grid-zs-ps-qs:
        A,B,N,D = rows(x)
        scales.add((div(D*(A-B),loc(zs|ps,x)),div(D*A-N*B,loc(zs|qs,x))))
    (s,h), = scales
    constants = set()
    for x in grid:
        A,B,N,D = rows(x)
        P,Q = s*loc(ps,x)%p,h*loc(qs,x)%p
        quartic = P*Q*(P-Q)*(N*P-D*Q)%p
        if x not in k:
            assert quartic == 0
        else:
            J0 = loc({a,b,e} if beta else {e},x)
            if shape=='missing':
                J0 *= div(N-D,x-e)**2
            if J0%p:
                constants.add(div(quartic,J0*loc(grid-k,x)))
            else:
                assert quartic==0
        J = (scale*diff(nr,x)*D-N*diff(dr,x))%p
        W = (alpha*diff(zeros,x)*B-A*diff(poles,x))%p
        if x in w|y:
            R = div(N,D)
            Rp,Fp = div(J,D*D),div(W,B*B)
            if x in w:
                Hp = div(s*diff(ps,x),Q)
                lam = div(R*Fp-Rp,R*Fp)
                assert ((1-lam)*Hp*R*(1-R)-Rp)%p==0
            else:
                Ip = div(h*diff(qs,x),P)
                lam = div(Fp,Fp-Rp)
                assert ((1-lam)*Ip*(1-R)-Rp)%p==0
        if shape=='missing':
            continue
        if not beta:
            W = ((scale*diff(nr,x)*P+N*s*diff(ps,x))*D*Q -
                 N*P*(diff(dr,x)*Q+D*h*diff(qs,x)))%p
            A,B = N*P%p,D*Q%p
        E = (D*N*(N-D)*W-J*(D*A*A+2*(N-D)*A*B-N*B*B))%p
        if x in ({b,d,f} if beta else {c,d,e}):
            assert E==0
        if x in u|v|w|y:
            idx, = [i for i,group in enumerate((u,v,w,y) if beta else (w,y,u,v)) if x in group]
            testval = [D*(D-N)*W-J*B*B,-N*(N-D)*W+J*A*A,
                       D*N*W-J*B*B,D*D*W-3*J*B*B][idx]
            assert (E==0)==(testval%p==0)
    assert len(constants)==1 and 0 not in constants
    print(shape, pair, 'ok')


if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for example in examples:
        test(*example)
