"""Additional stopped comparisons for trace-half.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: trace_stopped_half.py")

from fractions import Fraction as Q
from math import ceil
from types import SimpleNamespace
from unittest.mock import patch

if __package__:
    from . import trace_half as tr
else:
    import trace_half as tr

h, s, p, n, D = tr.h, tr.s, tr.p, tr.N, tr.D
A = 723235525


def ten():
    """Apply the stopped proof to the large-excess, high-grade degree-ten test."""
    sp, cell = s.TEN, (10, 9, 1, 36)
    m, W, v, c, C = sp
    J, lo, E, V, K = 179200, 965000000, 50000000, Q(1,10000), 150000000
    slope = Q(15,7)
    h.compare(sp, cell, lo+E, Q(20,9))
    h.compare(sp, (10,9,1,37), lo, slope)
    h.compare(sp, cell, lo, slope, variance=V)
    z, _, S = p.source(sp)
    T = m*z
    cost = h.loss(sp,cell,lo,slope,steps=J)
    W1, v1, c1 = W-9*J, v-10*J, c-J
    tilt = ((3,2,C-36*J),)
    assert min(v1,W1,c1)>0 and C-36*J>=3*v1
    z1,t1,_ = h.dimensions(SimpleNamespace(W=W1,v=v1,c=c1),tilt)
    last = 5*v1+1
    assert h.tc.rank(last,W1,v1,c1,tilt)[2] == last*z1-t1
    base = 10*D-9+h.gamma+lo
    H = Q(base,A)

    def terminal(e):
        cutoff = m*A-J*(base+e)+W1
        board = SimpleNamespace(v=min(v1,cutoff//D),W=W1,c=c1)
        assert board.v>=0
        count,moment,_=h.dimensions(board,tilt)
        return cutoff*count-D*moment

    F0, FE = terminal(0), terminal(E)
    lam = Q(n*(F0-FE),T*E)
    assert lam>0

    def minimum(g):
        order=m-J*g
        rank=h.tc.rank(order,W1,v1,c1,tilt)[2] if order>0 else 0
        x=max(0,min(1,h.alpha-lam*(g-H)/(2*K)))
        return Q(n*rank+S-cost-F0,T)+lam*x*(g-H)+K*((x-h.alpha)**2-V)

    value,g=min((minimum(g),g) for g in range(1+ceil(Q(m,J))))
    print("terminal ten",g,value//1)
    assert value>0


BANDS,E,HIGH,N,B = tr.BANDS,tr.E,tr.HIGH,tr.N,tr.B


def verify():
    if not __debug__:
        raise RuntimeError("enable assertions")
    gamma = A-D+4
    eta = p.gb.ci.fi.gamma(A,D) + 8
    saved = h.check_local
    skipped = []

    def local(r, part, weights):
        grade = max(48, 3*(r+sum(part))+2*r)
        if grade != 57:
            return saved(r, part, weights)
        skipped.append((r, part))
        return reserve, r, part, E

    def cap(sp, cell, *args, **kwargs):
        if cell == (21, 7, 1, 63):
            if kwargs.get("slope")==Q(9,26):
                return h.stopped("trace",cell,63,179200,20000000,Q(3,8),Q(1,10000),150000000)
        if cell == (4,12,1,12):
            assert sp == (1100,796,1483,116,5193)
            return compare((1102,*sp[1:]),cell,slope=Q(9,26))
        if cell == (10,9,1,36) and args == (965000000,Q(15,7)) and not kwargs:
            return ten()
        return compare(sp, cell, *args, **kwargs)

    compare = h.compare
    with (
        patch.object(tr,"A",A),
        patch.dict(h.specs,trace=HIGH),
        patch.multiple(h, A=A, gamma=gamma, eta=eta, alpha=Q(A,N), BANDS=BANDS,
                       GAP=5000000, MOMENT=Q(453960,10**6), check_local=local, compare=cap),
        patch.multiple(p, A=A, gamma=gamma, delta=A-D, eta=eta),
        patch.object(s, "BANDS", BANDS),
    ):
        reserve = tr.trace()
        h.compare(HIGH, (16,8,1,57), E, Q(4,3))
        h.compare(HIGH, (16,8,1,58), 457900000, Q(6,5))
        H = s.retained()
        print("trace cases", skipped)
        assert all(r==6 and sum(part)==9 for r, part in skipped)
        assert len(skipped)==5
        ordinary = p.population(H)
        assert ordinary < B
        h.ordinary(Q(9,26))
        s.degree_ten()
        p.hh.local()
        h.quadratic()
        h.stopped("linear", (17,8,1,51),55,204800,140000000,Q(3,5),Q(1,20000),126000000)
        h.stopped("adaptive", (15,8,2,45),49,15360,150000000,Q(5,8),Q(1,20000),55000000)
        h.stopped("linear", (11,9,1,33),44,179200,505000000,Q(9,7),Q(13,100000),85000000)
        print("safe, population", N-A, ordinary)


if __name__ == "__main__":
    verify()
