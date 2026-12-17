"""Exact signed degree-cap certificate for pp26-curves.md.

Run from any directory with Python 3, without -O. Uses only the standard
library and the existing fourth_order_lists exact arithmetic modules.
No files are written. This is a numerical certificate for a written proof,
not an end-to-end formal proof of list safety.
"""

import argparse
from fractions import Fraction as F
from itertools import product
from math import ceil
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent / "fourth_order_lists"))
import grade_refund_quarter as prior

A_OLD = 474080854
A = 474080800
N, K, D = prior.N, prior.K, prior.D
GAMMA = A - D + 4
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = BLS // 2**128
assert BUDGET == prior.tq.BUDGET


def signed_prefix(W, V, c, w, q, d, J, H, cutoff, X, gamma=GAMMA):
    """Affine correction from using the total cap at steps 1,...,H.

The correction may be negative. Its sign must NOT be clipped after
choosing H: that would invalidate the endpoint concavity argument.
"""
    assert 0 <= H <= J
    if not H:
        return F(0)
    assert V >= W and V - H * d >= W - H * w
    assert W - H * w >= 0 and c - H * q >= 0
    intercept = cutoff + W + gamma - 1 - D * V
    slope = D * d - X

    def block(r, dr):
        step = -w - 4 * dr
        return prior.tq.sum_positive(
            H - 1, W + 1 - 4 * r + step, step,
            lambda i, height: (intercept + slope * (i + 1)) * prior.prior.ev(height),
        )

    return F(gamma * (block(0, 0) - block(c + 1, -q)), D)


def tuples(W, c):
    for r in range(c + 1):
        for a in range((W - 4 * r) // 3 + 1):
            for j in range((W - 4 * r - 3 * a) // 2 + 1):
                for i in range(W - 4 * r - 3 * a - 2 * j + 1):
                    yield i + j + a + r, i + 2 * j + 3 * a + 4 * r


def controls():
    """Direct enumeration, including negative signed corrections."""
    checks = 0
    signs = set()
    for deg, gamma, V, W, c in [(11, 5, 30, 18, 4), (17, 3, 36, 22, 5)]:
        d, w, q, J = 4, 4, 1, 2
        for excess, cutoff, H in product(range(0, 10, 3), range(340, 681, 20), range(3)):
            X = d * deg + gamma + excess
            if min(cutoff + W + gamma - 1 - j * X - deg * (W-j*w) for j in (1,J)) < 0:
                continue
            exact = F(0)
            relaxed = F(0)
            correction = F(0)
            for j in range(1, J + 1):
                cap = V-j*d
                Lj = cutoff-j*(X-w)
                Fj = cutoff+W+gamma-1-j*X
                for x, wt in tuples(W-j*w, c-j*q):
                    assert x <= cap
                    exact += sum(max(0,Lj+gamma-deg*t+wt)-max(0,Lj-deg*t+wt)
                                 for t in range(x,cap+1))
                    relaxed += gamma * (1+F(Fj,deg)-x)
                    if j <= H:
                        correction += gamma * (F(Fj,deg)-cap)
            assert exact <= relaxed-correction
            signs.add((correction > 0)-(correction < 0))
            checks += 1
    assert signs == {-1,0,1} and checks == 411
    # The fast residue sum agrees with a literal sum over its 10,000 steps.
    W,V,c,w,q,d,J,H = 11550000,prior.vv,2050000,13,1,20,180000,10000
    ends = []
    for oldX in prior.orders[(13,1)][0][:2]:
        X = oldX+A-A_OLD
        cutoff = 13100100*A-92931*(X-w)
        direct = F(GAMMA,D)*sum(
            (cutoff+W+GAMMA-1-j*X-D*(V-j*d))*prior.pos(W-j*w,c-j*q)
            for j in range(1,H+1)
        )
        assert direct == signed_prefix(W,V,c,w,q,d,J,H,cutoff,X)
        ends.append(direct)
    assert ends[0]>0>ends[1]
    print("direct width tests",checks,"production prefix endpoints",*map(str,ends),flush=True)


def check_job(key, spec, intervals, *, m=prior.m, vv=prior.vv, gam=None, extra=0):
    """Whole intervals: affine global bounds and exact local rank differences."""
    gamma = GAMMA if gam is None else gam
    w,q = key
    lo,hi,W,c,J = spec
    assert lo<=hi and 0<J<=min(vv//hi,W//w,c//q)
    capW,capC = W-J*w,c-J*q
    assert min(capW,capC,vv-J*hi)>0
    z,p,u = prior.Z(W,vv,c,0)
    scale = m*z
    start = lo*D+gamma+extra
    floors = []
    endpoint_rows = []
    for idx,(left,right,b,r3,I) in enumerate(intervals):
        left += A-A_OLD
        right += A-A_OLD
        assert left==start and right>left and 0<=r3<=b
        assert r3==0 or key==(12,3)
        start = right
        # Only this comparison uses the new signed-prefix estimate.
        H = 10000 if key==(13,1) and idx==0 and m==prior.m else 0
        # A smaller support gives a valid lower bound on terminal local rank.
        dcap = min(hi,(right-gamma)//D)
        assert lo<=dcap<=hi
        local = []
        for g in range(hi+w+1):
            y = m+I-b*g+r3*(g>=15)
            assert 0<y<BUDGET
            source = prior.R(y,W,vv,c,0)
            terminal = prior.R(y-J*g,capW,vv-J*dcap,capC,0)
            local.append((terminal-source,g))
        worst,g = min(local)
        endpoints = []
        for X in (left,right):
            cutoff = (m+I)*A-b*(X-w)+r3*(2*D-A-8)
            top = cutoff+W-J*X
            assert 0<cutoff+W+gamma<BUDGET and top>=D*capW
            loss = prior.width_loss((m,W,vv,c,0),w,q,X,gamma,cutoff,J)
            refund = signed_prefix(W,vv,c,w,q,lo,J,H,cutoff,X,gamma)
            tz,tp,_ = prior.Z(capW,top//D,capC,0)
            free = cutoff*z-D*p+u-loss+refund-top*tz+D*tp
            endpoints.append((free+N*worst)//scale)
            if H:
                endpoint_rows.append((X,g,(free-refund+N*worst)//scale,refund//scale,endpoints[-1]))
        floor = min(endpoints)
        assert floor>0,(key,idx,floor)
        floors.append(floor)
    r = prior.R(m,W,vv,c,0)
    full = (m*A*z-D*p+u-N*r-prior.width_loss((m,W,vv,c,0),w,q,start,gamma,m*A))//scale
    assert full>0
    print("degree group",key,"range",(lo,hi),"full",full,"stopped",min(floors),"floors",floors,flush=True)
    if endpoint_rows:
        assert endpoint_rows == [(5574354449,12,-27,87,60), (5649851919,12,1048,-195,854)]
        print("signed-prefix endpoint rows",endpoint_rows,flush=True)
    return min(floors)


def initial_stages():
    final = prior.m,12200000,prior.vv,2160000,5*prior.vv
    cells,rep = prior.tq.initial_stages(
        A,[*prior.stages,(final,tuple(prior.special))],test=prior.bp.ordinary,
        final_cells=prior.special,primary=prior.PRIMARY,ell=prior.ELL,
    )
    assert rep["limits"][:3]==prior.limits
    assert len(cells)==670 and len(prior.special)==71 and len(prior.FRESH)==49
    assert prior.special<=set(cells)
    assert rep["primary"]["margin"] == 497316507397211747777
    assert all(row["weakest"][0]>0 for row in rep["auxiliary"])
    dm,wm,_ = map(max,zip(*cells))
    guards = prior.tq.pc.guards(prior.PRIMARY[2],prior.PRIMARY[1],prior.ELL,dm,range(wm+1))
    assert guards==88008
    assert prior.st.lead.A<=A
    prior.st.lead.verify()
    prior.prior.moment_checks()
    z,p,u,r = prior.tq.counts(prior.stages[0][0])
    me = prior.stages[0][0][0]
    assert me*A*z-D*p+u-N*r>4*me*z
    print("primary",rep["primary"]["margin"],"auxiliary",[r["weakest"] for r in rep["auxiliary"]],"guards",guards,flush=True)
    return cells


def population(cells):
    rows=[]
    for d,w,q in cells:
        cell=d,w,q
        outside=prior.qt.prior(d,w,prior.limits,prior.stages,A,last=q,ell=prior.ELL,primary=prior.PRIMARY)
        if cell not in prior.special:
            cost=prior.tq.partition(d,w,q)
        elif cell in prior.prior.LINEAR:
            cost=(prior.prior.linear(d,w)-prior.gr.charge(d,w,prior.tq.EARLY[2],prior.tq.EARLY[1])
                  +prior.gr.charge(d,w,prior.stages[0][0][2],prior.stages[0][0][1]))
        else:
            if cell in prior.FRESH:
                W=prior.config[w,q][2]
                if cell==(24,12,2):
                    W=max(W,prior.QW)
                cost=prior.gr.charge(d,w,prior.vv,W)+(d-3 if (w,q)==(12,3) else 0)
            elif cell in prior.trace:
                cost=prior.adjusted(d,w)
            else:
                assert cell in prior.prior.LEADING
                cost=prior.st.lead.charge(d)
            if q>=2:
                cost=max(cost,prior.st.split(d,w,q))
        total=ceil(outside+cost)
        assert 0<=total<BUDGET,(cell,total)
        rows.append((total,cell))
    worst=max(rows)
    print("population",len(rows),"maximum",worst,"reserve",BUDGET-worst[0],flush=True)
    return worst


def main():
    parser=argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument("--controls-only",action="store_true")
    args=parser.parse_args()
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    controls()
    if args.controls_only:
        return
    with patch.object(prior,"a",A),patch.object(prior,"gam",GAMMA),patch.object(prior,"check_job",check_job):
        cells=initial_stages()
        maximum=population(cells)
        margins=[check_job(key,spec,prior.orders[key],extra=prior.EXTRA if key==(12,2) else 0)
                 for key,spec in prior.config.items()]
        graded=prior.graded()
        assert min(margins) == 36 and graded == (582,14,65,65)
        assert maximum == (154014021922540013016564247727168429737,(22,12,2))
        print("RESULT agreements",A,"safe",N-A,"first failure floor",N-A+1,
              "gain",A_OLD-A,"minimum stopped",min(margins),"graded",graded,
              "population",maximum,flush=True)


if __name__=="__main__":
    main()
