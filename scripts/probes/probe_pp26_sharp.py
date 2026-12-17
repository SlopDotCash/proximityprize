"""Exact multigraded terminal-rank certificate for pp26-sharp.md.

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
A = 474079600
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
        assert direct == signed_prefix(W,V,c,w,q,d,J,H,cutoff,X,gamma=GAMMA)
        ends.append(direct)
    assert ends[0]>0>ends[1]
    print("direct width tests",checks,"production prefix endpoints",*map(str,ends),flush=True)


# Fixed source supports and parameter choices for this certificate.
PRIMARY = (2369,2329,4154,401,11328)
STAGES = [prior.stages[0], ((5391,5271,9550,886,26074), prior.stages[1][1]), prior.stages[2]]
LIMITS = [(143,80,13), *prior.limits[1:]]


ORIGINAL_UNIFORM=prior.st.uniform

def optimized_uniform(board,cell,a,saving=0,*,slope=(5,7)):
    if not saving:
        return ORIGINAL_UNIFORM(board,cell,a,saving,slope=slope)
    m,W,V,c,C=board;d,w,q=cell;gamma=a-D+4-saving
    if cell==(18,12,2):
        W=976000
    assert 0<4*c<=W and 0<V<=C and max(W,V)<prior.K-2600
    b,h=max([(b,h) for b,h in [(2,3),(11,16),(9,13),(16,23),(7,10),(12,17),(5,7),(18,25),(8,11),(3,4)]
             if b*D<=h*gamma],key=lambda pair:F(*pair))
    assert 0<b*D<=h*gamma<h*D
    j=prior.gr.step;grade=max(d,5*((w+3)//4))
    for dm in [0,-1000,1000,-2000,2000,-3000,3000]:
        mm=m+dm;spec=(mm,W,V,c,C)
        assert 0<mm and mm*a+W+gamma<BUDGET
        box=[(0,V),(0,W),(0,W),(0,W),(0,c),(1,min(V//d,W//w,c//q))]
        cuts=[prior.gr.total+d*j-V,prior.gr.weight+w*j-W,prior.gr.r+q*j-c,
              prior.gr.total+4*prior.gr.length+grade*j-C,
              h*prior.gr.total+(h*d+b)*j-h*(mm*a+W+gamma-1)//D]
        margin=prior.qt.sq.surplus(spec,a)-gamma*prior.gr.tc.count(box,cuts,k=100003)
        if margin>0:
            print('uniform trace',cell,'saving',saving,'mark',mm,'slope',(b,h),
                  'floor',margin//(mm*prior.qt.sq.data(spec)[0]),flush=True)
            return margin
    raise AssertionError(('trace failure',cell,saving))


def ordinary(board,cells,a):
    if board != STAGES[2][0]:
        return prior.tq.ordinary(board,cells,a)
    scores=[]
    for cell in cells:
        d,w,q=cell
        W,c=(980000 if w==11 else (0,977000,977000,972000)[q]),(0,180000,164000,142500)[q]
        m=998500 if q==3 else 1000000
        C=4800000 if q==3 else 4822000
        spec=(m,W,prior.v,c,C)
        # This is the same exact uniform comparison, with its established 3/4 slope.
        if cell==(26,12,2):
            spec=(1001000,980000,prior.v,167000,4822000)
            mm,ww,vv,cc,hh=spec
            b,h=13,17;gamma=a-D+4;step=prior.gr.step
            assert b*D<=h*gamma and 4*cc<=ww
            box=[(0,vv),(0,ww),(0,ww),(0,ww),(0,cc),(1,min(vv//d,ww//w,cc//q))]
            cuts=[prior.gr.total+d*step-vv,prior.gr.weight+w*step-ww,
                  prior.gr.r+q*step-cc,
                  prior.gr.total+4*prior.gr.length+max(d,5*((w+3)//4))*step-hh,
                  h*prior.gr.total+(h*d+b)*step-h*(mm*a+ww+gamma-1)//D]
            margin=prior.qt.sq.surplus(spec,a)-gamma*prior.gr.tc.count(box,cuts,k=100003)
            m=mm
            assert margin>0
        else:
            margin=prior.st.uniform(spec,cell,a)
        scores.append((margin//(m*prior.qt.sq.data(spec)[0]),cell))
    return {'weakest':min(scores)}


def grade_refund(W,V,c,J,w,q,H,mu,cutright,right,gamma):
    j,i,k,t,r,y=(prior.gr.tc.LinearForm(e+(0,)) for e in prior.gr.tc.I)
    x=i+k+t+r;wt=i+2*k+3*t+4*r
    f0=(cutright+W+gamma-1)//D
    h=(right+D-1)//D
    f=f0-h*j
    box=[(1,J),(0,W),(0,W),(0,W),(0,c),(1,V)]
    cuts=[wt+w*j-W,r+q*j-c,y-f+H-mu*j-4*x,y-f+x-1]
    return gamma*prior.gr.tc.count(box,cuts,k=100003)


def graded_interval(key,spec,interval,J,gamma):
    lo,hi,W,c,_=spec;w,q=key
    left,right,b,r3,I=interval
    assert not r3
    m,V,H=prior.m,prior.vv,57000000
    capW,capC=W-J*w,c-J*q
    dc=min(hi,(right-gamma)//D)
    z,p,u=prior.Z(W,V,c,H);scale=m*z
    sources=[prior.R(m+I-b*g,W,V,c,H) for g in range(hi+w+1)]
    global_cache={}
    def global_lower(mu):
        if mu in global_cache:return global_cache[mu]
        cutright=(m+I)*A-b*(right-w)
        refund=grade_refund(W,V,c,J,w,q,H,mu,cutright,right,gamma)
        vals=[]
        for X in (left,right):
            cut=(m+I)*A-b*(X-w);top=cut+W-J*X
            assert top>=D*capW and 0<cut+W+gamma<BUDGET
            loss=prior.width_loss((m,W,V,c,H),w,q,X,gamma,cut,J)
            tz,tp,_=prior.Z(capW,top//D,capC,H-J*mu)
            vals.append(cut*z-D*p+u-loss+refund-top*tz+D*tp)
        global_cache[mu]=min(vals)
        return min(vals)
    blocks=[]
    def visit(lower,upper):
        free=global_lower(lower)
        dc1=min(dc,upper)
        local,g=min((prior.R(m+I-b*g-J*g,capW,V-J*dc1,capC,H-J*upper)-sources[g],g)
                    for g in range(hi+w+1))
        floor=(free+N*local)//scale
        if floor>0:
            blocks.append((lower,upper,floor,g));return
        assert lower<upper,('grade failure',key,left,right,lower,floor,g)
        middle=(lower+upper)//2
        visit(lower,middle);visit(middle+1,upper)
    visit(max(lo,5*((w+3)//4)),hi+4*w)
    print('grade blocks',key,left,right,blocks,flush=True)
    return min(row[2] for row in blocks)


def stopped_partition(key,spec,interval,gamma):
    lo,hi,W,c,_=spec;w,q=key;left,right,b,r3,I=interval
    assert not r3
    m,V=prior.m,prior.vv;z,p,u=prior.Z(W,V,c,0);scale=m*z
    blocks=[]
    def visit(l,r,depth=0):
        assert l<r and depth<=12
        dc=min(hi,(r-gamma)//D)
        for J in [180000,179000,181000,178000,182000,177000,183000,176000,184000]:
            assert J<=min(V//hi,W//w,c//q)
            capW,capC=W-J*w,c-J*q
            local,g=min((prior.R(m+I-b*g-J*g,capW,V-J*dc,capC,0)-prior.R(m+I-b*g,W,V,c,0),g)
                        for g in range(hi+w+1))
            vals=[]
            for X in (l,r):
                cut=(m+I)*A-b*(X-w);top=cut+W-J*X
                assert top>=D*capW and 0<cut+W+gamma<BUDGET
                loss=prior.width_loss((m,W,V,c,0),w,q,X,gamma,cut,J)
                tz,tp,_=prior.Z(capW,top//D,capC,0)
                vals.append((cut*z-D*p+u-loss-top*tz+D*tp+N*local)//scale)
            if min(vals)>0:
                blocks.append((l,r,J,min(vals),g));return
        mid=(l+r)//2
        assert l<mid<r
        visit(l,mid,depth+1);visit(mid,r,depth+1)
    visit(left,right)
    print('stopping partition',key,blocks,flush=True)
    return min(row[3] for row in blocks)


def check_job(key,spec,intervals,*,m=prior.m,vv=prior.vv,gam=None,extra=0):
    gamma=GAMMA if gam is None else gam
    w,q=key;lo,hi,W,c,J=spec
    assert lo<=hi and 0<J<=min(vv//hi,W//w,c//q)
    z,p,u=prior.Z(W,vv,c,0);scale=m*z
    shifted=[(left+A-A_OLD,right+A-A_OLD,b,r3,I) for left,right,b,r3,I in intervals]
    def tail(X):
        return (m*A*z-D*p+u-N*prior.R(m,W,vv,c,0)-prior.width_loss((m,W,vv,c,0),w,q,X,gamma,m*A))//scale
    right=shifted[-1][1]
    while tail(right)<=50:
        right+=1000000
    last=shifted[-1];shifted[-1]=(last[0],right,*last[2:])
    full=tail(right)
    floors=[];start=lo*D+gamma+extra
    for idx,(left,right,b,r3,I) in enumerate(shifted):
        assert left==start and right>left and 0<=r3<=b
        assert r3==0 or key==(12,3)
        start=right
        stop=184000 if key==(13,1) and idx==0 and m==prior.m else J
        assert 0<stop<=min(vv//hi,W//w,c//q)
        capW,capC=W-stop*w,c-stop*q
        dc=min(hi,(right-gamma)//D)
        assert lo<=dc<=hi
        local,g=min((prior.R(m+I-b*g+r3*(g>=15)-stop*g,capW,vv-stop*dc,capC,0)
                     -prior.R(m+I-b*g+r3*(g>=15),W,vv,c,0),g) for g in range(hi+w+1))
        vals=[]
        H=10000 if key==(13,1) and idx==0 and m==prior.m else 0
        for X in (left,right):
            cut=(m+I)*A-b*(X-w)+r3*(2*D-A-8);top=cut+W-stop*X
            assert top>=D*capW and 0<cut+W+gamma<BUDGET
            loss=prior.width_loss((m,W,vv,c,0),w,q,X,gamma,cut,stop)
            refund=signed_prefix(W,vv,c,w,q,lo,stop,H,cut,X,gamma)
            tz,tp,_=prior.Z(capW,top//D,capC,0)
            vals.append((cut*z-D*p+u-loss+refund-top*tz+D*tp+N*local)//scale)
        score=min(vals)
        print('interval',key,idx,stop,g,vals,flush=True)
        if score<=0 and key==(13,2) and m==prior.m:
            score=graded_interval(key,spec,(left,right,b,r3,I),stop,gamma)
        if score<=0 and key==(13,1) and m==prior.m:
            score=stopped_partition(key,spec,(left,right,b,r3,I),gamma)
        assert score>0,('interval failure',key,idx,score)
        floors.append(score)
    print('group',key,'tail start',start,'full',full,'stopped',min(floors),flush=True)
    return min(floors)


def initial_stages():
    final = prior.m,12200000,prior.vv,2160000,5*prior.vv
    cells,rep = prior.tq.initial_stages(
        A,[*prior.stages,(final,tuple(prior.special))],test=ordinary,
        final_cells=prior.special,primary=prior.PRIMARY,ell=prior.ELL,
    )
    assert rep["limits"][:3]==prior.limits
    assert len(cells)==670 and len(prior.special)==71 and len(prior.FRESH)==49
    assert prior.special<=set(cells)
    assert rep["primary"]["margin"] > 0
    assert all(row["weakest"][0]>0 for row in rep["auxiliary"])
    dm,wm,_ = map(max,zip(*cells))
    guards = prior.tq.pc.guards(prior.PRIMARY[2],prior.PRIMARY[1],prior.ELL,dm,range(wm+1))
    assert guards>0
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
                if (d,w)==(18,12):
                    cost+=prior.gr.charge(d,w,prior.v,976000)-prior.gr.charge(d,w,prior.v,974800)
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


def graded_controls():
    """Direct grade exclusions and independent finite-field Taylor matrices."""
    from math import comb
    checked=0
    for W,V,c,J in [(12,20,3,2),(17,25,4,3)]:
        w,q=3,1;gamma=7;right=4*D+13;cut=20*D
        for H,mu in product([3,25,60],[2,7,13]):
            f0=(cut+W+gamma-1)//D;step=(right+D-1)//D
            direct=0
            for j in range(1,J+1):
                f=f0-step*j
                for x,_ in tuples(W-j*w,c-j*q):
                    direct+=sum(t+4*x>H-j*mu and f+1-t<=V for t in range(x,f+1))
            assert grade_refund(W,V,c,J,w,q,H,mu,cut,right,gamma)==gamma*direct
            checked+=1
    print('direct graded refunds',checked,flush=True)

    def taylor_rank(m,W,V,c,H,prime):
        pivots={}
        for e in product(range(V+1),repeat=5):
            t=sum(e);wt=sum(i*e[i] for i in range(5));x=t-e[0]
            if t>V or wt>W or e[4]>c or t+4*x>H:
                continue
            expansion={}
            for moved in product(*(range(e[i]+1) for i in range(1,5))):
                degree=e[0]+sum(moved)
                if degree>=m:continue
                z=[e[0],0,0,0,0];coeff=1
                for i in range(1,5):
                    a=moved[i-1];z[i-1]+=e[i]-a;z[i]+=a;coeff*=comb(e[i],a)
                key=(degree,tuple(z));expansion[key]=expansion.get(key,0)+coeff
            for h in range(m):
                col={(a+h,z):v%prime for (a,z),v in expansion.items() if a+h<m and v%prime}
                while col:
                    lead=min(col)
                    if lead not in pivots:
                        inv=pow(col[lead],-1,prime)
                        pivots[lead]={k:v*inv%prime for k,v in col.items()}
                        break
                    coeff=col[lead]
                    for key,value in pivots[lead].items():
                        v=(col.get(key,0)-coeff*value)%prime
                        if v:col[key]=v
                        else:col.pop(key,None)
        return len(pivots)
    ranks=0
    for W,V,c,H in [(4,3,1,8),(5,3,1,11),(6,4,1,13)]:
        for m in [2,4,6]:
            expected=prior.R(m,W,V,c,H)
            for prime in [101,1009,BLS]:
                assert taylor_rank(m,W,V,c,H,prime)==expected,(m,W,V,c,H,prime)
                ranks+=1
    print('independent graded Taylor matrices',ranks,flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__,allow_abbrev=False)
    parser.add_argument("--controls-only",action="store_true")
    args=parser.parse_args()
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    controls()
    graded_controls()
    if args.controls_only:
        return
    with patch.object(prior,"a",A),patch.object(prior,"gam",GAMMA),patch.object(prior,"check_job",check_job),patch.object(prior,"PRIMARY",PRIMARY),patch.object(prior,"stages",STAGES),patch.object(prior,"limits",LIMITS),patch.object(prior.st,"uniform",optimized_uniform):
        cells=initial_stages()
        maximum=population(cells)
        margins=[check_job(key,spec,prior.orders[key],extra=prior.EXTRA if key==(12,2) else 0)
                 for key,spec in prior.config.items()]
        graded=prior.graded()
        assert min(margins)==159 and graded==(9,14,65,65)
        assert maximum==(154023412224411058775681354230021077995,(22,12,2))
        assert maximum[0]<BUDGET
        print("RESULT agreements",A,"safe",N-A,"first failure floor",N-A+1,
              "gain",474080800-A,"minimum stopped",min(margins),"graded",graded,
              "population",maximum,flush=True)


if __name__=="__main__":
    main()
