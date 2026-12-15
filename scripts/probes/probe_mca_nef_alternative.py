"""Check the second-prime MCA nef alternative at 314030000 errors."""

import argparse
from collections import Counter
from math import comb, isqrt

from probe_mca_moving_center import center_cap
from probe_mca_uncovered import N, P, auxiliary, conditioned, determinant, union, up

E = 314030000
T, D, K = N - E, N // 2 - 1, 150000
C = T - 1 - E // K
ALPHA = 1900
R, COMPANION, EXTRA = 285, 470, 245


def columns(weight, plane):
    v = (weight-1)//D
    assert plane >= v >= 0
    return ((plane+1)*((v+1)*weight-comb(v+1,2)*D)
            - comb(v+1,2)*weight + v*(v+1)*(2*v+1)*D//6)


def rows(r, plane):
    assert plane >= r >= 0
    return (plane+1)*comb(r+1,2)-comb(r+1,3)


def quotient(b, stats):
    best_m = best_w = 0
    for x in range(b*D,b*T,N//2):
        z = min(x+N//2-1,b*T-1)
        stats["weight intervals"] += 1
        k = max(isqrt(((x+z-b*D)*(b-1))//N),1)
        assert 1 <= k <= b
        m = P
        ratio = 1000
        for r in (472,1050):
            Z = r*T
            v = (Z-1)//D
            assert v >= r >= b and v+b <= ALPHA
            A = (v+1)*Z-comb(v+1,2)*D-N*comb(r+1,2)
            assert A > 0
            for u in (v,135000):
                assert v <= u <= 135000
                a = r-k
                base = rows(a,u)
                step = base-rows(a-1,u)
                assert step > 0
                scaled_slack = []
                lower_ratios = []
                for W in (x,z):
                    need = columns(Z,u)-N*rows(r,u)-columns(Z-W,u)+N*base+step*k*N
                    moment = (2*W-b*D)*(b-1)+k*(k+1)*N
                    scaled_slack.append(need*2*k-step*moment)
                    lower_ratios.append(need*1000//(step*W))
                m = min(m,(-min(scaled_slack))//(A*2*k))
                ratio = max(ratio,min(lower_ratios))
        if m >= b:
            stats["surviving intervals"] += 1
            best_w = max(best_w,z)
            best_m = max(best_m,m)
            if b >= 50:
                assert ratio >= 1400
    return best_w, best_m


def graph(b,w,f=0):
    """The majorants are affine in plane degree after fixing b and the weight cap."""
    assert b*D <= w < b*T
    if b <= 15:
        return [(3*b*(2*w-b*D)+N-3*(w-T)**2//T, up(b*(w-T)**2,T))]
    l,a,y = (10,14,98) if b>118 else (11,15,400)
    out = []
    for k in (1,2):
        c,Y,t0,q = a+1-k,y+1-k,l*T+k-1-(k-1)*D,l-k
        assert Y>c>q>0 and t0>=c*D and Y*D>=q*N and b*D>T
        ratio = 1400 if b>=50 else 1000
        H = max(2*c*W+2*b*(t0-c*D)+q*T+N-t0
                - q*((1000+ratio)*W)//1000 for W in (b*D,w))
        z = Y-q
        u = min(z*w,max(z*b*D,T*(z+(Y-c)*b)))
        F = up(T*(2*b*(Y-c)*u+b*b*((2*c-Y)*D-t0)*z)-(u-T*z)**2,T*z)
        if f:
            # Clipping at lambda = L/1000. The deficit is at most R/1000 in total.
            assert b>250 and f in (555,571)
            L = f*(b-1)
            h = 700*b
            assert h > L+1000
            R0 = max(up(10**6*(2*W-b*D)*(b-1)+h*h*N-(2*h-1000)*1400*W,
                        4*(h-L-1000)) for W in (b*D,w))
            assert 0 <= R0 <= L*N
            H = max(2*c*W+2*b*(t0-c*D)+N-t0
                    -q*(1400*W+L*N-R0)//1000 for W in (b*D,w))
            credit = L*1400*b*D-(L+1000)*R0
            F = 2*b*(Y-c)*w+b*b*((2*c-Y)*D-t0)-z*credit//10**6
        if b>118:
            H += 10*T+1
            F += b*b*(10*T+1)+28*b*(w-b*D)
        out.append((H,F))
    return out


def thresholds(L):
    """Use the earlier multi-level miss estimate with directly rechecked boards."""
    if not L:
        return []
    out = []
    for pct in (10,15,*range(18,29)):
        q = L*pct//100

        def score(r, u, q=q):
            w = r*T+u*(L-q)
            v = (w-1)//D
            gap = (v+1)*w-D*comb(v+1,2)-(N-L)*comb(r+1,2)-L*comb(r+u+1,2)
            bill = (w*comb(v+1,2)-v*(v+1)*(2*v+1)*D//6
                    -(N-L)*comb(r+1,3)-L*comb(r+u+1,3))
            s = max(v,r+u,bill//gap) if gap>0 and v>=r+u else 10**12
            return s,v,r,u

        def best(r, q=q, score=score):
            den = L*(T-L+q)
            num = r*((L-q)*(N-L)-den)
            u = max(1,(2*num+den)//(2*den))
            return min(score(r,i) for i in range(max(u-2,1),u+3))

        s,v,r,u = min((best(r) for r in range(10,275,4)),key=lambda row:row[0]+245*row[1])
        if s<130000:
            assert 0<q<L and v>=r+u and auxiliary(T,D,L,q,r,u)==(s,v)
            out.append((q,s,v))
    return out


def band(j,O,L,caps,stats):
    h = min(j,40)
    s,v = conditioned(T,D,C,h,R,1)
    S,B = conditioned(T,D,C,h,COMPANION,2)
    ss,vv = conditioned(T,D,C,h,EXTRA,1)
    assert s>=S>=B>=v>=vv and ALPHA>=max(25,B+v)
    assert P>max(2*R*T*max(v,S),2*v*S,S*S)
    J = min(j*(E+1),N+(j-1)*O)
    aux = thresholds(L)
    stats["auxiliary"] += len(aux)
    if j<3:
        flat = list(determinant(T,D,C,j,S,24 if j==0 else 1))
    else:
        den = j*(j-1)
        g = max(N-O-E-D-((N-O)*i*(i+1)-2*i*j*C+den*D)//den for i in range(1,j))
        assert g>0
    f = 571 if j<3 else 555
    if j<3:
        gap = 1000*D//f-E-D
        assert 0<gap<=D
    else:
        assert 1000*D//f+C>N+D
        assert f*N-1000*D < 205*289000*1000
        orig, vcenter = conditioned(T,D,0,0,520,1)
        center = center_cap(T,D,0,0,520,1,O,289000,orig)
        assert vcenter <= ALPHA and center <= 135000
        stats["center"] += 1

    fees = [0,K]
    for b in range(2,v+1):
        w0,m0 = caps[b]
        m0 = min(m0,S)
        w1 = EXTRA*T-h*D-1
        fee = max(135000*b,1100*b+max(0,10*b+24-ALPHA)*m0)
        cases = []
        if m0>=b and b<=vv:
            cases.append((min(w0,w1),False))
        if m0>=b and w0>w1:
            cases.append((w0,True))
        for w,proper in cases:
            def price(lo,hi,a,z,d):
                # Affine charge, optionally capped by an extra proper resultant.
                assert b<=lo<=hi<=m0 and d>0
                if not proper:
                    return up(a*(hi if a>=0 else lo)+z,d)
                assert ALPHA>vv
                clip = [lo,hi]
                if a>0:
                    p = (ss*b*d-z)//(a+d*(ALPHA-vv))
                    if lo<=p<hi:
                        clip.extend((p,p+1))
                return max(min(up(a*p+z,d),ss*b-(ALPHA-vv)*p) for p in clip)

            options = [(m0,graph(b,w,f if b>250 else 0))]
            if b>250:
                if j<3:
                    for H,F in graph(b,w):
                        fee=max(fee,price(b,m0,H+(2*b-ALPHA)*gap,F,gap))
                        stats["pencil"] += 1
                else:
                    options.append((min(m0,max(206*b,center)),graph(b,w)))
            for m,lines in options:
                for H,F in lines:
                    if j<3:
                        for ml,mh,ga,Bc,Cc,u in flat:
                            if ml>m or mh<b:
                                continue
                            rebate = 2*ga if b>15 and u*D>=ga else 0
                            slope = (Bc-rebate)*b+Cc+u*H-ALPHA*ga
                            fee = max(fee,price(max(b,ml),min(m,mh),slope,u*F,ga))
                            stats["determinant"] += 1
                    else:
                        breaks = sorted({b,m+1}|{s2+1 for _,s2,b2 in aux if b<=s2<m and b<=b2})
                        for low,hi in zip(breaks,breaks[1:]):
                            last = val = plane = 0
                            for q,s2,b2 in aux:
                                if b<=b2 and low<=s2:
                                    continue
                                assert q>last
                                val += (q-last)*b2
                                plane += (q-last)*s2
                                last = q
                            den = min(D,g+last)
                            slope = H+val+((4 if b<=15 else 2)*b-ALPHA)*den
                            fee = max(fee,price(low,hi-1,slope,F+plane*b,den))
                            stats["transverse"] += 1
        fees.append(fee)
    dp = [0]
    for i in range(1,v+1):
        dp.append(max(dp[i-b]+fees[b] for b in range(1,i+1)))
    bill,used = max((cost+J+(s-S)*(B-i)+ALPHA*S,i) for i,cost in enumerate(dp))
    assert bill<=2*N,(j,O,L,bill)
    return bill,j,O,L,used,s,S,v,B


def replay():
    assert P//2**128==2*N and C>D and 3*C>N+2*D and 6*(T-D)>=N and C*C>N*D
    for l,a,y,q in ((10,14,1100,2),(17,24,97,5),(11,15,400,2)):
        assert a==(l*T-1)//D==(l*T+q-1)//D and y>=max(a,l+q)
        cols = sum((y+1-w)*(l*T-D*w+i) for w in range(a+1) for i in range(min(w,q)+1))
        cost = sum((y+1-w)*min(l-k,min(w,q)+1-max(0,w-k))
                   for k in range(l) for w in range(k+q+1))
        assert cols>N*cost
        print("slope",l,a,y,q,cost,cols-N*cost)
    assert 118==2*24+5*14 and 98==97+1
    S0,B0 = conditioned(T,D,C,0,COMPANION,2)
    assert S0<=K
    stats,peak = Counter(),()
    caps = {b:quotient(b,stats) for b in range(2,(R*T-1)//D+1)}
    for j in range(B0+1):
        top = N-union(j,C,D)
        if top<0:
            continue
        stats["heads"] += 1
        O = top
        for pct in ((90,80,70,66,61,55,45,35,0) if j in (4,5,8) else (0,)):
            L = top*pct//100
            assert 0<=L<=O
            peak = max(peak,band(j,O,L,caps,stats))
            stats["bands"] += 1
            O = L-1
        assert O==-1
    print("unconditioned",S0,B0,dict(stats),"peak",peak,"floor",E+1)
    return peak[0]


if __name__=="__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    assert replay()<=2*N
