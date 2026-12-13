#!/usr/bin/env python3
"""Integer replay for simultaneous moving-center and active-factor tests at quarter rate."""
# SPDX-License-Identifier: MIT OR Apache-2.0
import argparse
from collections import Counter
from functools import lru_cache
from math import comb, isqrt

from probe_mca_uncovered import N, P, auxiliary, conditioned, determinant, union, up

ERRORS = 536020000
T, D, K = N - ERRORS, N // 4 - 1, 67500
R, COMPANION = 204, 318
V_MAX = (R*T - 1) // D
ORDER, A, Y = 7, 14, 204
OTHER, Q, B1, Y1 = 9, 3, 18, 75
MIX = Q*A + 2*B1
QUOTIENT = (422, 800)
CUTS = (174, 165, 160, 158, 157, 156, 155, 154, 153, 152)
ALPHA, RATIO = 2050, 1980


def cubic(q):
    return comb(max(0, q) + 1, 3)


def centered(C, h, r, u, O, L, H, old):
    """Optimize k by the affine surplus, recheck by the original monomial sums."""
    W = r * T - h * u * D
    v = (W - 1) // D
    assert 0 <= H <= D and v >= r >= h * u
    M = comb(r + 1, 2)
    rows = N * M - h * C * (M - comb(r - u + 1, 2)) + comb(h, 2) * D * u**2
    gap = (v + 1) * W - comb(v + 1, 2) * D - rows
    bill = comb(v + 1, 2) * W - v * (v + 1) * (2 * v + 1) * D // 6
    m, rem = divmod(h * C, N - O)
    best, choice = old, None
    for k in range(v + 1):
        step = gap - comb(k + 1, 2) * H
        if step <= 0:
            break
        saving = (N - O - rem) * cubic(r - k - u * m) + rem * cubic(r - k - u * (m + 1))
        price = (
            bill
            + comb(k + 1, 2) * W
            - comb(k + 1, 3) * D
            - k * comb(k + 1, 2) * H
            - k * (rows - O * M)
            - O * cubic(r)
            - saving
        )
        s = max(v, price // step)
        if s < best:
            best, choice = s, k
    if choice is None:
        return old
    k = choice
    columns = sum(
        (best + 1 - max(i, k)) * (W - i * D - max(k - i, 0) * H) for i in range(v + 1)
    )
    uncovered = sum((best + 1 - i) * (r - i) for i in range(r))

    def layers(q):
        return sum((best + 1 - max(i, k)) * (q - i) for i in range(q))

    # The affine surplus above merely proposes a board. For proof, interpolate
    # a quadratic majorant in the number w of core marks and check both ends.
    F = [layers(r - u * w) for w in range(h + 1)]
    assert all(
        f == (best + 1 - k) * comb(r - u * w + 1, 2) - cubic(r - u * w - k)
        for w, f in enumerate(F)
    )
    i = min(h - 2, m)
    diff = F[i + 1] - F[i]
    den = comb(h - i, 2)
    c = F[h] - F[i] - (h - i) * diff
    a = (F[i] - i * diff) * den + c * comb(i + 1, 2)
    b = diff * den - c * i
    assert den > 0 and c >= 0
    assert all(a + b * w + c * comb(w, 2) >= f * den for w, f in enumerate(F))
    for o in (L, O):
        assert (columns - o * uncovered) * den > (N - o) * a + h * C * b + comb(
            h, 2
        ) * D * c
    return best


def bands(j, C, O):
    """Partition all possible actual uncovered counts. The last band includes zero."""
    if 3 <= j <= 50:
        den = j * (j - 1)

        def covered(i, z):
            return up(2 * i * j * C - den * (D - z), i * (i + 1))

        i = max(range(1, j), key=lambda i: covered(i, 0))
        assert N - O == covered(i, 0)
        stops = (
            [3, 7, 11, 16, 22, 30, 40, 50, 60, 80, 130, 250]
            if j == 3
            else [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 25, 35, 50]
        )
        limits = [N - covered(i, z * 100000) + 1 for z in stops]
        limits += [
            z * 1000000 for z in ([165, 100, 52] if j == 3 else [110, 85, 65, 50, 38])
        ]
        for L in limits:
            if 1 <= L <= O:
                H = ((N - L) * i * (i + 1) - 2 * i * j * C + den * D) // den
                assert covered(i, H + 1) > N - L
                yield O, L, H
                O = L - 1
    assert O >= 0
    yield O, 0, None


def bias_candidate(L, cutoff, r, u):
    W = r * T + u * (L - cutoff)
    v = (W - 1) // D
    gap = (
        (v + 1) * W
        - D * comb(v + 1, 2)
        - (N - L) * comb(r + 1, 2)
        - L * comb(r + u + 1, 2)
    )
    bill = (
        W * comb(v + 1, 2)
        - v * (v + 1) * (2 * v + 1) * D // 6
        - (N - L) * cubic(r)
        - L * cubic(r + u)
    )
    return (max(v, r + u, bill // gap) if gap > 0 else 10**12, v, r, u)


@lru_cache(None)
def biases(L):
    if L == 0:
        return []
    out = []
    for percent in [22, 32, 38, 42, 45, 47, 48]:
        cutoff = L * percent // 100

        def best_drop(r, cutoff=cutoff):
            # Integer rounding for the search only. The winning board is checked directly.
            den = L * (T - L + cutoff)
            num = r * ((L - cutoff) * (N - L) - den)
            u = max(1, (2 * num + den) // (2 * den))
            return min(
                bias_candidate(L, cutoff, r, z) for z in range(max(1, u - 1), u + 2)
            )

        s, v, r, u = min(
            (best_drop(r) for r in range(3, 240, 3)),
            key=lambda row: row[0] + 240 * row[1],
        )
        if s < 100000:
            assert auxiliary(T, D, L, cutoff, r, u) == (s, v)
            assert v >= r + u and 0 < cutoff < L
            out.append((cutoff, s, v))
    return out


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
    for x in range(b*D,b*T,D):
        z = min(x+D-1,b*T-1)
        stats["weight intervals"] += 1
        k = max(isqrt(((x+z-b*D)*(b-1))//N),1)
        assert 1 <= k <= b
        m = P
        ratio = 1000
        for r in QUOTIENT:
            Z = r*T
            v = (Z-1)//D
            assert v >= r >= b and v+b <= ALPHA
            A = (v+1)*Z-comb(v+1,2)*D-N*comb(r+1,2)
            assert A > 0
            for u in (v,K):
                assert v <= u <= K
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
            assert ratio >= RATIO
    return best_w, best_m


def derivative(order, slope, value, plane):
    assert value == (order*T-1)//D == (order*T+slope-1)//D
    assert plane >= max(value,order+slope)
    col = sum((plane+1-j)*(order*T-D*j+i)
              for j in range(value+1) for i in range(min(j,slope)+1))
    row = sum((plane+1-w)*min(order-k,min(w,slope)+1-max(0,w-k))
              for k in range(order) for w in range(k+slope+1))
    assert col > N*row
    print("slope",order,slope,value,plane,row,col-N*row)


def level(j,C):
    r=j-1
    if r<2:
        return 0
    for f in range(41,33,-1):
        # n * variance(sum of the r selected indicators)
        v=N*(r*C+r*(r-1)*D)-(r*C)**2
        assert v>=0
        if 100*C<=f*N or f*N<=100*D:
            continue
        if D*r*r*(100*C-f*N)**2>=100*(f*N-100*D)*v:
            return f
    assert 67*D>33*(N-C)
    return 33


def split_plane(b,m,L,minimum_height,top):
    if b<=96 or minimum_height==0 or top<33:
        yield b,m,0
    else:
        first=b
        f0=0
        for f in sorted(set([33,top])):
            threshold=1+up((b-1)*(f*(N-L)-100*D),100*minimum_height)
            assert (threshold-1)*100*minimum_height>=(b-1)*(f*(N-L)-100*D)
            if first<threshold:
                yield first,min(m,threshold-1),f0
                first=threshold
            f0=f
            if first>m:
                return
        yield first,m,f0


def adjusted(b,w,Q,c,y,t0,f):
    # l=f(b-1)/100, h=b/2. The deficit is bounded by variance/(4(h-l-1)).
    assert b>96 and 0<f<50
    hs=[]
    fs=[]
    ell=f*(b-1)
    den=4*(50*b-ell-100)
    for W in (b*D,w):
        numer=1000*(2*W-b*D)*(b-1)+250*N*b*b-(b-1)*RATIO*W
        assert numer>=0 and den>0
        delta=up(100*numer,den)
        sum1=(10*N*ell-delta)//1000
        sum2=(ell*RATIO*W-(ell+100)*delta)//100000
        hs.append(2*c*W+2*b*(t0-c*D)+N-t0-Q*(RATIO*W//1000+sum1))
        fs.append(2*b*(y-c)*W+b*b*((2*c-y)*D-t0)-(y-Q)*sum2)
    return max(hs),max(fs)


@lru_cache(None)
def graph(b,w,clipped=False):
    """Affine bounds H*m+F at a fixed value degree and weight cap."""
    assert b*D <= w < b*T
    if b <= A:
        return [(3*b*(2*w-b*D)+N,0)]
    out = []
    for k in (1,2):
        c, y, t0, q = A+1-k,(Y1+1 if b>MIX else Y)+1-k,ORDER*T+k-1-(k-1)*D,ORDER-k
        assert y>c>q>0 and t0>=c*D and y*D>=q*N and b*D>T
        H = max(2*c*W+2*b*(t0-c*D)+q*T+N-t0
                - q*((1000+RATIO)*W)//1000 for W in (b*D,w))
        z = y-q
        u = min(z*w,max(z*b*D,T*(z+(y-c)*b)))
        F = up(T*(2*b*(y-c)*u+b*b*((2*c-y)*D-t0)*z)-(u-T*z)**2,T*z)
        if clipped:
            H,F=adjusted(b,w,q,c,y,t0,clipped)
        if b > MIX:
            H += ORDER*T+1
            F += b*b*(ORDER*T+1)+2*A*b*(w-b*D)
        out.append((H,F))
    return out


@lru_cache(None)
def extra_boards(h,C):
    out=[]
    for r in CUTS:
        W=r*T-h*D
        v=(W-1)//D
        if (v+1)*W - D*comb(v+1,2) <= N*comb(r+1,2)-h*C*r+comb(h,2)*D:
            continue
        s,b=conditioned(T,D,C,h,r,1)
        assert b==v and r>=h
        out.append((W-1,s,v))
    return out


def weight_bands(b,w,h,C):
    """Every weight lies below the primary board and above the next listed cutoff."""
    for w1,s1,v1 in extra_boards(h,C):
        if w1>=w:
            continue
        yield w,s1,v1
        w=w1
        if w < b*D:
            return
    yield w,None,None


def peak(H,F,q,lo,hi,u,v):
    """Upper fee for the minimum of (H*m+F)/q and v*m+u over a plane interval."""
    assert lo<=hi and q>0
    if u is None:
        return up(H*(hi if H>=0 else lo)+F,q)
    assert v<=0
    if H<=0:
        return min(up(H*lo+F,q),v*lo+u)
    pivot=(q*u-F)//(H-q*v)
    a=max(lo,min(pivot,hi))
    b=max(lo,min(pivot+1,hi))
    return max(min(up(H*x+F,q),v*x+u) for x in (a,b))


def check_band(C,j,full,O,L,H,caps,stats,al=ALPHA,minimum_height=0):
    h=min(j,40)
    s,v=conditioned(T,D,C,h,R,1)
    S,B=conditioned(T,D,C,h,COMPANION,2)
    if H is not None:
        S=centered(C,h,COMPANION,2,O,L,H,S)
        s=max(S,centered(C,h,R,1,O,L,H,s))
    assert s>=S>=B>=v and P>max(2*R*T*max(v,S),2*v*S,S*S)
    assert al>=max(25,B+v,ALPHA)
    J=min(j*(ERRORS+1),N+(j-1)*O-(0 if full or j<3 else O//2))
    aux=biases(L)
    if j>=3:
        den=j*(j-1)
        g=max(N-O-ERRORS-D-((N-O)*i*(i+1)-2*i*j*C+den*D)//den for i in range(1,j))
        assert g>0
    if j<=3:
        flat=list(determinant(T,D,C,j,S,22 if j==2 else 26))
    top=level(j,C)
    fees=[0,K]
    for b in range(2,v+1):
        w0,m0=caps[b]
        m=min(m0,S)
        fee=max(K*b,Y*b+max(0,2*Q*b+B1-al)*m)
        w=min(w0,R*T-h*D-1)
        if m>=b:
            assert w>=b*D
            if j<=2 or (j==3 and b<=35):
                for H1,E1 in graph(b,w):
                    for ml,mh,ga,Bc,Cc,u in flat:
                        if ml>m or mh<b:
                            continue
                        rebate=2*ga if b>A and u*D>=ga else 0
                        slope=(Bc-rebate)*b+Cc+u*H1-al*ga
                        for x in (max(b,ml),min(m,mh)):
                            fee=max(fee,up(slope*x+u*E1,ga))
                            stats["determinant"]+=1
            else:
                bounds=sorted({b,m+1}|{s2+1 for _,s2,v2 in aux if b<=s2<m and b<=v2})
                lines=[]
                for low,hi in zip(bounds,bounds[1:]):
                    last=plane=val=0
                    for cutoff,ss,vv in aux:
                        if b<=vv and low<=ss:
                            continue
                        assert last<cutoff
                        plane+=(cutoff-last)*vv
                        val+=(cutoff-last)*ss
                        last=cutoff
                    price=min(D,g+last)
                    lines.append((low,hi-1,plane,val,price))
                for w1,s1,v1 in weight_bands(b,w,h,C):
                    u,vv=(None,None) if s1 is None else (s1*b,v1-al)
                    for l0,h0,clip in split_plane(b,m,L,minimum_height,top):
                        for H1,E1 in graph(b,w1,clip):
                            for low,hi,plane,val,price in lines:
                                if low>h0 or hi<l0:
                                    continue
                                slope=H1+plane+((4 if b<=A else 2)*b-al)*price
                                fee=max(fee,peak(slope,E1+val*b,price,max(low,l0),min(hi,h0),u,vv))
                                stats["transverse"]+=1
        else:
            assert w0==0 and m0==0
        fees.append(fee)
    dp=[0]
    for i in range(1,v+1):
        dp.append(max(dp[i-b]+fees[b] for b in range(1,i+1)))
    bill,used=max((cost+J+(s-S)*(B-i)+al*S,i) for i,cost in enumerate(dp))
    return bill,j,O,L,used,s,S,v,B,al


def heights(j,H):
    if j<3:
        yield 0,H
        return
    stops=(0,500000,825000,1000000,D) if j<=27 else (0,650000,D)
    for lo,hi in zip(stops,stops[1:]):
        if H is not None and lo>H:
            break
        yield lo, H if hi==D else hi if H is None else min(H,hi)


def replay(full):
    C=T-1-(0 if full else ERRORS//K)
    assert C>D and 3*C>N+2*D and 6*(T-D)>=N and C*C>N*D
    S0,B0=conditioned(T,D,C,0,COMPANION,2)
    assert S0<=K
    stats=Counter()
    caps={b:quotient(b,stats) for b in range(2,V_MAX+1)}
    peak0=()
    for j in range(3 if full else 0,B0+1):
        O=N-union(j,C,D)
        if O<0:
            continue
        stats["heads"]+=1
        for oh,L,H in bands(j,C,O):
            assert O==oh and 0<=L<=O
            stats["bands"]+=1
            for lo,hi in heights(j,H):
                row=(*check_band(C,j,full,O,L,hi,caps,stats,minimum_height=lo),lo,hi or 0)
                stats["height tests"]+=1
                assert row[0]<=2*N,row
                peak0=max(peak0,row)
            O=L-1
        assert O==-1
    print("full",full,"unconditioned",S0,B0,dict(stats),"peak",peak0,flush=True)
    return peak0[0]


def main():
    assert P//2**128==2*N
    derivative(ORDER,2,A,Y)
    derivative(OTHER,Q,B1,Y1)
    assert max(replay(True),replay(False))==2145525669<2*N
    print("first failure at least", ERRORS+1)


if __name__=="__main__":
    argparse.ArgumentParser(description=__doc__,allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Use Python without -O")
    main()
