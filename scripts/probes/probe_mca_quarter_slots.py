"""Bound 131-root pole families with any target on each quarter."""
from collections import defaultdict
from functools import cache
from itertools import combinations_with_replacement as pairs
from math import comb
W=(1,2,1)
CUT=592024764603655293827104550654328832
SLOTS=207736
CAP=2*87112040968649273548074974231382408770692

def splits(d,c,p):
    """At equal targets, process fork exchanges just once."""
    child=2*((1<<(d-2))-1)
    A,B=p if len(p)==2 else p*2
    for diff in range(0 if A==B else -2,3):
        rest=c-abs(diff)
        for u in range(max(rest-child,0),min(rest,child)+1):
            v=rest-u
            if A==B and diff==0 and u>v:continue
            factor=2 if A==B and (diff or u!=v) else 1
            yield diff,(d-1,u,(A,)),(d-1,v,(B,)),factor

def combine(d,diff,U,V):
    """r includes all ancestor occupancies up to the current fork."""
    out=[defaultdict(int) for _ in range(2*(7-d)+1)]
    for r,row in enumerate(out):
        for a in range(max(diff,0),min(3,3+diff)):
            b=a-diff
            for i,x in U[r+a].items():
                weight=x*W[a]*W[b]
                for j,y in V[r+b].items():
                    row[i+j+a+b]+=weight*y
    return out

def maximum(d,tables):
    out=[defaultdict(int) for _ in range(2*(7-d)+1)]
    for table in tables:
        for r,row in enumerate(table):
            for i,w in row.items():
                out[r][i]=max(out[r][i],w)
    return out

@cache
def bound(d,c,p):
    if d==1:
        assert c==0
        out=[{} for _ in range(13)]
        for a in range(3):
            if 0 <= p[0]-a<=12:out[p[0]-a][2*a]=W[a]**2
        return out
    return maximum(d,(b for b,_ in groups(d,c,p)))

@cache
def groups(d,c,p):
    """Tighten cheap envelopes using all exact child tables."""
    out=[]
    for diff,L,R,f in splits(d,c,p):
        U,V=[tight(*x) if d==5 and c<=6 else bound(*x) for x in (L,R)]
        out.append((combine(d,diff,U,V),(d,diff,L,R,f)))
    return out

@cache
def tight(d,c,p):
    return maximum(d,(U for U,_ in exact(d,c,p)))

@cache
def refine(d,diff,L,R,f):
    return [(combine(d,diff,U,V),x*y*f) for U,x in exact(*L) for V,y in exact(*R)]

@cache
def exact(d,c,p):
    if c==0:return [(bound(d,c,p),1)]
    return [t for params in splits(d,c,p) for t in refine(d,*params)]

def score(U,V,d):
    val=0
    for r in range(3):
        for a in range(max(d,0),min(3,3+d)):
            b=a-d
            R=V[r+b]
            off=131-a-b-r
            val+=W[r]*W[a]*W[b]*sum(x*R.get(off-i,0) for i,x in U[r+a].items())
    return val

def excess(d,L,R):
    if score(bound(*L),bound(*R),d)<=CUT:return 0
    total=0
    for U,lp in groups(*L):
        for V,rp in groups(*R):
            if score(U,V,d)<=CUT:continue
            for X,x in refine(*lp):
                if score(X,V,d)<=CUT:continue
                for Y,y in refine(*rp):
                    total+=max(0,score(X,Y,d)-CUT)*x*y
    return total


SCALE=128**2
def envelope(k,t):
    def compute(j):
        a=(k*(128-j)+128*t)%256
        r=min(a,256-a)
        weights=(SCALE,2*(SCALE-r*r),SCALE)
        if j%2:return weights
        L,R=compute(j//2),compute(128-j//2)
        if j%32==0:
            return [sum(weights)*max(L)*max(R)]
        out=[0]*(len(L)+2)
        for h,(u,v) in enumerate(zip(L,R)):
            for e,w in enumerate(weights):
                out[h+e]+=w*u*v
        return out
    w=compute(64)
    return max(w)

ALL = range(15)

@cache
def coarse4(c):
    return maximum(4,(bound(4,c,(t,)) for t in ALL))

@cache
def coarse5(c):
    # The dummy unequal targets here force enumeration of both orders.
    return maximum(5,(combine(5,d,coarse4(U[1]),coarse4(V[1]))
                      for d,U,V,_ in splits(5,c,(0,1))))

@cache
def mult(c):
    return sum(comb(15,c-j)*comb(c-j,j)*2**(c-j) for j in range(c//2+1))

def universal():
    # Eliminate distant targets by bounding each of the other three quarters
    # independently in each coefficient. Reflect to make this one first.
    star=maximum(5,[coarse5(c) for c in range(31)])
    active=[]
    for t in ALL:
        U=maximum(4,[bound(4,c,(t,)) for c in range(15)])
        V=maximum(4,[coarse4(c) for c in range(15)])
        top=maximum(5,[combine(5,d,U,V) for d in range(-2,3)])
        if any(score(top,star,d)>CUT for d in range(-2,3)):
            active.append(t)

    # Root differences and total child costs that can contribute any excess.
    costs=[(d,u,v) for d in range(-2,3) for u in range(31) for v in range(31)
           if score(coarse5(u),coarse5(v),d)>CUT]
    states=list(pairs(active,2))
    total_profiles=0
    max_other=0
    for i,A in enumerate(states):
        good=[(bound(5,u,A),d,u,v) for d,u,v in costs
              if score(bound(5,u,A),coarse5(v),d)>CUT]
        for B in states[i:]:
            total_profiles+=1
            rough=[]
            for U,d,u,v in good:
                w=score(U,bound(5,v,B),d)
                if w>CUT:
                    rough.append(((w-CUT)*mult(u)*mult(v),d,u,v))
            total=SLOTS*CUT+2*sum(w for w,*_ in rough)
            for w,d,u,v in sorted(rough,reverse=True):
                if total<=CAP:
                    break
                total+=2*(excess(d,(5,u,A),(5,v,B))-w)
            assert total<=CAP,(A,B,total)
            if A==B==(7,7):
                assert total==CAP
            else:
                max_other=max(max_other,total)
    print("retained targets",active,"profiles",total_profiles,"other maximum bound",max_other)

def construction():
    # Use only patterns with total cost through four.
    mass=defaultdict(int)
    for d in range(-2,3):
        for u in range(5-abs(d)):
            for v in range(5-abs(d)-u):
                for U,x in exact(5,u,(7,7)):
                    for V,y in exact(5,v,(7,7)):
                        mass[score(U,V,d)]+=x*y
    num=sum(n for w,n in mass.items() if w>CUT)
    extra=sum((w-CUT)*n for w,n in mass.items() if w>CUT)
    assert num<=SLOTS//2<num+mass[CUT]
    assert SLOTS*CUT+2*extra==CAP
    assert CAP+CUT>=512*(2**128+256)
    print("above cutoff",num,"at cutoff",mass[CUT],"surplus",CAP+CUT-512*(2**128+256))

def main():
    construction()
    universal()
    den=SCALE**127
    numerator=sum(envelope(k,t) for k in range(256) for t in range(2) if k or t)
    E=(numerator+den-1)//den
    assert CAP+2*E<512*(2**128-1)
    print("Fourier error",E)
    for s in (SLOTS,2**22//21):
        print("slots",s,"mask ceiling",(CAP+(s-SLOTS)*CUT+2*E)//512)

if __name__=="__main__":
    main()
