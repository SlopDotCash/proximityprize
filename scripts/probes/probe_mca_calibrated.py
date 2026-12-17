"""Integer checks for the calibrated dual-pole obstruction. Python 3.10+."""
from collections import Counter
from functools import cache

def anchors():
    def propagate(indices, seed={(0,0)}):
        states = seed
        for j in indices:
            states = {((a+d*j)%512,(b+d)%4) for a,b in states for d in (-1,1)}
        return states

    admissible = {(a,b) for a in range(0,512,2) for b in (1,3)}
    even_shifts = {(a,b) for a in range(0,512,2) for b in (0,2)}
    seed = [1,-2,-3,4]+[(-j if j%2 else j) for j in range(5,25)]
    def modif(j):
        empty = {j//2,128-j//2}
        full = {b for c in empty for b in [c//2,128-c//2]}
        return empty,full

    union=set()
    for pair in ((100,108),(100,116),(108,116)):
        empty, full = map(set.union,*(modif(j) for j in pair))
        assert len(empty)==4 and len(full)==8 and not empty & full
        assert not (empty|full)&(set(range(1,25))|{32})
        single = set(range(1,128))-empty-full
        free = single-{32}-set(range(1,25))
        assert len(free)==90
        initial = {((sum(seed)-32)%512, (sum(1 if j>0 else -1 for j in seed)-1)%4)}
        assert propagate(free, initial) == admissible
        assert propagate(range(1,25)) == even_shifts
        assert all((i in empty)==(128-i in empty) and
                   (i in full)==(128-i in full) for i in range(1,64))
        def paths(j):
            w = 0 if j in empty else 2 if j in full else 1
            if j%2:return {w}
            return {w+s for s in paths(j//2)|paths(128-j//2)}
        assert paths(64)=={7}
        assert len(single)+2*len(full)==131
        available = {d*j for j in (single|full) for d in (-1,1)}-{32}
        if union:
            assert len(available-union)==4
            assert len((single-{abs(j) for j in union}))==2
        union |= available
    assert len(union)==253
    for j in range(3,24,2):
        assert sum(seed[k-1] for k in (1,2,j,j+1))==0

def positive(matrix):
    """Bareiss elimination. Leading principal determinants must be positive."""
    n = len(matrix)
    prev = 1
    for i in range(n):
        pivot = matrix[i][i]
        assert pivot>0
        for k in range(i+1,n):
            for j in range(i+1,n):
                a,b = divmod(matrix[k][j]*pivot-matrix[k][i]*matrix[i][j],prev)
                assert b==0
                matrix[k][j]=a
        prev=pivot

def separation():
    # Power basis for Z^64 + 1, where Z has order 128.
    rows=[]
    for j in range(1,64):
        order = 128//(j&-j)
        row=[0]*64
        for i in range(1,order//2):
            q,r=divmod(i*j,64)
            row[r]+=(-1)**q
        # Verify (1-Z^j) C_j = 1+Z^j.
        X=row.copy()
        for k,v in enumerate(row):
            q,r=divmod(k+j,64)
            X[r]-=(-1)**q*v
        assert X==[int(k==0 or k==j) for k in range(64)]
        rows.append(row)
    gram=[[sum(a*b for a,b in zip(x,y)) for x in rows] for y in rows]
    positive([row[::2] for row in gram[::2]])
    positive([[(180 if i%2==0 else 260)*int(i==j)-v for j,v in enumerate(row)] for i,row in enumerate(gram)])
    assert (288*180+31*260)**32<2**508

def block_checks():
    # Exhaust the local states of every sibling pair. State (0,0) models
    # either equal occupancy 0 or 2, both with zero sign contribution.
    for b in range(1,64):
        c = 128-b
        for u,v in [(0,0),(-1,1),(1,-1),(1,1),(-1,-1)]:
            J, K = b*u+c*v, u+v
            assert J%4 == 2*int(b%2==1 and u*v==-1)
            same = u==v!=0
            if same:
                assert (-2*J)%512==256 and (-2*K)%4==0
            else:
                assert (u,v)==(-v,-u)
            for skip in (False,True):
                if skip and not same:
                    continue
                x,y = (-u,-v) if same and not skip else (u,v)
                assert (x+v,y+u)==((2*u,2*v) if skip else (0,0))
                assert (x==y!=0)==same
                if b==32 and u==-1 and (skip or not same):
                    assert x==-1
    for k in range(63):
        assert (k-(k%2))%2==0
    # Root contributes a choice of two signs. The top correction is
    # absent or fixed negative, the other is absent or one of 62 signs-pairs.
    assert 2*2*(1+2*62)==500

@cache
def tree(d,h,mark):
    # mark counts odd sibling singletons of opposite sign, evaluated at +/-1.
    if d==0:
        return {0:1} if h==0 else {}
    out=Counter()
    for a in range(2 if d==6 else 3):
        weight=2+mark if d==1 and a==1 else 1
        child=tree(d-1,h-a,mark)
        for i,x in child.items():
            for j,y in child.items():
                out[i+j+2*a]+=weight*x*y
    return out

if __name__=="__main__":
    anchors()
    separation()
    block_checks()
    total,diff=(tree(6,6,t)[130] for t in (1,-1))
    assert total==1035744739312612976151 and diff==83848481431
    even,odd=(total+diff)//2,(total-diff)//2
    assert (even,odd)==(517872369698230728791,517872369614382247360)
    print("fibre caps J=0,2 mod 4", even, odd)
    m=2**22
    cap=1+m*(max(even,odd)+1)
    assert 501*m*cap < 2**126
    print("parallel site cap",cap,"small-palette bound",501*m*cap)
    for budget in [2**128-1, 65497*2**112]:
        need=(21*(budget+1)+m-1)//m
        sufficient=budget//(m//21)+1
        assert (2*(m//21)-1)*sufficient**2<2**254
        assert 10**6*(sufficient-need)<4*sufficient
        print("cap",budget,"necessary palette",need,"sufficient",sufficient)
