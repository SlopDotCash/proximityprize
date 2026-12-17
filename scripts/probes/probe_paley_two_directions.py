"""Exact finite controls for two independent geometric directions, no packages."""
from itertools import combinations, product
from math import gcd, lcm

def test_branch(m,H):
    # Work in exponent notation for a cyclic group of regular row positions.
    # All relevant roots of t^k=X are in the cyclic group of order m*lcm(1,...,H).
    L = lcm(*range(1,H+1))
    W = m*L
    checked = 0
    for d in range(H):
        for i in range(2,H+1,2):
            for support in combinations(range(-d,H-d),i):
                if all(-a in support for a in support):
                    continue
                for x,y in combinations(range(m),2):
                    if 0 in support and x == 0:
                        continue # identically zero
                    parity = set()
                    for k in support:
                        if not k:
                            continue
                        for a in (x,y):
                            rhs = (a if k>0 else -a)%m
                            s = abs(k)
                            roots = {(rhs*L+t*W)//s for t in range(s)}
                            assert max(W//gcd(z,W) for z in roots)==s*(m//gcd(rhs,m))
                            parity.symmetric_difference_update(roots)
                    assert parity, (m,d,x,y,support)
                    checked += 1
    return checked

def checked_rectangles(p,split,H=3,r=2):
    sq = {x*x%p for x in range(1,p)}
    chi = lambda x: 0 if x%p==0 else 1 if x%p in sq else -1
    if split:
        def pos(a):
            return a,1
        def power(a):
            return [pow(a,j,p) for j in range(p-1)]
        orbit = list(range(1,p))
    else:
        D = next(x for x in range(1,p) if x not in sq)
        def pos(a):
            return (1,0) if a==p else (a,1)
        def mul(i,j):
            a,b=pos(i)
            c,d=pos(j)
            f=(a*d+b*c)%p
            return p if not f else ((a*c+D*b*d)*pow(f,-1,p))%p
        def power(a):
            result=[p]
            for i in range(p):
                result.append(mul(result[-1],a))
            return result
        orbit = list(range(p+1))
    m=len(orbit)
    z=next(power(a) for a in orbit if len(set(power(a)))==m)
    assert len(set(z))==m
    units=[a for a in range(m) if gcd(a,m)==1]
    pairs=list((x,y) for x in range(m) for y in range(m) if x!=y)
    def symbol(i,j):
        a,b=pos(z[i])
        c,d=pos(z[j])
        return chi(a*d-b*c)
    P=[[symbol(i,j) for j in range(m)] for i in range(m)]
    F={(x,y):[a*b for a,b in zip(P[x],P[y])] for x,y in pairs}
    shifts=range(H)
    # Unnormalized 2r powers of shifted short Gram sums.
    K = {(g,d,x,y):sum(F[x,y][g*(q-d)%m] for q in shifts)**(2*r)
         for g,d,(x,y) in product(units,shifts,pairs)}
    agg=sum(sum(K[g,d,x,y] for g,d in product(units,shifts))**2 for x,y in pairs)
    acc=0
    count=0
    for g,h in product(units,repeat=2):
        S=sum(K[g,d,x,y]*K[h,e,x,y] for d,e,(x,y) in product(shifts,shifts,pairs))
        acc+=S
        # Compare absolute Gram products before and after moving the pivot.
        for x,y in pairs:
            arr=[[F[x,y][(g*i+h*j)%m] for j in shifts] for i in shifts]
            rhs=0
            for d,e in product(shifts,repeat=2):
                i=(x-g*d-h*e)%m
                j=(y-g*d-h*e)%m
                row=sum(arr[d])
                col=sum(a[e] for a in arr)
                assert K[g,d,i,j]==col**(2*r)
                assert K[h,e,i,j]==row**(2*r)
                rhs+=(row*col)**(2*r)
            assert sum(map(sum,arr))**(4*r)<=rhs*H**(4*r-2)
            count+=1
        # Summed-over-rows version of (4). The centers range over the orbit.
        Arows=range(0,m,2)
        total=0
        for x,y in product(Arows,repeat=2):
            if x!=y:
                total+=sum(sum(F[x,y][(t+g*i+h*j)%m] for i,j in product(shifts,repeat=2))**(4*r) for t in range(m))
        assert total<=len(Arows)*S*H**(4*r-2)
        # For a long box, the shifts can wrap and columns can repeat.
        # Test exact convolution with H^2 translated short boxes.
        A,B=H+1,H+2
        weights=[(i*g+j*h)%m for i,j in product(range(A),range(B))]
        for x,y in pairs:
            Q=sum(F[x,y][(t+g*d+h*e)%m] for t,d,e in product(weights,shifts,shifts))
            assert abs(Q-H*H*sum(F[x,y][t] for t in weights))<=2*H**3*(A+B)
            # S uses H^2 times the pivot average and H^(4r) times the powers.
            assert Q**(4*r)*max(A,B)<=S*H**(4*r-2)*(A*B)**(4*r)
    assert agg==acc
    return count

if __name__=='__main__':
    fields=(5,7,11,13,17,19)
    branched=sum(test_branch(p+s,7) for p in fields for s in (-1,1))
    checks=sum(checked_rectangles(p,split) for p in fields for split in (False,True))
    print(f'{branched} asymmetric nonzero branch tests, {checks} ordered pair and pivot tests')
    print('All exact moment, smoothing and translation checks passed in both torus types.')

def check_cover(p=11,H=3):
    # All nonempty column sets, all two-base pairs, exact Gram restriction.
    z=2
    assert len({pow(z,j,p) for j in range(p-1)})==p-1
    m=p-1
    units=[a for a in range(m) if gcd(a,m)==1]
    tested=0
    for g,h in product(units,repeat=2):
        box=[(g*i+h*j)%m for i,j in product(range(H),repeat=2)]
        for mask in range(1,1<<m):
            B=[a for a in range(m) if mask>>a&1]
            anchors={(a-w)%m for a,w in product(B,box)}
            mult=[0]*m
            for t,w in product(anchors,box):
                mult[(t+w)%m]+=1
            assert all(mult[a]==H*H for a in B)
            A=max(3,H)
            longbox={(i*g+j*h)%m for i,j in product(range(A),range(A+1))}
            if set(B)==longbox:
                assert len(anchors)<=4*len(B)
            tested+=1
    print(f'{tested} support multiplicities verified, including nonproper progressions')

if __name__=='__main__':
    check_cover()
