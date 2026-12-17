#!/usr/bin/env python3
"""Exact small-relation test on the order-256 BLS scalar subgroup."""

from functools import lru_cache
from math import gcd, isqrt, prod

P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
FACTORS = {2:32, 3:1, 11:1, 19:1, 10177:1, 125527:1, 859267:1,
           906349:2, 2508409:1, 2529403:1, 52437899:1, 254760293:2}
G = 7
Z = pow(G, (P-1)//256, P)
M = (P-1)//2


def check(b):
    if not b:
        raise ArithmeticError("failed chord check")


@lru_cache(None)
def digit_table(p):
    g = pow(G, (P-1)//p, P)
    step = isqrt(p)+1
    table = {}
    x = 1
    for i in range(step):
        table[x] = i
        x = x*g % P
    return step, table, pow(x, -1, P)


def logarithm(x):
    total = 0
    for p, e in FACTORS.items():
        step, table, move = digit_table(p)
        r = 0
        for j in range(e):
            y = pow(x*pow(G, -r, P) % P, (P-1)//p**(j+1), P)
            for i in range(step):
                if y in table:
                    r += (i*step + table[y])*p**j
                    break
                y = y*move % P
            else:
                raise ArithmeticError("missing discrete log")
        w = (P-1)//p**e
        total += w*pow(w, -1, p**e)*r
    a = total % (P-1)
    check(pow(G, a, P) == x and a%2 == 0)
    return a//2


def chord(i):
    return (2-pow(Z,i,P)-pow(Z,-i,P)) % P


def data():
    check(prod(p**e for p,e in FACTORS.items()) == P-1)
    check(all(p % a for p in FACTORS for a in range(2,isqrt(p)+1)))
    check(pow(G,P-1,P) == 1)
    check(pow(Z, 128, P) == P-1)
    check(all(pow(G, (P-1)//p, P) != 1 for p in FACTORS))
    ell = [logarithm(chord(j)) for j in range(1,128,2)]
    check(gcd(*ell,M) == 1)
    return ell


def tree():
    # Children are ordered from the root down. The traversal makes
    # the descendants of every node a consecutive interval.
    row = [64]
    for _ in range(6):
        row = [k for i in row for k in (i//2,128-i//2)]
    check(sorted(row) == list(range(1,128,2)))
    return row


def bareiss(a):
    """Symmetric fraction-free elimination. Keep the lower multipliers."""
    n = len(a)
    prev = 1
    for k in range(n):
        pivot = a[k][k]
        check(pivot > 0)
        for i in range(k+1,n):
            for j in range(k+1,i+1):
                x = a[i][j]*pivot - a[i][k]*a[j][k]
                a[i][j], rem = divmod(x, prev)
                check(rem == 0)
        prev = pivot
    return prev


def inner(x,y):
    return sum(a*b for a,b in zip(x,y))


def haar(row):
    values = []
    while len(row)>1:
        values.extend(row[j]-row[j+1] for j in range(0,len(row),2))
        row = [row[j]+row[j+1] for j in range(0,len(row),2)]
    return values+row


def gram(basis):
    from math import lcm
    denominators = [t*(t-1) for t in (2,4,8,16,32,64) for _ in range(64//t)] + [64*383]
    scale = lcm(*denominators)
    rows = list(map(haar,basis))
    scaled = [[x*(scale//d) for x,d in zip(row,denominators)] for row in rows]
    a = [[inner(row,r) for r in scaled] for row in rows]
    bareiss(a)
    return a,scale


def certify(basis, radius, wide=False):
    a, scale = gram(basis)
    n = len(a)
    unit = 1 << (24 if wide else 64)
    # Downward round the squared Gram-Schmidt lengths and the triangular
    # coefficients. Compute bounds for the propagated errors from the top.
    d = [(unit*a[i][i])//(scale*(a[i-1][i-1] if i else 1)) for i in range(n)]
    check(min(d)>0)
    c = [[(unit*a[i][j])//a[j][j] for j in range(i)] for i in range(n)]
    limit, err = [0]*n, [0]*n
    for i in reversed(range(n)):
        err[i] = sum(limit[i+1:])
        margin = sum(abs(c[j][i])*limit[j] for j in range(i+1,n)) + err[i]
        limit[i] = (isqrt((radius*unit**3)//d[i])+margin)//unit
    if wide:
        import subprocess
        import tempfile
        from pathlib import Path
        inputs = [str(radius)] + [" ".join(map(str,[d[i],limit[i],*c[i]])) for i in range(n)]
        source = Path(__file__).with_name("probe_list_chord_radius.cpp")
        with tempfile.TemporaryDirectory() as folder:
            out = str(Path(folder)/"radius")
            subprocess.run(["c++","-std=c++17","-O3",str(source),"-o",out],check=True)
            subprocess.run([out],input="\n".join(inputs)+"\n",text=True,check=True)
        return
    # energy computed in 2^-24 units. Only lower bounds are subtracted.
    den = 1 << (3*64-24)
    visits = 0

    def dfs(i, left, sums, zero):
        nonlocal visits
        visits += 1
        if i < 0:
            check(zero)
            return
        delta = sums[i]
        r = isqrt(((left+1)*den-1)//d[i])+err[i]
        low = -((r+delta)//unit)
        high = (r-delta)//unit
        if zero:
            low = max(0,low)  # identify opposite nonzero vectors
        for x in range(max(-limit[i],low),min(limit[i],high)+1):
            q = max(0,abs(x*unit+delta)-err[i])
            cost = (d[i]*q*q)//den
            new_sums = [s+x*t for s,t in zip(sums,c[i])] if x else sums
            dfs(i-1,left-cost,new_sums,zero and not x)
    dfs(n-1,radius<<24,[0]*n,True)
    print("Excluded nonzero vectors through squared radius",radius,
          "in",visits,"enumeration nodes")


def template_bound():
    from fractions import Fraction
    from math import comb
    z = Fraction(3,10)
    a = [Fraction(1)]
    for _ in range(7):
        a = [sum(comb(2,r)*z**r*a[j-r]**2
                 for r in (0,1,2) if 0 <= j-r < len(a))
             for j in range(len(a)+2)]
    cap = int(max(x + (z*a[v-2] if v>=2 else 0) for v,x in enumerate(a+[0,0])) * z**-33)
    budget = P//(1<<128)
    n = 1<<30
    check(cap < 2**72)
    check(n*34*256*cap < budget < (comb(255,33)+255)//256)
    print("At most",cap,"members per size, product and nonzero anchor label")
    print("At most",n*34*256*cap,"at 34h hits for all sizes 0..33 and all products")
    print("At least",(comb(255,33)+255)//256,"in the witness at 34h-1 hits")
    print("Minimum fixed-size, fixed-product families above budget:",budget//(n*cap)+1)


def box_bound():
    """Maximum squared projected distance of a centred occupancy."""
    from math import lcm
    den = 64*383
    sizes = (2,4,8,16,32,64)
    unit = lcm(den, *(s*(s-1) for s in sizes))
    row = {-1:0, 1:0}
    for s in sizes:
        nxt = {}
        for l, a in row.items():
            for r, b in row.items():
                cost = a+b+(l-r)**2*(unit//(s*(s-1)))
                for x in (l+r+s, l+r-s):
                    nxt[x] = max(nxt.get(x,0),cost)
        row = nxt
    top = max(a+(abs(x)+64)**2*(unit//den) for x,a in row.items())
    check(383*top == 43180*unit)
    check(272*15*unit > 36*top)
    print("All-size centred cost <= 43180/383, at most five paths per label")


def orientation_bounds(t,z,discount):
    """Only use after the radius-272 replay. All computations exact."""
    from fractions import Fraction
    h = 1 << 22
    n = 256*h
    budget = P//(1<<128)

    @lru_cache(None)
    def mass(bottom, parent):
        row = [Fraction(1)]
        for alpha in (bottom, parent, 2, 2, 2, 2, 2):
            weights = (1, alpha*z, z*z)
            row = [sum(c*row[v-j]**2 for j,c in enumerate(weights)
                       if 0 <= v-j < len(row)) for v in range(len(row)+2)]
        return max(x+(z*row[v-2] if v>=2 else 0) for v,x in enumerate(row+[0,0]))

    def weight(j,f):
        dist = abs((f*(128+j)+128)%256-128)
        return Fraction([200,185,142,77,0][dist//32],100)

    base = mass(2,2)
    # Exact inequalities for 2 cos(pi/8), 2 cos(pi/4), 2 cos(3pi/8).
    check((Fraction(185,100)**2-2)**2 >= 2 and Fraction(185,100)**2>2)
    check(Fraction(142,100)**2 >= 2)
    check((2-Fraction(77,100)**2)**2 <= 2)
    from collections import Counter
    tested = set()
    for f in range(1,256):
        counts = Counter((weight(j,f), weight(min(2*j,256-2*j),f))
                         for j in range(1,128,2))
        key = tuple(sorted(counts.items()))
        if key in tested:
            continue
        tested.add(key)
        check(prod(mass(*args)**k for args,k in counts.items()) <= (base/discount)**64)
    cap = int(base*z**-t*(1+Fraction(255,discount))/256)
    if t == 33:
        d = h//2+2052
        denom = d*d-n*(2*d-h-1)
        check(denom>0 and (d+1)**2-n*(2*(d+1)-h-1) <= 0)
        pack = n*(h+1-d)//denom
        families = budget//(256*n*cap)+1
        check(pack < families)
        print("Eighth-rate orientation cap:",cap,"references required:",families)
        print("At",d,"misses at most",pack,"rational functions per product")
        return
    extra = n*256*cap//(budget+1)
    check(extra < h//2)
    check(t==65)
    print("Per product and nonzero label through size 65:",cap)
    print("Maximum guaranteed extra hits in an over-budget pooled list:",extra)
    print("At 66.5h hits at most",512*256*cap,"messages in the pooled family")
    print("At 66.5h hits at most",512*cap,"messages for one product")
    print("At most",int(base*z**-68),"for prescribed paths through size 68")


def main():
    from pathlib import Path
    a = data()
    logs = [a[i//2] for i in tree()]
    path = Path(__file__).with_name("list_bls_chords_basis.txt")
    basis = [list(map(int,line.split())) for line in path.read_text().splitlines()]
    check(len(basis)==64 and all(len(r)==64 for r in basis))
    check(all(inner(l,logs)%M==0 for l in basis))
    check(bareiss([[inner(r,s) for s in basis] for r in basis]) == M**2)
    print("Verified 64 chord logarithms and lattice index",M)
    import sys
    from fractions import Fraction
    if "--wide" in sys.argv:
        certify(basis,272,wide=True)
        box_bound()
        orientation_bounds(65,Fraction(23,50),4096)
    else:
        certify(basis,136)
    template_bound()
    orientation_bounds(33,Fraction(33,100),128)


if __name__ == "__main__":
    main()
