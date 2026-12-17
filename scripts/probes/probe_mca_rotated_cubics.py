"""All path targets for a pair of shifted cubic congruences on 512 roots.

The prime 10007 serves only to prune binary assignments. Every path equation
over the integers is necessary also after reduction. Python 3.10+.
"""
from collections import Counter
from itertools import product
from math import isqrt

N, P = 512, 10007
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
assert all(P % i for i in range(2, isqrt(P)+1))

def paths(d):
    for i in range(1, N, 2):
        row = {}
        while i:
            row[(i+d) % N] = 1
            i = (-2*i) % N
        assert len(row) == 9
        yield row

def insert(pivots, row):
    """Adjoin one linear equation. Variables >=N are temporary block tags."""
    while row and (j:=min(row)) < N:
        if j not in pivots:
            inverse = pow(row[j], -1, P)
            pivots[j] = {k:a*inverse % P for k,a in row.items()}
            return None
        factor = row[j]
        for k,c in pivots[j].items():
            v = (row.get(k,0)-factor*c) % P
            if v:
                row[k] = v
            else:
                row.pop(k, None)
    return row

def adjoin(pivots, block):
    """Count all local words with a common syndrome, for the worst syndrome."""
    assert len(set(block)) == len(block)
    relations = []
    old = set(pivots)
    for i,j in enumerate(block):
        rel = insert(pivots,{j:1,N+i:P-1})
        if rel is not None:
            assert rel.get(N+i)==P-1
            relations.append([(k-N,a) for k,a in rel.items()])
    gained = set(pivots) - old
    # The next step conditions on this whole block, so its values are constants.
    for col in gained:
        pivots[col] = {k:a for k,a in pivots[col].items() if k<N}
    assert len(gained)+len(relations) == len(block)
    if not gained:
        return 1
    syndromes = Counter(tuple(sum(a*w[i] for i,a in row) % P for row in relations)
                        for w in product(range(2),repeat=len(block)))
    assert sum(syndromes.values()) == 2**len(block)
    return max(syndromes.values())

def schedule(d):
    # The hard-coded orders are just instructions. Only the checked ranks
    # and multiplicities matter.
    if d == 2:
        order = [57,83,71,97,35,3,103,17,31,37,109,115,9,43,53,63,81,21,125,105,
                 91,87,67,13,27,47,99,77,75,15,123,7,73,59,1,89,29,79,33,5,111,
                 55,41,51,65,101,49,69,61,85,93,45,113,117,127,119,11,107,39,95,
                 19,25,121,23]
        for j in order:
            yield [j,j+128]+[(c+k)%N for c,k in product((-2*j,-2*j+6),(0,256))]
    elif d == 4:
        order = [5,13,23,61,33,17,43,29,51,47,9,57,27,11,39,1,35,19,53,31,37,
                 45,55,21,41,25,7,59,15,49,63,3]
        for z in order:
            side,j = divmod(z,32)
            yield [(4*side+(-2)**t*(j+u)) % N for t,u in product(range(4),(0,32))]
    elif 8 <= d <= 128:
        v = 3*d//4
        seen = set()
        for j in range(1,64,2):
            while j%64 not in seen:
                seen.update({j%64,(j+v)%64})
                yield [(a*(b+c))%N for a,b in
                       ((1,j),(-2,j-v),(1,j+v),(-2,j),(4,j)) for c in (0,64)]
                j += 2*v
        assert len(seen)==32

def check(d):
    pivots = {}
    for row in [*paths(0), *paths(d), {0:1}, {d:1}, dict.fromkeys(range(N),1)]:
        insert(pivots,row)
    nullity=N-len(pivots)
    cap=1
    for block in schedule(d):
        cap *= adjoin(pivots,block)
    rest=N-len(pivots)
    cap *= 2**rest
    if d==256:
        # Check the additional projection property modulo P. Summation on
        # the shorter tree below will use the integer path equations.
        for j in range(256):
            assert insert(pivots,{j:1,j+256:P-1}) == {}
        F=[1]
        for _ in range(8):
            F=[sum(F[j]**2 for j in (i,i-1) if 0<=j<len(F))
               for i in range(len(F)+1)]
        cap=max(F)
    print(d, nullity, rest, cap, cap*2**22)
    assert cap*2**22 <= BLS//2**128
    return cap

if __name__=="__main__":
    # Relative shift orbits under multiplication by odd units.
    shifts={d*u%N for d in (1<<i for i in range(9)) for u in range(1,N,2)}
    assert shifts==set(range(1,N))
    assert 2**30 == N*2**21 and (263+1)*2**21 - 1 == 2**30-520093697
    print("shift initial_nullity final_nullity masks label_cap")
    maximum=max(check(1<<i) for i in range(9))
    print("worst mask cap", maximum,"under BLS by",BLS//2**128-maximum*2**22)
