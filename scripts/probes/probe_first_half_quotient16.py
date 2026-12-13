#!/usr/bin/env python3
"""Check arbitrary-population half-rate MCA on the first-prime 16-site quotient."""
# SPDX-License-Identifier: MIT OR Apache-2.0
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, prod

P = 365375409332725729550921208179070755120141565953
N = 1 << 30
SCALE = N // 16
T = N - 313174698
RICH = (11327 * SCALE + 999) // 1000
POOR = 7900000
ZETA = pow(3, (P-1)//16, P)
X = tuple(pow(ZETA, j, P) for j in range(16))
ALL = 65535


def sampling():
    B = 10000
    nonconstant, constant = [], []
    for d in range(8):
        r = d + 1
        a = comb(d+2, r) + Fraction(T-11*SCALE-B, SCALE) * comb(d+2, r-1)
        b = comb(d+3, r) + Fraction(T-11*SCALE, SCALE) * comb(d+3, r-1)
        nonconstant.append(N//B + N*(d+2)*comb(15, r)//(a*(T-RICH-B)))
        constant.append(N*comb(16, r)//(b*(T-RICH)))
    print("Exceptional labels, moving direction", nonconstant)
    print("Exceptional labels, constant direction", constant)
    assert max(nonconstant + constant) < POOR and 100*POOR < N
    assert 6*RICH > 66*SCALE
    assert 3*RICH-N > N-2
    assert 16 + 5*(N-2*RICH+N//2-1) < N+1-POOR
    low = N+1-POOR - 3*(N-T+1)
    assert 3*(N-T+1) < N+1-POOR and 3*(low-1) > N-T
    assert N+1-POOR+low > N+4
    assert 3*T == 34*SCALE+2
    assert 2*POOR < (SCALE-4)//3 and 4*POOR < SCALE
    print("Each of four main heads needs at least", low, "labels.")


# Subsets of five heads use the low five bits, subsets of grid sites sixteen.
VERT = tuple(range(5))
EDGES = tuple(combinations(VERT, 2))
EDGE = tuple((1 << i) + (1 << j) for i, j in EDGES)
DISJOINT = tuple(tuple(l for l, f in enumerate(EDGE) if not e & f) for e in EDGE)


def count_vectors(cap, total, triples, start=0):
    """Enumerate a multiset of triples by omitted pair, or of pairs by matched pair."""
    if total == 0:
        yield (0,)*10, cap
        return
    for e in range(start, 10):
        occupied = DISJOINT[e] if triples else (e,)
        if any(cap[i] == 0 for i in occupied):
            continue
        left = tuple(c-(i in occupied) for i, c in enumerate(cap))
        for vector, rest in count_vectors(left, total-1, triples, e):
            yield vector[:e]+(vector[e]+1,)+vector[e+1:], rest


@lru_cache(None)
def stabilizer(a):
    return [tuple(EDGES.index(tuple(sorted((u[i], u[j])))) for i, j in EDGES)
            for u in permutations(VERT) if all(a[i] == a[u[i]] for i in VERT)]


def primary(d):
    for size in combinations_with_replacement((1, 2, 3, 4), 16):
        if sum(comb(v, 2) for v in size) > d*10:
            continue
        if (5*(8-d)+sum(size[8-d:]))*SCALE < 5*RICH:
            continue
        r = size.count(4)
        for a in combinations_with_replacement(range(r+1), 5):
            if sum(a) != r or r-a[0]-a[1] > d:
                continue
            cap = tuple(d-r+a[i]+a[j] for i, j in EDGES)
            for b, left in count_vectors(cap, size.count(3), True):
                for c, rest in count_vectors(left, size.count(2), False):
                    if any(tuple(b[i] for i in pi)+tuple(c[i] for i in pi) < b+c
                           for pi in stabilizer(a)):
                        continue
                    sites = ([31 ^ (1 << i) for i in VERT for _ in range(a[i])] +
                             [31 ^ e for e, n in zip(EDGE, b) for _ in range(n)] +
                             [e for e, n in zip(EDGE, c) for _ in range(n)] +
                             [0]*size.count(1))
                    yield sites, list(rest)


def partitions(sites, rest, blocks=()):
    j = len(blocks)
    if j == len(sites):
        yield blocks
        return
    m = sites[j]
    choices = [None] + [i for i in range(10) if m and rest[i] and not m & EDGE[i]]
    for i in choices:
        group = (() if not m else (m,)) + (() if i is None else (EDGE[i],))
        leftover = 31 ^ sum(group)
        block = group + tuple(1 << x for x in VERT if (1 << x) & leftover)
        if j and sites[j-1] == m and block < blocks[-1]:
            continue
        if i is not None:
            rest[i] -= 1
        yield from partitions(sites, rest, blocks+(block,))
        if i is not None:
            rest[i] += 1


def weight_tables():
    return [tuple(sum(2*w[j] for j in VERT if mask & (1 << j)) for mask in range(32))
            for w in product(range(4), repeat=5)
            if min(w) <= 1 and max(w) and (max(w) == 1 or len(set(w)-{0}) >= 2)]


def reject(blocks, d, w, rate):
    """Nonnegative charge for matched heads and excess fresh incidences."""
    total = w[31]
    gain = [max(max(w[u] for u in B), rate*(len(B)-1)) for B in blocks]
    base = sum(gain)
    for c in sorted(gain)[:8-d]:
        base += max(0, total-rate-c)
    return 1000*base+160*rate < 11327*total


def survivors(d, weights):
    seen = 0
    good = []
    for sites, room in primary(d):
        seen += 1
        for blocks in partitions(sites, room):
            if any(reject(blocks, d, w, 0) for w in weights):
                continue
            if d == 7 and any(reject(blocks, d, w, rate)
                              for w in weights for rate in range(1, 17)):
                continue
            good.append(blocks)
    print("Degree", d, "primary multisets", seen, "layouts for interpolation", len(good))
    return good


def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t


def mask(seq):
    return sum(1 << i for i in seq)


def subsets(m, k):
    for points in combinations(bits(m), k):
        yield mask(points)


@lru_cache(None)
def normalize(a):
    return min((mask((v*i+b) % 16 for i in bits(a)), v, b)
               for v in (1, -1) for b in range(16))


@lru_cache(None)
def values(m):
    return tuple(prod(x-X[j] for j in bits(m)) % P for x in X)


@lru_cache(None)
def inverse(m):
    return tuple(pow(t, -1, P) if t else 0 for t in values(m))


@lru_cache(None)
def triangles(a):
    """All disjoint full fibers B,C with L_A / L_B constant on C."""
    root, sign, shift = normalize(a)
    out = []
    m = a.bit_count()
    if root != a:
        def back(u):
            return mask((sign*(i-shift)) % 16 for i in bits(u))
        for b, _, c in triangles(root):
            bb, cc = back(b), back(c)
            i = next(bits(cc))
            z = values(a)[i]*inverse(bb)[i] % P
            out.append((bb, z, cc))
        return out
    va = values(a)
    for b in subsets(ALL ^ a, m):
        groups = {}
        vb = inverse(b)
        for i in bits(ALL ^ a ^ b):
            z = va[i]*vb[i] % P
            groups[z] = groups.get(z, 0) | (1 << i)
        for z, c in groups.items():
            if c.bit_count() == m:
                out.append((b, z, c))
    return out


@lru_cache(None)
def neighbors(a, r):
    return [(j | b, z, j | c) for j in subsets(a, r)
            for b, z, c in triangles(a ^ j) if not j & (b | c)]


def best_order(blocks, d):
    def freq(*indices):
        m = mask(indices)
        return sum(any(r & m == m for r in B) for B in blocks)
    inc = {e: freq(*e) for e in EDGES}
    def full(i, j):
        return inc[min(i,j), max(i,j)] == d
    choices = []
    for order in permutations(VERT):
        z = order[0]
        if not all(full(z, x) for x in order[1:]):
            continue
        steps = []
        for i in range(2, 5):
            opt = [(freq(z, order[j], order[i]), j)
                   for j in range(1, i) if full(order[j], order[i])]
            if not opt:
                break
            steps.append(min(opt))
        if len(steps) == 3:
            r, e = zip(*steps)
            choices.append((max(r), sum(r), r, order, e))
    _, _, overlaps, order, edges = min(choices)
    assert all(1 <= d-k <= 4 for k in overlaps)
    return overlaps, order, edges


def match_five(blocks, d):
    overlaps, order, edges = best_order(blocks, d)
    expected = {}
    for m in (4, 5):
        need = [mask(e) for e in combinations(order[:m], 2)]
        expected[m] = sorted(mask(j for j, e in enumerate(need) if any(r & e == e for r in B))
                             for B in blocks)
    counts = Counter()

    def extend(roots, scales, equal):
        m = len(roots)+1
        assert m < 5, "a realizable five-head layout survived"
        j = edges[m-2]
        for b, coeff, shared in neighbors(roots[j-1], overlaps[m-2]):
            counts[m+1] += 1
            z = scales[j-1]*coeff % P
            val = tuple(z*x % P for x in values(b))
            more = {**equal, (0,m): b, (j,m): shared}
            for i in range(1, m):
                if i != j:
                    vals = values(roots[i-1])
                    more[i,m] = mask(k for k, x in enumerate(val) if x == vals[k]*scales[i-1] % P)
            got = sorted(mask(k for k,e in enumerate(combinations(range(m+1),2))
                              if more[e] & (1 << i)) for i in range(16))
            if got == expected[m+1]:
                extend(roots+(b,), scales+(z,), more)

    for z in subsets(ALL, d):
        if normalize(z)[0] != z:
            continue
        for a, c, t in neighbors(z, overlaps[0]):
            extend((z,a), (1,c), {(0,1):z, (0,2):a, (1,2):t})
    return counts


def five_check():
    weights = weight_tables()
    for d in range(8):
        good = survivors(d, weights)
        counts = Counter()
        for shape in good:
            counts.update(match_five(shape, d))
        if counts:
            print("Interpolation extensions", sorted(counts.items()))


def four_check():
    # Prices at the intersections of the local choice boundaries.
    lines = {(1,0,0),(0,1,0)}
    types = ((3,2),(2,2),(2,3),(1,4))
    for b, m in types:
        lines.update(((m-1,0,b), (1,1,4-b), (m,1,4)))
    prices = []
    for (a,b,c),(d,e,f) in combinations(sorted(lines),2):
        den = a*e-b*d
        if den == 0:
            continue
        u = Fraction(c*e-b*f, den)
        v = Fraction(a*f-c*d, den)
        if min(u,v) >= 0:
            prices.append((u,v,[max(i+u,j*u,4-v) for i,j in types]))
    left = []
    for d in range(8):
        for T3,T2,P1 in product(range(17), repeat=3):
            A = 16-T3-T2-P1
            if A < 0 or 3*T3+2*T2+P1 > 6*d:
                continue
            if T2 and T3+2 > 2*d:
                continue
            shape = T3,T2,P1,A
            if any(SCALE*sum(x*y for x,y in zip(shape,price)) + v*((8-d)*SCALE-2)
                   - u*(N+1-POOR) < 4*(T-2) for u,v,price in prices):
                continue
            for part in combinations_with_replacement(range(d+1),4):
                if sum(part)==T3 and part[2]+part[3]<=d:
                    left.append((d,shape,part))
    exp = [(6,(11,0,j,5-j),(2,3,3,3)) for j in (2,3)]
    exp += [(6,(12,0,0,4),(3,3,3,3))]
    exp += [(7,(13,0,j,3-j),(3,3,3,4)) for j in (1,2,3)]
    exp += [(7,(12,j,3-j,1),part)
            for j in range(4) for part in ((2,3,3,4),(3,3,3,3))]
    assert sorted(left) == sorted(exp)
    print("Four-head shapes after incidence prices", len(left))


def sextic():
    """Four omission blocks of sizes (3,2,3,3) or (3,3,3,3)."""
    seen = Counter()
    for T0 in subsets(ALL,3):
        if normalize(T0)[0] != T0:
            continue
        x,y,z = tuple(bits(T0))
        den = pow(X[y]-X[x], -1, P)
        for size in (2,3):
            other = list(subsets(ALL ^ T0, 3))
            for a in subsets(ALL ^ T0, size):
                options = []
                for b in other:
                    if a & b:
                        continue
                    u,v,h = [values(b)[i]*inverse(a)[i] % P for i in (x,y,z)]
                    slope = (v-u)*den % P
                    if size==3 and slope:
                        continue
                    if (u+slope*(X[z]-X[x])-h) % P == 0:
                        options.append((b,u,slope))
                for (b,u,m),(c,v,n) in combinations(options,2):
                    if b & c:
                        continue
                    assert size==2, "four full cubic fibers"
                    extra = 0
                    for i in bits(ALL ^ T0 ^ a ^ b ^ c):
                        h = X[i]-X[x]
                        vals = {0, inverse(a)[i], (u+m*h)*inverse(b)[i] % P,
                                (v+n*h)*inverse(c)[i] % P}
                        extra += len(vals)<4
                    seen[extra] += 1
    assert seen == {0:37, 1:12}
    print("Sextics by number of additional pair sites",sorted(seen.items()))


def septic():
    """Four omission blocks of sizes (4,3,3,3)."""
    orbits = pairs = 0
    for T0 in subsets(ALL,4):
        if normalize(T0)[0] != T0:
            continue
        orbits += 1
        nodes = tuple(bits(T0))
        weights = tuple(pow(prod(X[i]-X[j] for j in nodes if i!=j),-1,P) for i in nodes)
        choices = list(subsets(ALL ^ T0,3))
        table = {b:tuple(values(b)[i] for i in nodes) for b in choices}
        for a in choices:
            scale = tuple(weights[j]*inverse(a)[i] % P for j,i in enumerate(nodes))
            u = tuple(t*X[i] % P for t,i in zip(scale,nodes))
            v = tuple(t*X[i] % P for t,i in zip(u,nodes))
            by_line = {}
            for b in choices:
                if a & b:
                    continue
                q = table[b]
                h0,h1,h2 = (sum(r*s for r,s in zip(row,q)) % P for row in (scale,u,v))
                if (h0*h2-h1*h1) % P:
                    continue
                pairs += 1
                assert h0 or h1 or h2
                key = h1*pow(h0,-1,P) % P if h0 else None
                before = by_line.setdefault(key,[])
                assert all(t & b for t in before), "compatible disjoint triple"
                before.append(b)
    print("Septic four-set orbits",orbits,"ordered singular pairs",pairs)
    assert (orbits,pairs)==(72,2244)


def run():
    assert X[8] == P-1 and len(set(X))==16
    sampling()
    five_check()
    four_check()
    sextic()
    septic()
    print("All quotient tests passed.")


if __name__ == "__main__":
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    run()
