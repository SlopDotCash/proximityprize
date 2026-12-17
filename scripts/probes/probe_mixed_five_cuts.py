#!/usr/bin/env python3
"""Independent finite checks for mixed-five-cuts.md (#4783).

Generic rank assertions use the written proofs. These computations verify
the numerical implications and special controls, with no generic inference
from small examples.
"""
import argparse
from itertools import combinations, product
from math import comb, prod

from probe_pp26_castelnuovo import BLS, PAIRS, basis, kernel, mul, nodal, product_basis

B = BLS >> 128
SPLITS = range(55, 80)
SEEDS = {
    'base': {},
    'nine': {(3, 3): 9},
    'twelve': {(4, 3): 12},
    'symmetric': {(4, 3): 12, (3, 4): 12},
    '22': {(5, 5): 22},
    '23': {(5, 5): 23},
    'pair': {(5, 5): 22, (5, 3): 15},
    'full': {(5, 5): 22, (4, 5): 20},
    'both': {(5, 5): 21, (4, 5): 19, (5, 4): 19},
}
PEAKS = {
    'nine': 289661301575787650856223455891044407315,
    'twelve': 246413452675512470046284770939236626785,
    'symmetric': 225574069702023862513151050866086619160,
    '22': 175369318505947579922841130463055561367,
    '23': 129189667602752608204275745688943347416,
    'pair': 152772334474804874410932324422610352216,
    'full': 148769184416014610362970619411104392567,
    'both': 148352499367414114174312217059403622997,
}


def closure(r, m, seeds, p=8, q=12):
    """Least simultaneous lower profile on this particular rectangle."""
    L = [[i+j-1 for j in range(m+1)] for i in range(r+1)]
    for i in range(1, r+1):
        L[i][2] = i+min(i, q)
    for j in range(1, m+1):
        L[2][j] = j+min(j, p)
    for (i, j), v in seeds.items():
        L[i][j] = max(L[i][j], v)
    changed = True
    while changed:
        changed = False
        for i in range(2, r+1):
            for j in range(2, m+1):
                v = max(L[i][j], L[i-1][j]+1, L[i][j-1]+1)
                if i < r:
                    v = max(v, (L[i-1][j]+L[i+1][j]+1)//2)
                if j < m:
                    v = max(v, (L[i][j-1]+L[i][j+1]+1)//2)
                assert v <= i*j
                if v > L[i][j]:
                    changed = True
                    L[i][j] = v
    assert all(L[2][j] == j+min(j, p) for j in range(1, m+1))
    assert all(L[i][2] == i+min(i, q) for i in range(1, r+1))
    return L


def price(r, m, L, graded=False, width=8):
    """Compare total, degree-by-degree, and unrolled lattice path counts."""
    F = [sum(range(j, 0, -width)) for j in range(m+1)]
    w = [list(range(j, 0, -width)) for j in range(m+1)]
    edge = sum(comb(r+m-2-width*a, r-1) for a in range((m+width-1)//width))
    assert L[2][m]-m in (width, width+1)
    if L[2][m] == m+width+1:
        # The secant gain strengthens degree one only.
        for j in range(width+1, m+1):
            w[j][1] -= 1
            F[j] -= 1
        edge -= comb(r+m-width-3, r-2)
    paid = 0
    for i in range(3, r+1):
        for j in range(2, m+1):
            cost = L[i][j]-L[i-1][j]-1
            assert cost >= 0
            F[j] += F[j-1]-cost
            paid += cost * comb(r+m-i-j, r-i)
            if graded:
                left, below = w[j], w[j-1]
                w[j] = [j, i*j-L[i][j]]
                for a in range(2, max(len(left), len(below)+1)):
                    w[j].append((left[a] if a < len(left) else 0) +
                                (below[a-1] if a <= len(below) else 0))
                assert len(w[j]) <= j and sum(w[j]) == F[j]
    assert edge-paid == F[m]
    return F[m]


def independent_paths(r, mode):
    """Replay the compressed charges in Lean. Check both edge and tail indices."""
    def c(i, j):
        return comb(135-i-j, r-i)

    def t(i, j):
        return comb(136-i-j, r-i+1)

    edge = sum(comb(133-8*a, r-1) for a in range(10))
    if mode == 'twelve':
        return (edge-t(3, 2)-t(3, 3)+t(3, 8)-t(4, 2)-t(4, 3)+t(4, 7)-t(5, 2)-t(6, 2)
                -sum(t(i, 2)-t(i, 13-i) for i in range(7, 11))-c(11, 2)-c(12, 2))
    if mode == 'final':
        return (edge-comb(124, r-2)-t(3, 2)-t(3, 3)+t(3, 9)-t(3, 4)+t(3, 8)
                -t(4, 2)-c(4, 3)-t(5, 2)-t(6, 2)-t(7, 2)
                -sum(t(i, 2)-t(i, 15-i) for i in range(8, 12))-sum(c(i, 2) for i in range(12, 15)))
    a = c(3, 2)+2*t(3, 3)+t(3, 4)-t(3, 8)
    b = c(4, 2)+2*t(4, 3)+c(4, 4)+c(4, 5)
    d = sum(c(i, 2) for i in range(6, 13))+sum(c(i, 3) for i in range(6, 10))+c(6, 4)
    if mode in ('23', 'pair'):
        a += t(3, 5) if mode == '23' else 0
        b += c(4, 6)
        f = c(5, 2)+2*t(5, 3)+c(5, 5)
        d += c(7, 4)
    else:
        assert mode in ('full', 'both')
        a += t(3, 5)-t(3, 7)
        f = t(5, 2)
        if mode == 'full':
            a += t(3, 7)
            b += c(4, 5)+c(4, 6)
            d += c(10, 3)+c(7, 4)+c(8, 4)
        else:
            f += c(5, 3)+c(5, 4)
    return edge-a-b-f-d


def fibre():
    """Maximum over all current ranks a <= 3 on the U side."""
    T = {}
    for i in range(1, 80):
        for j in range(1, 81):
            T[i, j] = comb(i+j-1, i)
            if i > 3 and j > 30:
                T[i, j] = max(
                    T[i-a, j]+sum(T[i-b, j-1] for b in range(a-1))+T[i-a+1, j-2]
                    for a in range(1, 4))
                assert T[i, j] <= comb(i+j-1, i)
    peak = max((T[r, 135-r], r) for r in SPLITS)
    assert peak == (97380146815413768636670825659500523483, 66) and peak[0] < B
    print('rank-three fibre', *peak)


def subfield():
    """Codimension-one proper-field lines and the ternary product test."""
    C133 = 152898657406538036626065937717686053889
    full, chart, triples = [], [], []
    for r in range(61, 74):
        m = 135-r
        # Every positive increment before exhaustion is >=2 until step ten.
        w = sum(comb(r+a-3, a)*max(0, m-a-min(a, 9)) for a in range(m))
        full.append((m*w, r))
        for b in range(1, 9):
            # b charts, m+1 slicing dimensions. The first r-1 equations
            # are linear in the high-weight variables after projection.
            den = 7**(m-b+r-1)
            num = b*(m+1)*8**(r-1)*14**m
            assert num < (B-C133)*den
            chart.append((num//den, r, b))
    assert max(full) == (109497850402454963281427176645601009472, 63)
    assert max(chart) == (197093394029010024744980753742328248, 61, 8)
    assert max(full)[0] < B
    for s in SPLITS:
        triples.append((comb(142, s)//comb(s+2, 2), s))
    assert max(triples) == (143765831240169598872748338722085158787, 70)
    assert max(triples)[0] < B
    for a in range(52, 78):
        assert (a+3)**5 < a**4*(a+17)
        assert (a+2)**2 < a*(a+5)
    print('line/weighted charts/quadratic products', max(full), max(chart), max(triples))


def transpose():
    """Use a second locator condition while four spare dimensions remain."""
    T = {}
    for i in range(1, 74):
        for j in range(1, 75):
            for b in range(5):
                if i <= 2 or j <= 10 or not b:
                    T[i, j, b] = comb(i+j-1, i)
                else:
                    T[i, j, b] = max(
                        T[i-1, j, b]+T[i, j-2, b-1],
                        T[i-2, j, b]+T[i, j-1, b]+T[i-1, j-2, b-1])
    peak = max((T[r, 135-r, 4], r) for r in range(62, 73))
    assert peak == (95067645057532223697405143635195663305, 65) and peak[0] < B
    C133 = 150469827954098399851709981857327777419
    charts = []
    widened = []
    for r in range(62, 73):
        s, m = 134-r, 135-r
        passes = min(comb(137, r)//(r+1), comb(137, s)//(s+1)) > B
        assert passes == (66 <= r <= 68)
        if not (63 <= r <= 71):
            continue
        for b in range(1, 4):
            den = 52**r * 27**(m-b)
            num = 55**r * sum(27**k * 79**(m-1-k) for k in range(m))
            inside = min(C133, comb(133-b, r-1))
            assert num < (B-inside)*den
            widened.append((num//den+inside, r, b))
            if passes:
                assert num < (B-C133)*den
                charts.append((num//den, r, b))
    assert max(charts) == (2280207383580213067568502445396394410, 66, 3)
    print('transpose fibre/charts/any U growth two', peak, max(charts), max(widened))


def enumerate_profiles():
    """Filter all six free nullities, tightening the pencils to nine/fourteen."""
    seeds = SEEDS['symmetric']
    keys = ((3, 5), (4, 4), (4, 5), (5, 3), (5, 4), (5, 5))
    allowed = []
    for r in SPLITS:
        m = 135-r
        L = closure(r, m, seeds, 9, 14)
        value = price(r, m, L, graded=True)
        assert L[3][6] >= 16
        assert value == independent_paths(r, 'final')
        assert (value > B) == (63 <= r <= 71)
    L = closure(67, 68, seeds, 9, 14)
    for values in product(*(range(i*j-L[i][j]+1) for i, j in keys)):
        k = {(i, j): 0 for i in range(1, 6) for j in range(1, 6)}
        k.update(zip(keys, values))
        for i, j in keys:
            n = k[i, j]
            u, v, w = k[i-1, j], k[i, j-1], k[i-1, j-1]
            if 2*u > n+k[i-2, j] or 2*v > n+k[i, j-2]:
                break
            if n and not (u+v-w+1 <= n <= (n-u)*(n-v)):
                break
        else:
            allowed.append(k)
    assert len(allowed) == 148
    checks = []
    for k in allowed:
        if k[5, 5] < 4:
            continue
        targets = {(i, j): i*j-k[i, j] for i, j in k}
        # Rebuild each actual rectangle without assuming a balanced maximum.
        splits = []
        for r in range(62, 72):
            m = 135-r
            L = closure(r, m, targets, 9, 14)
            if any(L[i][j] != v for (i, j), v in targets.items()):
                continue
            cost = price(r, m, L)
            if cost > B:
                splits.append(r)
        if splits:
            name = ''.join(str(k[v]) for v in keys)
            assert splits == list(range(splits[0], splits[-1]+1))
            checks.append((name, splits[0], splits[-1]))
    print('profiles', checks)
    assert checks == [
        ('001124', 66, 68), ('002025', 66, 68), ('002125', 65, 69), ('012024', 67, 67),
        ('012025', 65, 69), ('012135', 64, 70), ('013036', 64, 69), ('013136', 64, 70),
        ('102014', 67, 67), ('102015', 65, 68), ('102025', 65, 69), ('102125', 64, 70),
        ('113025', 64, 69), ('113036', 64, 70), ('113136', 63, 70), ('124147', 63, 71),
    ]
    assert sum(hi-lo+1 for _, lo, hi in checks) == 84
    final = [(s, lo, hi) for s, lo, hi in checks if not (s[0] == '1' and s[2] == '2')]
    assert len(final) == 12 and sum(hi-lo+1 for _, lo, hi in final) == 67
    print('after unrestricted U growth-two exclusion', final)
    # The (3,5) argument removes all remaining strings starting in 1.
    # k >= 11 is a single conservative class for the last test.
    last = {}
    for name, lo, hi in final:
        if name[0] != '0':
            continue
        targets = {(i, j): i*j for i in range(1, 6) for j in range(1, 6)}
        targets.update({v: v[0]*v[1]-int(c) for v, c in zip(keys, name)})
        by_split = {}
        for r in range(lo, hi+1):
            m, s = 135-r, 134-r
            kmin = next(k for k in range(7, 25) if comb(140+k, s) > B*comb(s+3, 3))
            for k in range(kmin, 12):
                q = max(14, 25-k)
                L = closure(r, m, targets, k+2, q)
                if any(L[i][j] != v for (i, j), v in targets.items()):
                    continue
                if price(r, m, L, graded=True, width=k+1) > B:
                    by_split.setdefault(r, []).append(k)
        if by_split:
            last[name] = by_split
    assert {s: list(v) for s, v in last.items()} == {
        '001124': [67], '002125': [66, 67, 68], '012025': [67],
        '012135': list(range(64, 70)), '013036': list(range(64, 70)),
        '013136': list(range(64, 71)),
    }
    print('after (3,5) and five-site omissions', last)
    for name in ('001124', '002125'):
        targets = {(i, j): i*j for i in range(1, 6) for j in range(1, 6)}
        targets.update({v: v[0]*v[1]-int(c) for v, c in zip(keys, name)})
        corrected = []
        for r, classes in last[name].items():
            m = 135-r
            assert 4*((m-1)//2)-(m-1) >= 60
            for k in classes:
                L = closure(r, m, targets, k+2, 60)
                if any(L[i][j] != v for (i, j), v in targets.items()):
                    continue
                value = price(r, m, L, graded=True, width=k+1)
                paths = comb(126, r-5)
                corrected.append((value-paths, r, k))
        assert max(corrected)[0] < B
        print('after W2 exclusion', name, max(corrected))
    assert last['012025'] == {67: [8]}
    assert 4*((67-1)//3) > 67-1+8
    targets = {(i, j): i*j for i in range(1, 6) for j in range(1, 6)}
    targets.update({v: v[0]*v[1]-int(c) for v, c in zip(keys, '012135')})
    for r in last['012135']:
        L = closure(r, 135-r, targets, 9, 14)
        assert L[6][4] >= 19 and L[6][3] >= 16
    fibres, charts = [], []
    for r in range(64, 71):
        m = 135-r
        fibres.append((sum(comb(r+a-4, a)*max(0, m-a-min(a, 8))*comb(m-a+1, 2)
                           for a in range(m)), r))
        for b in range(1, 8):
            charts.append((b*(m+2)*8**(r-2)*14**(m+1)//7**(m-b+r-2), r, b))
    assert max(fibres) == (102648954184670236845469855346194324732, 64)
    assert max(charts) == (54810734339496121167175600088342712, 64, 7)
    assert max(fibres)[0] < B and max(charts)[0]+152898657406538036626065937717686053889 < B

    # Concurrent hyperplane in the final two profiles.
    for name in ('013036', '013136'):
        targets = {(i, j): i*j for i in range(1, 6) for j in range(1, 6)}
        targets.update({v: v[0]*v[1]-int(c) for v, c in zip(keys, name)})
        for r in last[name]:
            L = closure(r, 135-r, targets, 9, 14)
            assert L[6][4] >= 19 and L[6][5] >= 21
            a, t = 3+2*(r-5), 6+3*(r-5)
            assert 2*a-t == r-5 and 4*r-t == r+9
    for a in range(22, 71):
        assert (a+3)**2 < a*(a+7)
    cap = max((comb(144, r)//comb(r+3, 3), r) for r in range(64, 71))
    assert cap == (22521536900824953568599406036565687921, 70) and cap[0] < B
    print('concurrent cubic enlargement', cap)


def compare():
    for mode, seeds in SEEDS.items():
        rows = []
        for r in SPLITS:
            m = 135-r
            L = closure(r, m, seeds)
            value = price(r, m, L, graded=True)
            if mode in ('23', 'pair', 'full', 'both'):
                assert value == independent_paths(r, mode) < B
            if mode == 'twelve':
                assert value == independent_paths(r, mode)
                assert (value > B) == (62 <= r <= 72)
            if mode == 'nine':
                assert L[3][4:6] == [11, 13] and L[4][3:6] == [11, 13, 15]
                assert L[5][3:5] == [13, 15]
            rows.append((value, r))
        peak = max(rows)
        if mode in PEAKS:
            assert peak == (PEAKS[mode], 67)
        print(mode, *peak, 'unexcluded', [r for value, r in rows if value > B])
        if mode in ('nine', 'twelve'):
            print('split caps', mode, rows)
    assert PEAKS['22'] > B
    L = closure(67, 68, SEEDS['22'])
    wins = []
    for i in range(3, 6):
        for j in range(3, 6):
            v = L[i][j]+1
            if v > i*j or (i, j) == (5, 5):
                continue
            x = price(67, 68, closure(67, 68, {(5, 5): 22, (i, j): v}))
            print('extra unit at balanced split', i, j, v, x)
            if x <= B:
                wins.append((i+j, i, j, v))
    assert min(wins) == (8, 5, 3, 15)


def loc(T, p):
    f = [1]
    for x in T:
        f = mul(f, [-x, 1], p)
    return f


def cut(U, z, p):
    if not z:
        return U
    equations = [[sum(c*pow(x, j, p) for j, c in enumerate(f)) % p for f in U] for x in z]
    return [[sum(a*b for a, b in zip(v, col)) % p for col in zip(*U)]
            for v in kernel(equations, p)]


def controls():
    p = BLS
    cu, cv = tuple(range(10, 73)), tuple(range(100, 165))
    u = nodal(4, PAIRS[:2], cu, p)
    v = nodal(5, PAIRS, cv, p)
    v4 = nodal(6, PAIRS, cv[:-1], p)
    assert (len(product_basis(u, v, p)), len(product_basis(u, v4, p))) == (8, 9)

    def cusp(b, z):
        d = b + len(z) + 4
        U = [[int(i == j) for i in range(d+1)] for j in (0, *range(b+1, d+1))]
        return cut(U, z, p)

    u, v = cusp(7, cu[:-1]), cusp(11, cv[:-2])
    assert len(u) == len(v) == 5
    cusp_rank = len(product_basis(u, v, p))
    assert cusp_rank <= 16

    # Actual small common word. Product-one supports realize the marked lists.
    p, n, k = 97, 16, 6
    xs = tuple(pow(5, 6*i, p) for i in range(n))
    fs, ls = [], []
    for T in combinations(xs, k+1):
        if prod(T) % p != 1:
            continue
        f = [(-x) % p for x in loc(T, p)[1:-1]]
        L = loc(set(xs)-set(T), p)
        H = mul(f, L, p)
        assert len(H) < n
        for x in xs:
            w = (x**k - pow(x, -1, p)) % p
            fx, lx, hx = (sum(c*x**j for j, c in enumerate(g)) % p for g in (f, L, H))
            assert (fx == w) == (x in T) and hx == w*lx % p
        fs.append(f)
        ls.append(L)
    assert len(set(map(tuple, fs))) == len(fs)
    U = basis([[a-b for a, b in zip(f, fs[0])] for f in fs], p)
    V = basis(ls, p)
    u = cut(U, range(2, 2+len(U)-5), p)
    v = cut(V, range(20, 20+len(V)-5), p)
    assert len(u) == len(v) == 5
    observed = len(product_basis(u, v, p))
    print('nodal 8/9, cusp', cusp_rank, 'marked', len(fs), len(U), len(V), observed)


if __name__ == '__main__':
    argparse.ArgumentParser(description=__doc__).parse_args()
    if not __debug__:
        raise SystemExit('run without -O')
    compare()
    subfield()
    transpose()
    enumerate_profiles()
    fibre()
    controls()
