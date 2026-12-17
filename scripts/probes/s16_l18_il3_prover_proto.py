#!/usr/bin/env python3
"""Lane 18: Python prototype of the Lean prover in
ArkLib/Research/ProximityGap/Frontier/_S16L18InvolutionLemmaThree.lean (same algorithm, same
pivot rule), used to size the kernel computation and to produce the coset data.

Forms are tuples of 9 ints (a0..a7, c) meaning sum a_i e_i + c*u = 0 in the exponent group,
u = n/16, 16u = 0, 8u != 0.  Stage A: the twelve monomials of the involution determinant can
cancel in pairs only on a coincidence or on one of the sixteen maximal cosets (taken from
s16_l18_polygon_concurrency.py).  Stage B: two cosets on chords (0,1,2) and (0,1,3) force a
coincidence, two chords with equal product, or two diameters.  Output: tree sizes, and the coset
systems in _out_s16_l18_il3_cosets.json.  The Lean file does not trust this script: both stages
are re-run by the kernel (`stageA_check`, `stageB_check`)."""
import sys, io, contextlib
sys.setrecursionlimit(100000)

def sub(q, r): return tuple(x - y for x, y in zip(q, r))
def smul(k, q): return tuple(k * x for x in q)
def form_zero(q): return all(x == 0 for x in q[:8])

def reduce(basis, q):
    for (v, row) in basis:
        k = q[v]
        if k:
            d = row[v]
            q = sub(smul(d, q), smul(k, row))
    return q

def unit_var(q):
    for v in range(8):
        if q[v] == 1 or q[v] == -1:
            return v
    for v in range(8):
        if q[v] % 2:
            return v
    return None

def insert(basis, q, v):
    d = q[v]
    nb = []
    for (w, row) in basis:
        k = row[v]
        nb.append((w, sub(smul(d, row), smul(k, q)) if k else row))
    nb.append((v, q))
    return nb

class Stats:
    nodes = 0; maxdepth = 0; fail = None; leaves = 0; maxcoef = 0

def goal_closed(basis, goals):
    for gi, g in enumerate(goals):
        ok = True
        for q in g:
            r = reduce(basis, q)
            if not (form_zero(r) and r[8] % 16 == 0):
                ok = False; break
        if ok:
            return gi
    return None

def prove(basis, pending, terms, goals, early, st, depth=0, trace=None):
    st.nodes += 1
    st.maxdepth = max(st.maxdepth, depth)
    if pending:
        q = pending[0]; qs = pending[1:]
        r = reduce(basis, q)
        if form_zero(r):
            if r[8] % 16 == 0:
                return prove(basis, qs, terms, goals, early, st, depth + 1)
            return True
        v = unit_var(r)
        if v is not None:
            nb = insert(basis, r, v)
            st.maxcoef = max(st.maxcoef, max(abs(x) for _, row in nb for x in row))
            if goal_closed(nb, early) is not None:
                return True
            return prove(nb, qs, terms, goals, early, st, depth + 1)
        if all(x % 2 == 0 for x in r[:8]):
            if r[8] % 2:
                st.fail = ('odd const', r); return False
            h = tuple(x // 2 for x in r)
            h8 = h[:8] + (h[8] + 8,)
            return prove(basis, (h,) + qs, terms, goals, early, st, depth + 1) and \
                   prove(basis, (h8,) + qs, terms, goals, early, st, depth + 1)
        st.fail = ('no unit', r); return False
    if not terms:
        st.leaves += 1
        g = goal_closed(basis, goals)
        if g is None:
            st.fail = ('open leaf', basis); return False
        if trace is not None:
            trace[g] = trace.get(g, 0) + 1
        return True
    t0 = terms[0]; rest = terms[1:]
    for j in range(len(rest)):
        eq = sub(sub(rest[j], t0), (0,) * 8 + (8,))
        if not prove(basis, (eq,), rest[:j] + rest[j + 1:], goals, early, st, depth + 1):
            return False
    return True

def V(d, c=0):
    q = [0] * 9
    for k, x in d.items(): q[k] = x
    q[8] = c
    return tuple(q)

def delta_terms(vs):
    a1, b1, a2, b2, a3, b3 = vs
    A = [(a1, b1), (a2, b2), (a3, b3)]
    def T(i, x, c):
        d = {}
        for y in (A[i][0], A[i][1], x):
            d[y] = d.get(y, 0) + 1
        return V(d, c)
    plus = [T(0, a3, 0), T(0, b3, 0), T(1, a1, 0), T(1, b1, 0), T(2, a2, 0), T(2, b2, 0)]
    minus = [T(0, a2, 8), T(0, b2, 8), T(1, a3, 8), T(1, b3, 8), T(2, a1, 8), T(2, b1, 8)]
    return plus + minus

def coinc(nv):
    return [[V({a: 1, b: -1})] for a in range(nv) for b in range(a + 1, nv)]

if __name__ == '__main__':
    import s16_l18_polygon_concurrency as pc
    from s16_l18_torsion_lib import coset_to_system
    pc.XCHECK = ()
    with contextlib.redirect_stdout(io.StringIO()):
        mx = pc.classify()
    cosets = []
    for k in mx:
        rows, rhs, S = coset_to_system(k, pc.M6)
        assert 2 ** S <= 16
        cosets.append([tuple(r) + (0, 0) + ((-t * (16 // 2 ** S)) % 16,) for r, t in zip(rows, rhs)])
    # sanity: equation convention  rows.e = rhs * N/2^S   ->  rows.e - rhs*(16/2^S) u = 0
    for order in ('default', 'interleave'):
        terms = delta_terms(range(6))
        if order == 'interleave':
            terms = [t for pr in zip(terms[:6], terms[6:]) for t in pr]
        st = Stats(); tr = {}
        ok = prove([], (), tuple(terms), coinc(6) + cosets, coinc(6), st, trace=tr)
        print('stage A', order, ok, 'nodes', st.nodes, 'leaves', st.leaves, 'maxdepth', st.maxdepth, 'maxcoef', st.maxcoef, st.fail if not ok else '', sorted(tr.items()))
    # stage B
    emb2 = [0, 1, 2, 3, 6, 7]
    def remap(q):
        r = [0] * 9
        for i in range(6): r[emb2[i]] = q[i]
        r[8] = q[8]
        return tuple(r)
    prods = [(0, 1), (2, 3), (4, 5), (6, 7)]
    eqprod = [[V({prods[x][0]: 1, prods[x][1]: 1, prods[y][0]: -1, prods[y][1]: -1})] for x in range(4) for y in range(x + 1, 4)]
    twodia = [[V({prods[x][0]: 1, prods[x][1]: -1}, 8), V({prods[y][0]: 1, prods[y][1]: -1}, 8)] for x in range(4) for y in range(x + 1, 4)]
    goalsB = coinc(8) + eqprod + twodia
    tot = 0; mxn = 0; allok = True
    for i, ci in enumerate(cosets):
        for j, cj in enumerate(cosets):
            st = Stats()
            ok = prove([], tuple(ci) + tuple(remap(q) for q in cj), (), goalsB, coinc(8), st)
            tot += st.nodes; mxn = max(mxn, st.nodes)
            if not ok:
                allok = False
                print('stage B fail', i, j, st.fail)
    print('stage B all ok', allok, 'total nodes', tot, 'max nodes', mxn)
    import json
    json.dump(cosets, open('_out_s16_l18_il3_cosets.json', 'w'))
