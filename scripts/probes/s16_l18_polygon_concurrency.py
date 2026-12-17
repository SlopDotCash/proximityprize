#!/usr/bin/env python3
"""Lane 18: complete classification of concurrent chord triples of the regular 2^v-gon
(= MDS(3) violations of the dimension-three Reed-Solomon code on mu_{2^v}, characteristic 0),
uniformly in v, and proof of the involution lemma IL_3 for every 2-power.

Three pairwise-disjoint pairs {a1,b1},{a2,b2},{a3,b3} of n-th roots of unity are 'in involution'
(the three secants of the conic through (1:x:x^2) are concurrent; arXiv 2612.07795 Lemma 2.5/2.6) iff
   Delta0 = (a1-b2)(a2-b3)(a3-b1) - (a1-b3)(a2-b1)(a3-b2) = 0 ,
a signed sum of 12 monomials of degree 3.  For n = 2^v this vanishes iff the 12 terms cancel in
pairs (see s16_l18_torsion_lib.py), so the zero set is a finite union of torsion cosets that we
enumerate exactly and uniformly in n.

Usage:  python3 s16_l18_polygon_concurrency.py classify      # families + brute-force cross-check
        python3 s16_l18_polygon_concurrency.py il3           # four concurrent chords
"""
import sys, itertools, os
from collections import Counter, defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from s16_l18_torsion_lib import (solve_uniform, canon_coset, coset_contains_form, coset_points,
                                 coset_subset, coset_to_system)

M6 = 6
XCHECK = (16, 32)
NAMES = ['a1', 'b1', 'a2', 'b2', 'a3', 'b3']


def delta_terms():
    """the 12 signed monomials of Delta0 as (sign, exponent-vector in Z^6)."""
    a1, b1, a2, b2, a3, b3 = range(6)
    terms = Counter()

    def expand(factors, sgn):
        for choice in itertools.product(*factors):
            s = sgn
            v = [0] * 6
            for (c, idx) in choice:
                s *= c
                v[idx] += 1
            terms[tuple(v)] += s
    expand([[(1, a1), (-1, b2)], [(1, a2), (-1, b3)], [(1, a3), (-1, b1)]], 1)
    expand([[(1, a1), (-1, b3)], [(1, a2), (-1, b1)], [(1, a3), (-1, b2)]], -1)
    out = [(s, v) for v, s in terms.items() if s != 0]
    assert all(abs(s) == 1 for s, _ in out)
    return out


def perfect_matchings(idx):
    if not idx:
        yield []
        return
    a = idx[0]
    for i in range(1, len(idx)):
        b = idx[i]
        rest = idx[1:i] + idx[i + 1:]
        for mt in perfect_matchings(rest):
            yield [(a, b)] + mt


def all_cosets(terms, m):
    """all uniform cosets arising from perfect matchings of the signed terms."""
    keys = {}
    Smax = 0
    nm = 0
    for mt in perfect_matchings(list(range(len(terms)))):
        nm += 1
        rows, tau = [], []
        for (i, j) in mt:
            (si, vi), (sj, vj) = terms[i], terms[j]
            rows.append([x - y for x, y in zip(vi, vj)])
            tau.append(0 if si == -sj else 1)
        res = solve_uniform(rows, tau)
        if res is None:
            continue
        S, B, W = res
        Smax = max(Smax, S)
        for w in W:
            keys.setdefault(canon_coset(S, B, w, m), mt)
    return keys, Smax, nm


def forced_coincidence(key, m, pairs=None):
    """some two of the m points coincide identically on the coset."""
    for i in range(m):
        for j in range(i + 1, m):
            form = [0] * m
            form[i], form[j] = 1, -1
            if coset_contains_form(key, form, 0, 0, m):
                return (i, j)
    return None


def maximal(keys, m):
    ks = sorted(keys, key=lambda k: (-len(k[0]), k[1], k))
    out = []
    for k in ks:
        if not any(coset_subset(k, K, m) for K in out):
            out.append(k)
    return out


# symmetry group acting on labelled triples: S_3 on chords, swap within chords (order 48)
def label_group():
    G = []
    for perm in itertools.permutations(range(3)):
        for sw in itertools.product((0, 1), repeat=3):
            g = []
            for c in range(3):
                src = perm[c]
                pr = [2 * src, 2 * src + 1]
                if sw[c]:
                    pr.reverse()
                g += pr
            G.append(tuple(g))  # new position i takes old coordinate g[i]
    return G


def act_perm(key, g, m):
    basis, S, w = key
    B = [[b[g[i]] for i in range(m)] for b in basis]
    W = [w[g[i]] for i in range(m)]
    return canon_coset(S, B, W, m)


def act_neg(key, m):
    basis, S, w = key
    return canon_coset(S, [list(b) for b in basis], [-x for x in w], m)


def describe(key, m, names):
    rows, rhs, S = coset_to_system(key, m)
    parts = []
    for row, r in zip(rows, rhs):
        lhs = ' '.join(('%+d*%s' % (c, nme)) if abs(c) != 1 else ('%s%s' % ('+' if c > 0 else '-', nme))
                       for c, nme in zip(row, names) if c)
        parts.append('%s = %s' % (lhs, ('%d*n/%d' % (r, 2 ** S)) if r else '0'))
    return '{ ' + ' ; '.join(parts) + ' }  (dim %d, S=%d)' % (len(key[0]), key[1])


def geometric_type(key, m):
    """name the known symmetric families; exponents e: a_i = zeta^{e_i}."""
    def holds(form, num, S):
        return coset_contains_form(key, form, num, S, m)
    prod_eq = holds([1, 1, -1, -1, 0, 0], 0, 0) and holds([1, 1, 0, 0, -1, -1], 0, 0)
    diam = [holds([(1 if i == 2 * c else -1 if i == 2 * c + 1 else 0) for i in range(6)], 1, 1) for c in range(3)]
    if prod_eq:
        return 'P (parallel: equal products; involution x -> c/x)'
    if all(diam):
        return 'D (three diameters; involution x -> -x)'
    for c in range(3):
        if diam[c]:
            o = [x for x in range(3) if x != c]
            # mirror in the diameter through a_c:  x -> a_c^2 / x maps chord o0 onto chord o1
            for sw in (0, 1):
                u0, u1 = 2 * o[0], 2 * o[0] + 1
                v0, v1 = (2 * o[1], 2 * o[1] + 1) if not sw else (2 * o[1] + 1, 2 * o[1])
                f1 = [0] * 6; f1[u0] += 1; f1[v0] += 1; f1[2 * c] -= 2
                f2 = [0] * 6; f2[u1] += 1; f2[v1] += 1; f2[2 * c] -= 2
                if holds(f1, 0, 0) and holds(f2, 0, 0):
                    return 'M (diameter + mirror pair)'
    return 'T (double duplication: {c, cSU}, {cS, cU^2}, {cS^2, -cU})'


def canon_triple(e):
    return frozenset(frozenset((e[2 * i], e[2 * i + 1])) for i in range(3))


def exact_zero(n, e, terms):
    h = n // 2
    c = [0] * h
    for s, v in terms:
        E = sum(x * y for x, y in zip(v, e)) % n
        if E >= h:
            c[E - h] -= s
        else:
            c[E] += s
    return not any(c)


def brute_triples_with_zero(n, terms):
    """all unordered triples of pairwise-disjoint pairs of Z/n, one pair containing 0, with
    Delta0 = 0 exactly in Z[zeta_n] (pure integer arithmetic)."""
    sols = set()
    total = 0
    for b1 in range(1, n):
        rest = [x for x in range(1, n) if x != b1]
        rp = [(a, b) for i, a in enumerate(rest) for b in rest[i + 1:]]
        for i, (a2, b2) in enumerate(rp):
            for (a3, b3) in rp[i + 1:]:
                if a3 == a2 or a3 == b2 or b3 == a2 or b3 == b2:
                    continue
                total += 1
                e = (0, b1, a2, b2, a3, b3)
                if exact_zero(n, e, terms):
                    sols.add(canon_triple(e))
    return sols, total


def coset_triples_with_zero(n, mx):
    """unordered singular triples (six distinct points, one equal to 0) read off the cosets."""
    out = {}
    for idx, k in enumerate(mx):
        nm = geometric_type(k, M6).split()[0]
        for p in coset_points(k, n, M6):
            if 0 in p and len(set(p)) == 6:
                out.setdefault(canon_triple(p), set()).add(nm)
    return out


def classify():
    terms = delta_terms()
    print('Delta0 has %d signed monomials' % len(terms))
    keys, Smax, nm = all_cosets(terms, M6)
    print('perfect matchings: %d ; distinct uniform cosets: %d ; uniformity threshold n >= 2^%d' % (nm, len(keys), Smax))
    good = [k for k in keys if forced_coincidence(k, M6) is None]
    print('cosets without a forced coincidence of two points: %d' % len(good))
    mx = maximal(good, M6)
    print('maximal ones: %d' % len(mx))
    # orbits under labelling group (48) and e -> -e (complex conjugation)
    G = label_group()
    seen = set()
    orbits = []
    for k in mx:
        if k in seen:
            continue
        orb = set()
        for g in G:
            kk = act_perm(k, g, M6)
            orb.add(kk)
            orb.add(act_neg(kk, M6))
        seen |= orb
        orbits.append((k, orb))
    # the explicit parametrisation of the fourth family: a1=c, b1=cSU, a2=cS, b2=cU^2, a3=cS^2, b3=-cU
    import random
    rnd = random.Random(18)
    torb = [o for k, orb in orbits if geometric_type(k, M6).startswith('T') for o in orb]
    for n in (16, 64, 1024):
        for _ in range(200):
            c, s, u = rnd.randrange(n), rnd.randrange(n), rnd.randrange(n)
            e = [c, c + s + u, c + s, c + 2 * u, c + 2 * s, c + u + n // 2]
            ok = False
            for k in torb:
                rows, rhs, S = coset_to_system(k, M6)
                if all((sum(a * x for a, x in zip(row, e)) - (n // 2 ** S) * t2) % n == 0 for row, t2 in zip(rows, rhs)):
                    ok = True
                    break
            assert ok, (n, c, s, u)
    assert sorted(geometric_type(k, M6).split()[0] for k, orb in orbits) == ['D', 'M', 'P', 'T']
    print('family T = { {c, cSU}, {cS, cU^2}, {cS^2, -cU} : c, S, U in mu_n } up to relabelling: verified')
    mxset = set(mx)
    print('orbits of maximal cosets under relabelling (48) x conjugation: %d' % len(orbits))
    for k, orb in orbits:
        assert orb <= mxset or all(any(coset_subset(o, K, M6) for K in mx) for o in orb)
        print('  orbit size %3d  type: %s' % (len(orb), geometric_type(k, M6)))
        print('      ', describe(k, M6, NAMES))
        print('       basis', k[0], 'transl (n/2^%d)*' % k[1], k[2])
    # cross-check against exact brute force
    for n in XCHECK:
        if n < 2 ** Smax:
            print('n=%d is below the uniformity threshold; checked separately below' % n)
            continue
        ct = coset_triples_with_zero(n, mx)
        br, total = brute_triples_with_zero(n, terms)
        print('n=%d: unordered triples of disjoint chords with one endpoint at 1: %d ; concurrent (exact brute force): %d ;'
              ' predicted by the families: %d ; sets equal: %s' % (n, total, len(br), len(ct), set(ct) == br))
        tc = Counter(tuple(sorted(v)) for v in ct.values())
        print('    by family membership:', dict(sorted(tc.items())))
        # all triples: each unordered triple has 6 points, so (#with a marked point at 0) * n / 6
        print('    => concurrent unordered triples in total: %d of %d' % (len(br) * n // 6, total * n // 6))
    # small n below the uniform range: brute force against the defining equations of the families
    for n in (4, 8):
        br, total = brute_triples_with_zero(n, terms)
        ok = True
        tc = Counter()
        for t in br:
            prs = [sorted(p) for p in t]
            hit = set()
            for perm in itertools.permutations(range(3)):
                for sw in itertools.product((0, 1), repeat=3):
                    e = []
                    for c in range(3):
                        pr = prs[perm[c]][:]
                        if sw[c]:
                            pr.reverse()
                        e += pr
                    for k in mx:
                        rows, rhs, S = coset_to_system(k, M6)
                        if n % (2 ** S):
                            continue
                        if all((sum(a * x for a, x in zip(row, e)) - (n // 2 ** S) * t2) % n == 0
                               for row, t2 in zip(rows, rhs)):
                            hit.add(geometric_type(k, M6).split()[0])
            if not hit:
                ok = False
            tc[tuple(sorted(hit))] += 1
        print('n=%d (brute force): %d triples with a marked endpoint, %d concurrent, all inside the families: %s  %s'
              % (n, total, len(br), ok, dict(sorted(tc.items()))))
    return mx


def il3(mx=None):
    """Four pairwise-disjoint chords c1..c4 concurrent  <=>  (c1,c2,c3) and (c1,c2,c4) concurrent
    (c1, c2 meet in exactly one point of P^2).  Every such 8-tuple lies in C x C' for two maximal
    cosets; we intersect all pairs uniformly in n and show every intersection either forces two
    of the eight points to coincide, or is dihedral: all four chords parallel (equal products) or
    all four diameters."""
    terms = delta_terms()
    if mx is None:
        keys, Smax, nm = all_cosets(terms, M6)
        good = [k for k in keys if forced_coincidence(k, M6) is None]
        mx = maximal(good, M6)
    m = 8
    systems = [coset_to_system(k, M6) for k in mx]
    emb1 = [0, 1, 2, 3, 4, 5]
    emb2 = [0, 1, 2, 3, 6, 7]
    Smax = 0
    bad = []
    stats = Counter()
    for i, (r1, t1, S1) in enumerate(systems):
        for j, (r2, t2, S2) in enumerate(systems):
            rows, tau, hd = [], [], []
            for row, t in zip(r1, t1):
                R = [0] * m
                for c, x in zip(emb1, row):
                    R[c] = x
                rows.append(R); tau.append(t); hd.append(S1)
            for row, t in zip(r2, t2):
                R = [0] * m
                for c, x in zip(emb2, row):
                    R[c] = x
                rows.append(R); tau.append(t); hd.append(S2)
            res = solve_uniform(rows, tau, hd)
            if res is None:
                stats['empty'] += 1
                continue
            S, B, W = res
            Smax = max(Smax, S)
            for w in W:
                key = canon_coset(S, B, w, m)
                if forced_coincidence(key, m) is not None:
                    stats['coincidence'] += 1
                    continue
                par = all(coset_contains_form(key, f, 0, 0, m) for f in
                          ([1, 1, -1, -1, 0, 0, 0, 0], [1, 1, 0, 0, -1, -1, 0, 0], [1, 1, 0, 0, 0, 0, -1, -1]))
                dia = all(coset_contains_form(key, [(1 if q == 2 * c else -1 if q == 2 * c + 1 else 0) for q in range(8)], 1, 1, m)
                          for c in range(4))
                if par:
                    stats['parallel'] += 1
                elif dia:
                    stats['diameters'] += 1
                else:
                    stats['BAD'] += 1
                    bad.append((i, j, key))
    print('IL_3 check over %d x %d pairs of maximal cosets: %s' % (len(mx), len(mx), dict(stats)))
    print('uniformity threshold for the 4-chord systems: n >= 2^%d' % Smax)
    for (i, j, key) in bad[:20]:
        print('  BAD', i, j, describe(key, m, ['a1', 'b1', 'a2', 'b2', 'a3', 'b3', 'a4', 'b4']))
    return bad, Smax


def il3_small(nmax=32):
    """direct exact check of IL_3 for small n: no point other than the centre / a point at
    infinity lies on four chords with eight distinct endpoints."""
    terms = delta_terms()
    for n in (8, 16, 32):
        if n > nmax:
            break
        # group concurrent triples by the pair of their first two chords
        from collections import defaultdict
        pts = list(range(n))
        pairs = [(a, b) for a in pts for b in pts if a < b]
        worst = 0
        worst_ex = None
        # use rotation: first chord contains 0
        for b1 in range(1, n):
            c1 = (0, b1)
            for (a2, b2) in pairs:
                if a2 in c1 or b2 in c1:
                    continue
                dih = ((b1) % n == (a2 + b2) % n) or (b1 == n // 2 and (b2 - a2) % n == n // 2)
                if dih:
                    continue
                cnt = 2
                for (a3, b3) in pairs:
                    if a3 in c1 or b3 in c1 or a3 in (a2, b2) or b3 in (a2, b2):
                        continue
                    if exact_zero(n, (0, b1, a2, b2, a3, b3), terms):
                        cnt += 1
                if cnt > worst:
                    worst = cnt
                    worst_ex = (c1, (a2, b2))
        print('n=%d: max number of chords through a common non-dihedral point (brute force): %d  e.g. through the meet of %s'
              % (n, worst, worst_ex))


if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'classify'
    if mode == 'classify':
        classify()
    elif mode == 'il3':
        il3()
        il3_small()
    else:
        mx = classify()
        il3(mx)
        il3_small()
