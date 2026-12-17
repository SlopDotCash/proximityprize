#!/usr/bin/env python3
"""Lane 18: dimension four, list size three, on mu_n (n = 16; n = 32 in `marked` mode).

Pattern (3,3,3,3): four planes through three points each of the twisted cubic have a common point
iff the four monic split cubics f_i = prod_{x in J_i} (X - x) are linearly dependent, i.e. the
vectors (1, e_1, e_2, e_3)(J_i) lie on a hyperplane  alpha e_1 + beta e_2 + gamma e_3 = delta.
This script enumerates all quadruples of pairwise disjoint 3-subsets of mu_16 with that property.

Exactness: the 4x4 determinant D lies in Z[zeta_n] and |sigma(D)| <= 24 * 3 * 3 = 216 at each of
the n/2 embeddings, so |N(D)| <= 216^(n/2) (2^62 for n = 16, 2^124 for n = 32); a D vanishing
modulo primes above m different 31-bit primes has |N(D)| >= 2^(30 m) unless D = 0.  Three primes
are used for n = 16 and five for n = 32, and all congruences are checked.

usage: s16_l18_dim4_3333.py N [marked]

Output: number of quadruples, split by the support of (alpha, beta, gamma, delta) and by whether a
nontrivial dihedral map x -> +-x + c preserves the quadruple.
"""
import itertools, collections, sys
import numpy as np

n = int(sys.argv[1]) if len(sys.argv) > 1 else 16

def is_prime(m):
    i = 2
    while i * i <= m:
        if m % i == 0: return False
        i += 1
    return m > 1

def primes(n, cnt):
    out = []; p = 2 ** 31 - (2 ** 31 % n) + 1
    while len(out) < cnt:
        p -= n
        if is_prime(p): out.append(p)
    return out

def root(n, p):
    g = 2
    while True:
        z = pow(g, (p - 1) // n, p)
        if pow(z, n // 2, p) == p - 1: return z
        g += 1

MARKED = len(sys.argv) > 2 and sys.argv[2] == 'marked'
# |N(D)| <= 216^(n/2); enough 31-bit primes to exceed it
PR = primes(n, 3 if n <= 16 else 1 + (n // 2) * 8 // 30)
subs = list(itertools.combinations(range(n), 3))
masks = np.array([sum(1 << x for x in S) for S in subs], dtype=np.int64)
VV = []
for p in PR:
    z = root(n, p); mu = [pow(z, i, p) for i in range(n)]
    V = np.zeros((len(subs), 4), dtype=np.int64)
    for t, (a, b, c) in enumerate(subs):
        x, y, w = mu[a], mu[b], mu[c]
        V[t] = (1, (x + y + w) % p, (x * y + x * w + y * w) % p, x * y % p * w % p)
    VV.append(V)

def det4(V, p, idx):
    M = [[int(V[i][c]) for c in range(4)] for i in idx]
    d = 0
    for perm in itertools.permutations(range(4)):
        sg = 1
        for a in range(4):
            for b in range(a + 1, 4):
                if perm[a] > perm[b]: sg = -sg
        t = sg
        for r in range(4): t = t * M[r][perm[r]] % p
        d = (d + t) % p
    return d

def hyperplane(V, p, idx3):
    """normal (alpha, beta, gamma, delta) with alpha e1 + beta e2 + gamma e3 = delta through three vectors."""
    M = [[int(V[i][c]) for c in range(4)] for i in idx3]
    def minor(cols):
        a = [[M[r][c] for c in cols] for r in range(3)]
        return (a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1]) - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
                + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0])) % p
    c0, c1, c2, c3 = minor([1, 2, 3]), -minor([0, 2, 3]) % p, minor([0, 1, 3]), -minor([0, 1, 2]) % p
    # c0*1 + c1*e1 + c2*e2 + c3*e3 = 0
    return (c1, c2, c3, (-c0) % p)

V0, p0 = VV[0], PR[0]
sols = []
degenerate = 0
N = len(subs)
for i in range(N):
    if MARKED and not (masks[i] & 1): continue        # J_i is the set containing zeta^0
    for j in (range(N) if MARKED else range(i + 1, N)):
        if masks[i] & masks[j]: continue
        if j == i: continue
        vi, vj = V0[i], V0[j]
        # M_ab = sum eps_abcd vi_c vj_d  (dual Pluecker); rows a, b independent iff M_ab != 0
        Pl = {}
        for c, d in itertools.combinations(range(4), 2):
            Pl[(c, d)] = (int(vi[c]) * int(vj[d]) - int(vi[d]) * int(vj[c])) % p0
        def Mrow(a):
            row = [0, 0, 0, 0]
            for b in range(4):
                if b == a: continue
                c, d = [t for t in range(4) if t not in (a, b)]
                # sign of permutation (a, b, c, d)
                perm = (a, b, c, d); sg = 1
                for u in range(4):
                    for w in range(u + 1, 4):
                        if perm[u] > perm[w]: sg = -sg
                row[b] = sg * Pl[(c, d)] % p0
            return row
        rows = None
        for a, b in itertools.combinations(range(4), 2):
            ra = Mrow(a)
            if ra[b] % p0:
                rows = (np.array(ra, dtype=np.int64), np.array(Mrow(b), dtype=np.int64)); break
        if rows is None: continue
        cand = np.flatnonzero(((masks & (masks[i] | masks[j])) == 0) & (np.arange(N) > j))
        if len(cand) < 2: continue
        A = (V0[cand] * rows[0] % p0).sum(axis=1) % p0
        B = (V0[cand] * rows[1] % p0).sum(axis=1) % p0
        groups = collections.defaultdict(list)
        for c, a, b in zip(cand.tolist(), A.tolist(), B.tolist()):
            if a == 0 and b == 0:
                degenerate += 1; key = 'Z'
            elif b == 0: key = 'I'
            else: key = a * pow(b, -1, p0) % p0
            groups[key].append(c)
        Z = groups.pop('Z', [])
        pairs = set()
        for key, lst in groups.items():
            pairs.update(itertools.combinations(lst, 2))
        for k in Z:                                  # {i, j, k} dependent: any fourth set works
            for l in cand.tolist():
                if l != k: pairs.add((min(k, l), max(k, l)))
        for k, l in pairs:
            if masks[k] & masks[l]: continue
            if all(det4(V, p, (i, j, k, l)) == 0 for V, p in zip(VV, PR)):
                sols.append((i, j, k, l))
def rank3(V, p, idx3):
    return any(hyperplane(V, p, idx3))

def canon(q):
    return tuple(sorted(tuple(sorted(x % n for x in subs[t])) for t in q))
def image(q, eps, c):
    return tuple(sorted(tuple(sorted((eps * x + c) % n for x in subs[t])) for t in q))

deg_triples = set(); with_dep = 0
by = collections.Counter(); sym = collections.Counter(); ex = {}; planes = collections.defaultdict(set)
for q in sols:
    dep = [t for t in itertools.combinations(q, 3) if not any(rank3(V, p, t) for V, p in zip(VV, PR))]
    if dep:
        with_dep += 1; deg_triples.update(dep); continue
    al, be, ga, de = hyperplane(V0, p0, q[:3])
    supp = "".join(ch for ch, v in zip("abcd", (al, be, ga, de)) if v)
    piv = next(v for v in (al, be, ga, de) if v)
    key = tuple(v * pow(piv, -1, p0) % p0 for v in (al, be, ga, de))
    planes[(supp, key)].update(q)
    c0 = canon(q)
    s_ = any(image(q, eps, c) == c0 for eps in (1, -1) for c in range(n) if (eps, c) != (1, 0))
    by[supp] += 1
    if s_: sym[supp] += 1
    ex.setdefault((supp, s_), [subs[t] for t in q])
print(f"n = {n}: primes {PR}")
if MARKED:
    print("marked mode: only quadruples in which one set contains zeta^0 are listed; every count "
          f"below is (12/{n}) times the count over all quadruples")
print(f"quadruples of pairwise disjoint 3-subsets with linearly dependent cubics: {len(sols)}")
print(f"  containing three dependent cubics (a three-split pencil of cubics): {with_dep}; "
      f"distinct dependent triples: {len(deg_triples)}")
print("  the rest, by support of (alpha, beta, gamma, delta) in alpha e1 + beta e2 + gamma e3 = delta "
      "(a = alpha, ..., d = delta):")
for supp, c in sorted(by.items(), key=lambda t: -t[1]):
    pl = [v for (sp, k), v in planes.items() if sp == supp]
    # all 3-subsets on each hyperplane
    cnts = []
    for (sp, k), v in planes.items():
        if sp != supp: continue
        al, be, ga, de = k
        on = ((V0[:, 1] * al + V0[:, 2] * be + V0[:, 3] * ga - de) % p0 == 0)
        cnts.append(int(on.sum()))
    hist = dict(sorted(collections.Counter(cnts).items()))
    print(f"    {supp:5s}: {c:7d} quadruples, {sym[supp]:5d} with a dihedral symmetry; {len(pl)} hyperplanes; "
          f"number of 3-subsets of mu_n on a hyperplane: {hist}; "
          f"example {ex.get((supp, False), ex.get((supp, True)))}")
tot = sum(by.values())
print(f"  totals without a dependent triple: {tot}, with a dihedral symmetry {sum(sym.values())}, "
      f"without {tot - sum(sym.values())}")
