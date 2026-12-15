#!/usr/bin/env python3
"""Exact verification of the ingredients of Theorem R1 (agreement k+1) on mu_16.

For each test centre Phi (functional on K[X]_{<=e}, e = N-1):
  * raw members, exact members (error vector with full support T), short members
  * for every R in C(mu_n, e-2): (A,B,C) = (Phi(Z_R), Phi(X Z_R), Phi(X^2 Z_R)), type, m_R
    -> check: 'other'-type R have m_R <= 3 (involution lemma) and degenerate types never meet an
       exact member
  * for every exact member T: mu_T(x) = x c_x Z_T'(x); check c/x-dihedral pairs <-> equal mu_T values,
    -x pairs <-> antipodal with equal nu_T; level-set bounds for full / non-full members
  * the counting inequality  sum_{T exact} nu(T) <= 3 #{other R}  and the resulting bound
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import random, sys
from itertools import combinations
from collections import Counter, defaultdict
from inv_lib import Ctx

def analyse(C, phi, J=None, label=""):
    n, N = C.n, C.N
    e = N - 1
    p = C.p
    raw = C.raw_members(phi, 1)
    exact, short = [], set()
    cvec = {}
    for T in raw:
        cv = C.error_vector(phi, T)
        if all(cv[x] for x in T):
            exact.append(T)
            cvec[T] = cv
        else:
            short.add(tuple(sorted(x for x in T if cv[x])))
    # types of R
    rtype = {}
    mR = {}
    viol = 0
    for R in combinations(range(n), e - 2):
        Z = C.loc(R)
        A = C.apply(phi, Z, 0); B = C.apply(phi, Z, 1); Cc = C.apply(phi, Z, 2)
        if A == 0 and B == 0 and Cc == 0:
            t = 'null'
        elif (B * B - A * Cc) % p == 0:
            t = 'star'
        elif B == 0:
            t = 'c/x'
        elif A == 0 and Cc == 0:
            t = '-x'
        else:
            t = 'other'
        rtype[R] = t
        rest = [y for y in range(n) if y not in R]
        cnt = 0
        for a, b in combinations(rest, 2):
            xa, xb = C.pts[a], C.pts[b]
            if (A * xa * xb - B * (xa + xb) + Cc) % p == 0:
                cnt += 1
        mR[R] = cnt
        if t == 'other' and cnt > 3:
            viol += 1
    nother = sum(1 for t in rtype.values() if t == 'other')
    # exact members: dihedral pairs and mu-level sets
    sum_nu = 0
    deg_hits = 0
    mismatch = 0
    lev_info = []
    for T in exact:
        cv = cvec[T]
        mu = {}
        nu = {}
        for x in T:
            dZ = 1
            for y in T:
                if y != x:
                    dZ = dZ * (C.pts[x] - C.pts[y]) % p
            nu[x] = cv[x] * dZ % p
            mu[x] = C.pts[x] * nu[x] % p
        nonh = 0
        for a, b in combinations(T, 2):
            R = tuple(sorted(y for y in T if y not in (a, b)))
            t = rtype[R]
            if t in ('null', 'star'):
                deg_hits += 1
            pred_cx = (mu[a] == mu[b])
            pred_mx = ((C.pts[a] + C.pts[b]) % p == 0 and nu[a] == nu[b])
            if (t == 'c/x') != pred_cx or (t == '-x') != pred_mx:
                mismatch += 1
            if t == 'other':
                nonh += 1
        sum_nu += nonh
        levels = sorted(Counter(mu.values()).values(), reverse=True)
        full = J is not None and set(J) <= set(T)
        lev_info.append((full, levels[0], len(levels)))
    out = {
        'label': label, 'raw': len(raw), 'exact': len(exact), 'short': len(short),
        'other_R': nother, 'IL_violations': viol, 'degenerate_type_hits_on_exact': deg_hits,
        'type_formula_mismatch': mismatch, 'sum_nu': sum_nu, 'budget_3x_otherR': 3 * nother,
    }
    if J is not None:
        j = len(J)
        nf = [lv for (full, lv, nl) in lev_info if not full]
        fu = [lv for (full, lv, nl) in lev_info if full]
        out['j'] = j
        out['full_exact'] = len(fu)
        out['nonfull_exact'] = len(nf)
        out['max_level_nonfull'] = max(nf) if nf else 0
        out['level_bound_nonfull_min(j,e-j)'] = min(j, e - j)
        out['full_level_sizes'] = sorted(set(fu))
    return out

def rational(C, alpha, beta):
    e = C.N - 1
    L = C.N
    return C.comb_func([(alpha, C.ev0(L)), (beta, C.evinf(L))], L)

def anchored(C, alpha, beta, anchors):
    L = C.N
    terms = [(alpha, C.ev0(L)), (beta, C.evinf(L))]
    for y, g in anchors:
        terms.append((g, C.ev(y, L)))
    return C.comb_func(terms, L)

if __name__ == "__main__":
    rng = random.Random(2026)
    for (n, k) in [(16, 8), (16, 4)]:
        C = Ctx(n, k)
        p = C.p
        e = C.N - 1
        print(f"=== n={n} k={k} e={e} P={p}")
        # product class centre: Phi = ev0 - c ev_inf with c a product value of e-subsets: Phi(Z_T) = Z_T(0) - c
        T0 = tuple(range(e))
        c0 = C.loc(T0)[0]
        tests = [('rational product class', rational(C, 1, (-c0) % p), None)]
        for j in [1, 2, 3, 4]:
            for trial in range(2):
                ys = rng.sample(range(n), j)
                anc = [(y, rng.randrange(1, p)) for y in ys]
                tests.append((f'product+{j} random anchors', anchored(C, 1, (-c0) % p, anc), ys))
        # anchored with anchor value tuned to a popular mode: choose gamma so that some T missing y is a member
        for trial in range(2):
            y = rng.randrange(n)
            # pick a random e-subset T avoiding y, force Phi(Z_T) = 0: Z_T(0) - c0 + g Z_T(y) = 0
            others = [x for x in range(n) if x != y]
            T = tuple(sorted(rng.sample(others, e)))
            Z = C.loc(T)
            zy = sum(Z[i] * pow(C.pts[y], i, p) for i in range(len(Z))) % p
            g = (c0 - Z[0]) * pow(zy, p - 2, p) % p
            tests.append(('product+1 tuned anchor', anchored(C, 1, (-c0) % p, [(y, g)]), [y]))
        for trial in range(2):
            u = [rng.randrange(p) for _ in range(n)]
            tests.append(('random word', C.phi_from_word(u), None))
        # low-weight word (degenerate centre)
        u = [0] * n
        for j in rng.sample(range(n), e - 2):
            u[j] = rng.randrange(1, p)
        tests.append(('weight e-2 word (degenerate)', C.phi_from_word(u), None))
        for (lab, phi, J) in tests:
            res = analyse(C, phi, J, lab)
            print(res)
            sys.stdout.flush()
