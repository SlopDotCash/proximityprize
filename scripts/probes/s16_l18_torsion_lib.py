#!/usr/bin/env python3
"""Lane 18 (swarm 2026-12-16): uniform-in-n torsion-coset solver for 2-power roots of unity.

Fact used (the only arithmetic input): for n = 2^v >= 2, 1, z, ..., z^{n/2-1} is a Z-basis of
Z[z] (z a primitive n-th root of unity) and z^{n/2} = -1.  Hence a signed sum of n-th roots of
unity  sum_i s_i z^{E_i}  (s_i = +-1) vanishes iff its terms can be perfectly matched into
cancelling pairs: (s_i = -s_j and E_i = E_j mod n) or (s_i = s_j and E_i = E_j + n/2 mod n).

So if the E_i are integer linear forms v_i . e in exponents e in (Z/n)^m, the zero set is the
union over perfect matchings of solution sets of systems  M e = (n/2) tau  (mod n).  This module
solves such systems *uniformly in n* via Smith normal form: for n >= 2^S (S reported) the solution
set is a finite union of "uniform cosets"
        { e = B f + (n / 2^S) w  :  f in (Z/n)^r }      (B integer m x r, w integer vector)
i.e. a subtorus translated by a torsion point of order dividing 2^S.

Everything is exact integer arithmetic; no floating point.
"""
from fractions import Fraction
from math import gcd
import itertools


def smith(M):
    """Smith normal form over Z.  M: list of rows (ints), shape r x c.
    Returns (D, U, V) with U M V = D diagonal (nonneg diagonal, not nec. divisibility chain),
    U (r x r), V (c x c) unimodular.  We do not need the divisibility chain."""
    r = len(M)
    c = len(M[0]) if r else 0
    A = [row[:] for row in M]
    U = [[int(i == j) for j in range(r)] for i in range(r)]
    V = [[int(i == j) for j in range(c)] for i in range(c)]

    def swap_rows(i, j):
        A[i], A[j] = A[j], A[i]
        U[i], U[j] = U[j], U[i]

    def swap_cols(i, j):
        for row in A:
            row[i], row[j] = row[j], row[i]
        for row in V:
            row[i], row[j] = row[j], row[i]

    def add_row(i, j, q):  # row_i += q*row_j
        A[i] = [a + q * b for a, b in zip(A[i], A[j])]
        U[i] = [a + q * b for a, b in zip(U[i], U[j])]

    def add_col(i, j, q):  # col_i += q*col_j
        for row in A:
            row[i] += q * row[j]
        for row in V:
            row[i] += q * row[j]

    t = 0
    while t < min(r, c):
        # find nonzero pivot of minimal abs value in A[t:, t:]
        best = None
        for i in range(t, r):
            for j in range(t, c):
                if A[i][j] != 0 and (best is None or abs(A[i][j]) < abs(A[best[0]][best[1]])):
                    best = (i, j)
        if best is None:
            break
        swap_rows(t, best[0])
        swap_cols(t, best[1])
        done = False
        while not done:
            done = True
            for i in range(t + 1, r):
                if A[i][t] != 0:
                    q = A[i][t] // A[t][t]
                    add_row(i, t, -q)
                    if A[i][t] != 0:
                        swap_rows(t, i)
                        done = False
            for j in range(t + 1, c):
                if A[t][j] != 0:
                    q = A[t][j] // A[t][t]
                    add_col(j, t, -q)
                    if A[t][j] != 0:
                        swap_cols(t, j)
                        done = False
        if A[t][t] < 0:
            A[t] = [-a for a in A[t]]
            U[t] = [-a for a in U[t]]
        t += 1
    return A, U, V


def v2(x):
    x = abs(x)
    s = 0
    while x % 2 == 0:
        x //= 2
        s += 1
    return s


def solve_uniform(M, tau, half_denoms=None):
    """Solve  M e = (n / 2^{h_i}) tau_i (mod n), row i, uniformly for n = 2^v large.
    half_denoms: list of h_i >= 0 (default all 1, i.e. right side (n/2) tau_i).
    Returns (S, B, W) meaning: for every n = 2^v with v >= S the solution set is
        union over w in W of { B f + (n/2^S) w }.
    or None if no solutions for all large n.
    B: list of integer column vectors (basis of the free part); W: list of integer vectors mod 2^S."""
    r = len(M)
    m = len(M[0])
    if half_denoms is None:
        half_denoms = [1] * r
    H = max(half_denoms) if r else 0
    # scale rhs to common denominator 2^H:  rhs_i = (n/2^H) * t_i,  t_i = tau_i * 2^(H-h_i)
    t = [tau[i] * 2 ** (H - half_denoms[i]) for i in range(r)]
    D, U, V = smith(M)
    tp = [sum(U[i][j] * t[j] for j in range(r)) for i in range(r)]  # U t
    rank_idx = []
    free_idx = []
    for j in range(m):
        d = D[j][j] if j < r else 0
        if d != 0:
            rank_idx.append(j)
        else:
            free_idx.append(j)
    # zero rows of D must have rhs = 0 mod n uniformly:  (n/2^H) tp_i = 0 mod n  <=> 2^H | tp_i
    for i in range(r):
        d = D[i][i] if i < m else 0
        if d == 0 and tp[i] % (2 ** H) != 0:
            return None
    # for each rank index: d f = (n/2^H) tp (mod n), d = 2^s o.
    # o f =: g;  2^s g = (n/2^H) tp mod n  <=>  g = (n/2^{H+s}) tp  mod n/2^s
    #   <=> g = (n/2^{H+s}) (tp + 2^H j), j mod 2^s          [valid when n >= 2^{H+s}]
    S = 0
    per = []
    for j in rank_idx:
        d = D[j][j]
        s = v2(d)
        o = d >> s
        S = max(S, H + s)
        per.append((j, s, o, tp[j]))
    # express f_j = (n/2^S) c_j with c_j ranging over a finite set mod 2^S
    choices = []
    for (j, s, o, tj) in per:
        mod = 2 ** (H + s)
        oinv = pow(o, -1, mod) if mod > 1 else 0
        cs = []
        for jj in range(2 ** s):
            g = (tj + (2 ** H) * jj) % mod if mod > 1 else 0
            c = (oinv * g) % mod if mod > 1 else 0
            cs.append(c * 2 ** (S - H - s))  # in units of n/2^S
        choices.append(sorted(set(cs)))
    B = [[V[i][j] for i in range(m)] for j in free_idx]
    W = []
    for combo in itertools.product(*choices) if choices else [()]:
        w = [0] * m
        for (j, s, o, tj), c in zip(per, combo):
            for i in range(m):
                w[i] += V[i][j] * c
        W.append([x % (2 ** S) for x in w])
    return S, B, W


# ---------- canonical forms of uniform cosets ----------

def hnf_rows(rows, m):
    """Row Hermite normal form of the integer lattice spanned by `rows` (m-vectors).
    Returns (basis, pivot_cols): echelon basis, positive pivots, entries above pivots reduced
    into [0, pivot).  Canonical for the lattice."""
    rows = [list(r) for r in rows if any(r)]
    basis = []
    piv_cols = []
    for col in range(m):
        while True:
            nz = [r for r in rows if r[col] != 0]
            if len(nz) <= 1:
                break
            p = min(nz, key=lambda r: abs(r[col]))
            for r in nz:
                if r is p:
                    continue
                q = r[col] // p[col]
                for i in range(m):
                    r[i] -= q * p[i]
        nz = [r for r in rows if r[col] != 0]
        if nz:
            p = nz[0]
            rows = [r for r in rows if r is not p and any(r)]
            if p[col] < 0:
                p = [-a for a in p]
            basis.append(p)
            piv_cols.append(col)
    for i in range(len(basis)):
        pc = piv_cols[i]
        for k in range(i):
            q = basis[k][pc] // basis[i][pc]
            if q:
                basis[k] = [a - q * b for a, b in zip(basis[k], basis[i])]
    return basis, piv_cols


def reduce_mod_lattice(w, basis, piv_cols):
    w = w[:]
    for b, pc in zip(basis, piv_cols):
        q = w[pc] // b[pc]
        if q:
            w = [a - q * c for a, c in zip(w, b)]
    return w


def canon_coset(S, B, w, m):
    """Canonical key for the uniform coset {B f + (n/2^S) w}.  The coset as a subset of (Q/Z)^m
    (after dividing by n) is  (B Q-span mod Z^m ... ) -- for uniform-in-n comparison we use the
    pair (saturated?) No: we keep the lattice L = Z-span(B) and the class of w modulo
    (L + 2^S Z^m), after first minimising S."""
    # lattice basis
    basis, piv = hnf_rows(B, m)
    # translation class modulo  L + 2^S Z^m
    full = [b[:] for b in basis] + [[(2 ** S if i == j else 0) for j in range(m)] for i in range(m)]
    fb, fp = hnf_rows(full, m)
    wr = reduce_mod_lattice(list(w), fb, fp)
    # minimise S: while S>0 and all entries of wr even and ... (dividing changes the modulus)
    # (L + 2^S Z^m): if wr is in 2*(Z^m) + L we may halve.  Test: exists l in L with wr - l in 2 Z^m.
    S2 = S
    cur = wr
    while S2 > 0:
        # solve wr = l mod 2 for l in L (mod 2 linear algebra)
        ok, l = _solve_mod2(basis, cur, m)
        if not ok:
            break
        cur = [(a - b) // 2 for a, b in zip(cur, l)]
        S2 -= 1
    full = [b[:] for b in basis] + [[(2 ** S2 if i == j else 0) for j in range(m)] for i in range(m)]
    fb, fp = hnf_rows(full, m)
    cur = reduce_mod_lattice(cur, fb, fp)
    return (tuple(tuple(b) for b in basis), S2, tuple(cur))


def _solve_mod2(basis, w, m):
    """find integer combination l of basis rows with l = w mod 2 (if exists)."""
    k = len(basis)
    rows = [[x % 2 for x in b] + [int(i == j) for j in range(k)] for i, b in enumerate(basis)]
    target = [x % 2 for x in w]
    coeff = [0] * k
    used = []
    piv_of = {}
    rr = 0
    for col in range(m):
        p = None
        for i in range(rr, k):
            if rows[i][col]:
                p = i
                break
        if p is None:
            continue
        rows[rr], rows[p] = rows[p], rows[rr]
        for i in range(k):
            if i != rr and rows[i][col]:
                rows[i] = [(a ^ b) for a, b in zip(rows[i], rows[rr])]
        piv_of[col] = rr
        rr += 1
    t = target[:]
    comb = [0] * k
    for col in range(m):
        if t[col]:
            if col not in piv_of:
                return False, None
            row = rows[piv_of[col]]
            t = [(a ^ b) for a, b in zip(t, row[:m])]
            comb = [(a ^ b) for a, b in zip(comb, row[m:])]
    l = [0] * m
    for i in range(k):
        if comb[i]:
            l = [a + b for a, b in zip(l, basis[i])]
    return True, l


def coset_contains_form(key, form, rhs_num, rhs_S, m):
    """Does the linear condition  form . e = (n / 2^rhs_S) * rhs_num  (mod n) hold identically
    on the uniform coset `key` (for all large n)?"""
    basis, S, w = key
    for b in basis:
        if sum(f * x for f, x in zip(form, b)) != 0:
            return False
    # translation: (n/2^S) form.w  vs (n/2^rhs_S) rhs_num  mod n
    T = max(S, rhs_S)
    lhs = sum(f * x for f, x in zip(form, w)) * 2 ** (T - S)
    rhs = rhs_num * 2 ** (T - rhs_S)
    return (lhs - rhs) % (2 ** T) == 0


def coset_points(key, n, m):
    """Enumerate the points of the uniform coset in (Z/n)^m (requires 2^S | n)."""
    basis, S, w = key
    assert n % (2 ** S) == 0
    base = [(n // (2 ** S)) * x % n for x in w]
    pts = set()
    k = len(basis)
    for f in itertools.product(range(n), repeat=k):
        e = base[:]
        for fi, b in zip(f, basis):
            if fi:
                e = [(a + fi * c) % n for a, c in zip(e, b)]
        pts.add(tuple(e))
    return pts


def lattice_contains(basis, piv, v):
    """is integer vector v in the lattice with HNF (basis, piv)?"""
    v = list(v)
    for b, pc in zip(basis, piv):
        if v[pc] % b[pc] != 0:
            return False
        q = v[pc] // b[pc]
        if q:
            v = [a - q * c for a, c in zip(v, b)]
    return not any(v)


def coset_subset(k1, k2, m):
    """uniform coset k1 contained in uniform coset k2 (for all large n)?"""
    b1, S1, w1 = k1
    b2, S2, w2 = k2
    hb2, hp2 = hnf_rows([list(b) for b in b2], m)
    for b in b1:
        if not lattice_contains(hb2, hp2, b):
            return False
    T = max(S1, S2)
    diff = [x * 2 ** (T - S1) - y * 2 ** (T - S2) for x, y in zip(w1, w2)]
    full = [list(b) for b in b2] + [[(2 ** T if i == j else 0) for j in range(m)] for i in range(m)]
    fb, fp = hnf_rows(full, m)
    return lattice_contains(fb, fp, diff)


def coset_to_system(key, m):
    """Return (rows, rhs_num, S): the uniform coset as the solution set of
       rows . e = (n/2^S) rhs_num (mod n).  rows = integer basis of the annihilator of L."""
    basis, S, w = key
    # annihilator of L: integer kernel of the matrix whose rows are basis vectors
    if basis:
        D, U, V = smith([list(b) for b in basis])
        r = len(basis)
        rank = sum(1 for j in range(min(r, m)) if D[j][j] != 0)
        ann = [[V[i][j] for i in range(m)] for j in range(rank, m)]
    else:
        ann = [[int(i == j) for j in range(m)] for i in range(m)]
    rhs = [sum(a * x for a, x in zip(row, w)) % (2 ** S) if S > 0 else 0 for row in ann]
    return ann, rhs, S
