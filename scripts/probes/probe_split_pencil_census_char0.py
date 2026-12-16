#!/usr/bin/env python3
"""Enumerate split pencils on 2-power roots of unity in characteristic 0.

A split pencil of degree m on mu_n: three pairwise disjoint m-subsets A, B, G of mu_n whose
monic vanishing polynomials Z_A, Z_B, Z_G are linearly dependent (lam*Z_A + (1-lam)*Z_B = Z_G).
Equivalently the rational map phi = Z_A/Z_B has a third totally split fiber inside mu_n.

We enumerate pairs (A, B) (A containing exponent 0, to quotient by rotation), evaluate
phi on the complement with complex floats, and bucket equal values.  Every bucket of size m
is a third split fiber.  Each hit is then re-verified exactly in Z[zeta] = Z[x]/(x^(n/2)+1).

For each pencil we report its full list of split fibers and its symmetry group inside the
dihedral group D_n (rotations x -> eta x and inversions x -> c/x that permute the fibers
among themselves / fix each fiber).
"""
import sys, itertools, cmath, math
from collections import defaultdict

def zpoly_mul(a, b, h):
    # multiply in Z[x]/(x^h + 1)
    res = [0] * h
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj == 0:
                continue
            k = i + j
            if k >= h:
                res[k - h] -= ai * bj
            else:
                res[k] += ai * bj
    return res

def zeta_pow(e, n):
    h = n // 2
    e %= n
    v = [0] * h
    if e >= h:
        v[e - h] = -1
    else:
        v[e] = 1
    return v

def exact_value(A, x, n):
    """prod_{a in A} (zeta^x - zeta^a) in Z[zeta]."""
    h = n // 2
    val = [0] * h
    val[0] = 1
    zx = zeta_pow(x, n)
    for a in A:
        za = zeta_pow(a, n)
        d = [zx[i] - za[i] for i in range(h)]
        val = zpoly_mul(val, d, h)
    return val

def exact_check(A, B, G, n):
    """Check Z_A(g)/Z_B(g) is the same for all g in G, exactly: Z_A(g)Z_B(g0) == Z_A(g0)Z_B(g)."""
    h = n // 2
    g0 = G[0]
    a0 = exact_value(A, g0, n)
    b0 = exact_value(B, g0, n)
    for g in G[1:]:
        ag = exact_value(A, g, n)
        bg = exact_value(B, g, n)
        if zpoly_mul(ag, b0, h) != zpoly_mul(a0, bg, h):
            return False
    return True

def run(n, m, verbose=True):
    roots = [cmath.exp(2j * math.pi * k / n) for k in range(n)]
    found = {}  # canonical frozenset of fibers -> record
    idx = list(range(n))
    count_pairs = 0
    for Arest in itertools.combinations(range(1, n), m - 1):
        A = (0,) + Arest
        Aset = set(A)
        rem = [i for i in idx if i not in Aset]
        # values of Z_A on all points
        ZA = [1.0 + 0j] * n
        for i in range(n):
            v = 1.0 + 0j
            for a in A:
                v *= (roots[i] - roots[a])
            ZA[i] = v
        for B in itertools.combinations(rem, m):
            if B[0] < 0:
                continue
            count_pairs += 1
            Bset = set(B)
            comp = [i for i in rem if i not in Bset]
            if len(comp) < m:
                continue
            buckets = defaultdict(list)
            for i in comp:
                zb = 1.0 + 0j
                for b in B:
                    zb *= (roots[i] - roots[b])
                val = ZA[i] / zb
                key = (round(val.real, 6), round(val.imag, 6))
                buckets[key].append(i)
            for key, pts in buckets.items():
                if len(pts) >= m:
                    for G in itertools.combinations(pts, m):
                        if abs(complex(*key) - 1) < 1e-6:
                            continue
                        if not exact_check(A, B, G, n):
                            continue
                        rec = frozenset([frozenset(A), frozenset(B), frozenset(G)])
                        found[rec] = True
    return found, count_pairs

def all_split_fibers(A, B, n, m):
    """All totally split fibers (subsets of mu_n of size m) of phi = Z_A/Z_B, incl. A and B."""
    roots = [cmath.exp(2j * math.pi * k / n) for k in range(n)]
    fibers = [frozenset(A), frozenset(B)]
    comp = [i for i in range(n) if i not in A and i not in B]
    buckets = defaultdict(list)
    for i in comp:
        za = 1.0 + 0j
        zb = 1.0 + 0j
        for a in A:
            za *= (roots[i] - roots[a])
        for b in B:
            zb *= (roots[i] - roots[b])
        val = za / zb
        buckets[(round(val.real, 6), round(val.imag, 6))].append(i)
    for key, pts in buckets.items():
        if len(pts) == m and abs(complex(*key) - 1) > 1e-6:
            if exact_check(sorted(A), sorted(B), sorted(pts), n):
                fibers.append(frozenset(pts))
    return fibers

def symmetries(fibers, n):
    """Elements of D_n fixing every fiber setwise (deck-like symmetries of phi)."""
    rot = []
    inv = []
    for r in range(1, n):
        if all(frozenset(((x + r) % n) for x in F) == F for F in fibers):
            rot.append(r)
    for c in range(n):
        if all(frozenset(((c - x) % n) for x in F) == F for F in fibers):
            inv.append(c)
    return rot, inv

if __name__ == "__main__":
    if len(sys.argv) < 3:
        sys.exit("usage: probe_split_pencil_census_char0.py N M [M ...]")
    if not all(a.isascii() and a.isdigit() for a in sys.argv[1:]):
        sys.exit("usage: probe_split_pencil_census_char0.py N M [M ...]")
    try:
        n = int(sys.argv[1])
        ms = [int(a) for a in sys.argv[2:]]
    except ValueError:
        sys.exit("usage: probe_split_pencil_census_char0.py N M [M ...]")
    if len(set(ms)) != len(ms):
        sys.exit("each m must not repeat an earlier m")
    # The exact re-verification works in Z[x]/(x^(n/2) + 1), which is
    # Z[zeta_n] only when n is a power of two; for other even n equality
    # there is strictly stronger than equality at zeta_n, so true pencils
    # are rejected and the census silently undercounts (n=18, m=3 reported
    # 364 triples where direct enumeration finds 604).  Three pairwise
    # disjoint m-subsets also need 3m <= n.
    if n < 4 or n & (n - 1):
        sys.exit("n must be a power of two at least 4")
    if any(m < 1 or 3 * m > n for m in ms):
        sys.exit("each m must satisfy 1 <= m and 3m <= n")
    for m in ms:
        found, pairs = run(n, m)
        # group into pencils: canonical by (A,B) -> all fibers
        pencils = {}
        for rec in found:
            sets = sorted([sorted(s) for s in rec])
            A, B = sets[0], sets[1]
            fibs = all_split_fibers(A, B, n, m)
            key = frozenset(fibs)
            pencils[key] = fibs
        # dedupe pencils up to rotation
        seen = set()
        classes = []
        for key, fibs in pencils.items():
            canon = None
            for r in range(n):
                rotated = frozenset(frozenset((x + r) % n for x in F) for F in fibs)
                t = tuple(sorted(tuple(sorted(F)) for F in rotated))
                if canon is None or t < canon:
                    canon = t
            if canon in seen:
                continue
            seen.add(canon)
            classes.append(fibs)
        print(f"n={n} m={m}: pairs scanned={pairs}, split-pencil triples={len(found)}, pencils={len(pencils)}, classes mod rotation={len(classes)}")
        nontoric = 0
        for fibs in classes:
            rot, inv = symmetries(fibs, n)
            kind = []
            if rot:
                kind.append(f"rot-invariant by {rot}")
            if inv:
                kind.append(f"inversion-invariant c={inv}")
            if not kind:
                nontoric += 1
            print("   fibers:", [sorted(F) for F in fibs], "|", "; ".join(kind) if kind else "NO D_n SYMMETRY")
        print(f"   -> classes with no D_n deck symmetry: {nontoric}")
