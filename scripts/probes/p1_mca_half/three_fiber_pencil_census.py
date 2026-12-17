#!/usr/bin/env python3
"""Complete finite-field census of three-full-fibre pencils on mu_n.

The j=0 half-rate MCA object (punctured four-word list at the first count) forces three
disjoint complete fibres of a degree-(h-1) rational map on mu_n, h = n/4.  Concretely:
three pairwise disjoint m-subsets Z,P,V of mu_n (m = h-1) whose monic degree-m locators
L_Z,L_P,L_V are collinear in the affine space of monic degree-m polynomials
(L_V = a L_Z + b L_P with a+b=1), i.e. the pencil condition.

Over C no such configuration exists for m with odd part > 3 (dyadic parity theorem,
half-four-fiber-parity.md).  This script decides, over F_p for every prime p = 1 mod n up
to PMAX, whether such a configuration exists, by exact arithmetic.  It finds ALL collinear
disjoint triples using Pluecker line identifiers (O(#pairs) per prime).

usage: three_fiber_census.py N M PMAX [--four] [--list]
  N    length of mu_n (power of two)
  M    fibre size (critical value is N/4 - 1)
  PMAX search primes p = 1 mod N up to PMAX
  --four  census four-fibre pencils instead (four disjoint M-subsets in one pencil)
  --list  print the first few witnessing configurations per prime
Deterministic, exact integer arithmetic over F_p.
"""
import itertools, sys

def primes_1mod(m, pmax):
    out = []
    p = m + 1
    while p <= pmax:
        if p > 1 and all(p % q for q in range(2, int(p**0.5) + 1)):
            out.append(p)
        p += m
    return out

def mu_gen(p, n):
    # n a power of two dividing p-1; return element of exact order n
    for g in range(2, p):
        z = pow(g, (p - 1) // n, p)
        if pow(z, n // 2, p) != 1:
            return z
    raise ValueError("no generator")

def locator_vec(S, pts, p, m):
    # monic degree-m locator of {pts[i] : i in S}; return coeffs of X^0..X^{m-1}
    r = [1]
    for i in S:
        s = pts[i]
        nr = [0] * (len(r) + 1)
        for j, c in enumerate(r):
            nr[j] = (nr[j] - s * c) % p
            nr[j + 1] = (nr[j + 1] + c) % p
        r = nr
    return tuple(r[:m])  # drop the monic leading coeff

def canon_vec(v, p):
    # canonical representative of the 1-dim space spanned by v (first nonzero -> 1)
    for x in v:
        if x % p:
            inv = pow(x % p, p - 2, p)
            return tuple((c * inv) % p for c in v)
    return tuple(0 for _ in v)

def cross3(a, b, p):
    return ((a[1]*b[2]-a[2]*b[1]) % p, (a[2]*b[0]-a[0]*b[2]) % p, (a[0]*b[1]-a[1]*b[0]) % p)

def collinear_triples(vecs_by_subset, p, m):
    """Return list of (S1,S2,S3) pairwise-disjoint with collinear locators.
    For m==3 use exact Pluecker lines in F_p^3; for general m use rank test on pairs."""
    subsets = list(vecs_by_subset)
    if m == 3:
        # group subsets by the affine line through each pair (Pluecker id)
        lines = {}
        for i in range(len(subsets)):
            Si = subsets[i]; vi = vecs_by_subset[Si]
            for j in range(i + 1, len(subsets)):
                Sj = subsets[j]; vj = vecs_by_subset[Sj]
                d = canon_vec(tuple((a - b) % p for a, b in zip(vi, vj)), p)
                if d == (0, 0, 0):
                    continue  # identical locators (impossible for distinct subsets)
                mom = cross3(vi, d, p)
                key = (d, mom)
                lines.setdefault(key, set()).update((Si, Sj))
        res = []
        for key, members in lines.items():
            if len(members) < 3:
                continue
            ms = sorted(members)
            for tri in itertools.combinations(ms, 3):
                a, b, c = tri
                if not (set(a) & set(b) or set(a) & set(c) or set(b) & set(c)):
                    res.append(tri)
        return res
    # general m: brute over triples with rank test (slower; only small counts)
    res = []
    for tri in itertools.combinations(subsets, 3):
        a, b, c = tri
        if set(a) & set(b) or set(a) & set(c) or set(b) & set(c):
            continue
        va, vb, vc = (vecs_by_subset[x] for x in tri)
        d1 = [(x - y) % p for x, y in zip(va, vb)]
        d2 = [(x - y) % p for x, y in zip(vc, vb)]
        # rank <= 1 ?
        if rank1(d1, d2, p):
            res.append(tri)
    return res

def rank1(d1, d2, p):
    # do the two vectors span <= 1 dim?
    c1 = canon_vec(tuple(d1), p); c2 = canon_vec(tuple(d2), p)
    z = tuple(0 for _ in d1)
    return c1 == z or c2 == z or c1 == c2

def four_fiber(vecs_by_subset, p, m):
    # four disjoint M-subsets whose locators are collinear (one pencil line)
    subsets = list(vecs_by_subset)
    if m != 3:
        raise SystemExit("--four implemented for m=3 only")
    lines = {}
    sl = subsets
    for i in range(len(sl)):
        vi = vecs_by_subset[sl[i]]
        for j in range(i + 1, len(sl)):
            vj = vecs_by_subset[sl[j]]
            d = canon_vec(tuple((a - b) % p for a, b in zip(vi, vj)), p)
            if d == (0, 0, 0):
                continue
            mom = cross3(vi, d, p)
            lines.setdefault((d, mom), set()).update((sl[i], sl[j]))
    out = []
    for members in lines.values():
        if len(members) < 4:
            continue
        ms = sorted(members)
        for quad in itertools.combinations(ms, 4):
            flat = [x for s in quad for x in s]
            if len(set(flat)) == len(flat):
                out.append(quad)
    return out

def verify(N, p, Z, P, V):
    """Check that the three disjoint subsets Z,P,V of mu_N have collinear monic locators over F_p."""
    M = len(Z)
    if not (len(P) == M and len(V) == M):
        sys.exit("verify: Z,P,V must have equal size")
    z = mu_gen(p, N)
    pts = [pow(z, i, p) for i in range(N)]
    flat = Z + P + V
    disjoint = len(set(flat)) == len(flat)
    LZ, LP, LV = (locator_vec(S, pts, p, M) for S in (Z, P, V))
    d1 = canon_vec(tuple((a - b) % p for a, b in zip(LZ, LP)), p)
    d2 = canon_vec(tuple((a - b) % p for a, b in zip(LV, LP)), p)
    ok = disjoint and d1 == d2 and d1 != tuple(0 for _ in d1)
    print(f"n={N} p={p} m={M} disjoint={disjoint} collinear(rank1)={d1 == d2} "
          f"direction={d1}  -> {'VALID three-fibre pencil' if ok else 'NOT a pencil'}")
    return ok


def selftest():
    ok = True
    # n=16, m=3 is the char-0 allowed boundary: three-fibre pencils exist at every prime.
    for p in (17, 97, 113):
        z = mu_gen(p, 16); pts = [pow(z, i, p) for i in range(16)]
        vecs = {S: locator_vec(S, pts, p, 3) for S in itertools.combinations(range(16), 3)}
        n_tri = len(collinear_triples(vecs, p, 3))
        print(f"  n=16 m=3 p={p}: {n_tri} three-fibre pencils (expect > 0)")
        ok = ok and n_tri > 0
    # n=32, m=7 is char-0 excluded: a known sporadic finite-field witness at p=97.
    w = verify(32, 97, [0, 1, 2, 3, 4, 6, 10], [5, 12, 18, 19, 24, 25, 27],
               [9, 14, 15, 16, 23, 26, 29])
    ok = ok and w
    print("SELFTEST", "PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


def main():
    if len(sys.argv) >= 2 and sys.argv[1] == "--selftest":
        selftest()
    if len(sys.argv) >= 2 and sys.argv[1] == "--verify":
        # usage: --verify N p  Z... / P... / V...   (slash-separated exponent lists)
        rest = sys.argv[2:]
        N, p = int(rest[0]), int(rest[1])
        groups, cur = [], []
        for tok in rest[2:]:
            if tok == "/":
                groups.append(cur); cur = []
            else:
                cur.append(int(tok))
        groups.append(cur)
        if len(groups) != 3:
            sys.exit("verify: give three '/'-separated exponent lists")
        verify(N, p, groups[0], groups[1], groups[2])
        return
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    flags = {a for a in sys.argv[1:] if a.startswith("--")}
    if len(args) != 3:
        sys.exit(__doc__)
    N, M, PMAX = int(args[0]), int(args[1]), int(args[2])
    primes = primes_1mod(N, PMAX)
    print(f"n={N} fibre m={M}  critical m=n/4-1={N//4-1}  three fibres cover {3*M}/{N} sites")
    print(f"testing {len(primes)} primes p = 1 mod {N} up to {PMAX}")
    any_hit = []
    for p in primes:
        z = mu_gen(p, N)
        pts = [pow(z, i, p) for i in range(N)]
        vecs = {}
        for S in itertools.combinations(range(N), M):
            vecs[S] = locator_vec(S, pts, p, M)
        if "--four" in flags:
            tris = four_fiber(vecs, p, M)
            lbl = "four-fibre"
        else:
            tris = collinear_triples(vecs, p, M)
            lbl = "three-fibre"
        if tris:
            any_hit.append((p, len(tris)))
            note = ""
            if p == N + 1:
                note = "  (p=n+1: mu_n = F_p^*)"
            print(f"  p={p}: {len(tris)} {lbl} pencils{note}")
            if "--list" in flags:
                for t in tris[:4]:
                    print("      ", [list(s) for s in t])
    print(f"SUMMARY n={N} m={M}: primes with a {('four' if '--four' in flags else 'three')}-fibre "
          f"pencil below {PMAX}: {[p for p,_ in any_hit]}")

if __name__ == "__main__":
    main()
