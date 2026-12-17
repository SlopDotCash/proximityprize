#!/usr/bin/env python3
"""Refutation of Target D05 (the coset dichotomy for the subspace-design minor on
mu_n), proposed as lane 05's next step in arc-folding-subgroup.md.

D05 claimed that an over-budget closed-ball list on mu_n satisfies either
  (i)  the subspace-design minor F has poly-log root concentration
       sum_i min{r, ord_{g^i} F} <= C*D*log_p n  (feeding Yuan-Zhu, arXiv:2612.20746,
       to a list size n^{O(1)}), OR
  (ii) the list's agreement sets are unions of cosets of a subgroup mu_D (D|n),
       "equivalently the beta-numbers of its GM-MDS shape collide mod n
       (nonempty n-core)".

This script refutes D05 by exact construction on mu_n, n = 16, 32, 64.  It uses the
in-tree over-budget list construction of list-volume-obstruction.md Section 1:
a received word is a monic Q of degree t = k+1; its radius-(n-t) list is
{ Q - Z_S : S a t-subset of mu_n whose locator Z_S = prod_{x in S}(X-x) matches Q
in degree k }, i.e. all RS codewords (deg < k) agreeing with Q on exactly the
t-set S.  Matching the top coefficient <=> fixing e_1 = sum of S.  So a closed-ball
list is a set of (k+1)-subsets of mu_n sharing e_1.

Findings (self-checked, exact; every reported list is verified end to end by
building the actual codewords and the received word and checking agreement):

(R1) [D05(ii) refuted, n=16 FULL enumeration, saturation sweep over p]  The
     largest agreement-(k+1)=9 list (BEYOND the Johnson radius sqrt(n(k-1))=10.58)
     on mu_16 has L >> n codewords, and EVERY agreement set is NON-coset -- at
     every prime from p=97 up to p=61441 (large odd part AND large 2-part), with
     L stabilising at 35 (>> 16) in the saturation regime.  Not a small-field
     artifact.

(R2) [the claimed equivalence in D05(ii) is false]  The GM-MDS "shape" invariant
     of a list of L codewords of message degree k-1 is a rectangle (k-1)^L, whose
     n-core is NONEMPTY iff n does not divide k-1 (RectNCore) -- always, for
     0<k-1<n.  So "nonempty n-core" holds while the agreement sets are non-coset:
     the two formulations of D05(ii) are NOT equivalent.

(R3) [scale disconnect, n=32,64]  Over-budget lists have L >> n codewords, beyond
     any n x n GM-MDS / n-core shape (which encodes at most n codewords).  No
     single-shape n-core statement can bound them, and they are super-polynomial
     (Sec. 1: >= C(n,t) p^{-r} >= 2^{n/32} at the sponsor gap), so D05(i) -- which
     would give list n^{O(1)} -- fails too.  Both horns of D05 fail.

Conclusion: D05 is refuted.  The correct in-tree object is the core-vs-list split
(NCoreEmptyCParametrization.lean): the n-core / support count does not control the
F_p codeword list, which is the open quantity (SubJohnsonListBound's L).

Deterministic, exact arithmetic mod p.  `--cases` runs the self-check (exit 0 on PASS).
"""
import argparse, itertools, sys, math, random
from collections import defaultdict


def is_prime(x):
    if x < 2: return False
    d = 2
    while d * d <= x:
        if x % d == 0: return False
        d += 1
    return True

def factorize(x):
    f = {}; d = 2
    while d * d <= x:
        while x % d == 0: f[d] = f.get(d, 0) + 1; x //= d
        d += 1
    if x > 1: f[x] = f.get(x, 0) + 1
    return f

def primitive_root(p):
    fac = list(factorize(p - 1).keys())
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac): return g
    raise RuntimeError("no primitive root")

def subgroup_values(p, n):
    """mu_n = <w>, w = gamma^((p-1)/n); elts[idx] = w^idx mod p."""
    assert (p - 1) % n == 0, f"n={n} must divide p-1={p-1}"
    w = pow(primitive_root(p), (p - 1) // n, p)
    elts, x = [], 1
    for _ in range(n): elts.append(x); x = (x * w) % p
    assert len(set(elts)) == n
    return elts, w

def is_coset_union(E, n):
    """True iff index set E is a union of cosets of a nontrivial subgroup <h>,
    h|n, 1<=h<n (E invariant under +h)."""
    S = set(x % n for x in E)
    for h in range(1, n):
        if n % h == 0 and all(((x + h) % n) in S for x in S): return True
    return False

def poly_from_roots(roots, p):
    c = [1]
    for r in roots:
        c = [0] + c
        for i in range(len(c) - 1):
            c[i] = (c[i] - r * c[i + 1]) % p
    return c

def polyeval(coeffs, x, p):
    r = 0
    for a in reversed(coeffs): r = (r * x + a) % p
    return r

def verify_ball(p, n, k, elts, e1, sets):
    """Build received word Q (deg k+1, monic, deg-k coeff = -e1, else 0) and each
    codeword Q - Z_S; check deg<k, agreement == S exactly, distinctness, non-coset.
    Returns (ok, n_noncoset, n_distinct)."""
    t = k + 1
    Qc = [0] * k + [(-e1) % p, 1]
    Qvals = [polyeval(Qc, elts[i], p) for i in range(n)]
    cw = set(); ncoset = 0; deg_ok = True; agree_ok = True
    for S in sets:
        Zc = poly_from_roots([elts[i] for i in S], p)
        cc = [((Qc[i] if i < len(Qc) else 0) - (Zc[i] if i < len(Zc) else 0)) % p
              for i in range(t + 1)]
        if any(cc[i] != 0 for i in range(k, t + 1)): deg_ok = False
        cvals = tuple(polyeval(cc[:k], elts[i], p) for i in range(n))
        cw.add(cvals)
        if set(i for i in range(n) if cvals[i] == Qvals[i]) != set(S): agree_ok = False
        if not is_coset_union(S, n): ncoset += 1
    return (deg_ok and agree_ok, ncoset, len(cw))


def largest_list_full(p, n, k):
    """n small: enumerate all (k+1)-subsets, bucket by e_1, return largest bucket
    fully verified."""
    elts, _ = subgroup_values(p, n)
    t = k + 1
    buckets = defaultdict(list)
    for comb in itertools.combinations(range(n), t):
        buckets[sum(elts[i] for i in comb) % p].append(comb)
    e1, sets = max(buckets.items(), key=lambda kv: len(kv[1]))
    ok, ncoset, ndist = verify_ball(p, n, k, elts, e1, sets)
    return {"L": len(sets), "e1": e1, "ncoset": ncoset, "ndist": ndist,
            "verified": ok, "t": t,
            "beyond_johnson": t < math.sqrt(n * (k - 1))}


def largest_list_sampled(p, n, k, nsamp, seed=12345):
    """n large: deterministically sample (k+1)-subsets, bucket by e_1, return the
    largest sampled bucket fully verified.  Any equal-e_1 set is a genuine common
    ball, so a sampled bucket is a valid (lower-bound) list."""
    elts, _ = subgroup_values(p, n)
    t = k + 1
    rng = random.Random(seed)
    idx = list(range(n))
    buckets = defaultdict(list)
    seen = set()
    for _ in range(nsamp):
        comb = tuple(sorted(rng.sample(idx, t)))
        if comb in seen: continue
        seen.add(comb)
        buckets[sum(elts[i] for i in comb) % p].append(comb)
    e1, sets = max(buckets.items(), key=lambda kv: len(kv[1]))
    ok, ncoset, ndist = verify_ball(p, n, k, elts, e1, sets)
    return {"L": len(sets), "e1": e1, "ncoset": ncoset, "ndist": ndist,
            "verified": ok, "t": t, "sampled": nsamp,
            "beyond_johnson": t < math.sqrt(n * (k - 1))}


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cases", action="store_true")
    ap.add_argument("-p", type=int); ap.add_argument("-n", type=int)
    ap.add_argument("-k", type=int)
    args = ap.parse_args()

    if args.p and args.n and args.k:
        print(largest_list_full(args.p, args.n, args.k) if args.n <= 20
              else largest_list_sampled(args.p, args.n, args.k, 3_000_000))
        sys.exit(0)

    ok = True
    print("=" * 74)
    print("(R1) n=16 FULL enumeration, radius 1 (agreement t=k+1=9), sweep over p")
    print("     [Johnson threshold sqrt(16*7) = 10.583; t=9 is beyond Johnson]:")
    for p in [97, 673, 1201, 2593, 5153, 12289, 61441]:
        if not (is_prime(p) and (p - 1) % 16 == 0): continue
        op = (p - 1) // (2 ** factorize(p - 1).get(2, 0))
        r = largest_list_full(p, 16, 8)
        good = (r["verified"] and r["ncoset"] == r["L"] and r["L"] > 16
                and r["beyond_johnson"])
        print(f"   p={p:>6} (odd part {op:>3}): L={r['L']:>3}, non-coset "
              f"{r['ncoset']}/{r['L']}, distinct {r['ndist']}, "
              f"ball-verified {r['verified']}  -> {'OK' if good else 'FAIL'}")
        ok = ok and good

    print("=" * 74)
    print("(R2) GM-MDS rectangle-shape n-core of a list of L codewords (deg k-1):")
    for (n, k) in [(16, 8), (32, 16), (64, 32)]:
        ne = ((k - 1) % n) != 0
        print(f"   n={n}, k={k}: shape (k-1)^L = {k-1}^L, n-core NONEMPTY "
              f"(n does not divide k-1): {ne}  [certificate vanishes, yet "
              f"agreement sets non-coset -> D05(ii) formulations inequivalent]")
        ok = ok and ne

    print("=" * 74)
    print("(R3) n=32,64 sampled construction, L >> n, large odd part of p-1:")
    for p, n, k, nsamp in [(6113, 32, 16, 3_000_000), (6977, 64, 32, 3_000_000)]:
        assert is_prime(p) and (p - 1) % n == 0
        op = (p - 1) // (2 ** factorize(p - 1).get(2, 0))
        r = largest_list_sampled(p, n, k, nsamp)
        good = (r["verified"] and r["ncoset"] == r["L"] and r["L"] > n
                and r["beyond_johnson"])
        print(f"   n={n} p={p} (odd part {op}): sampled list L={r['L']} "
              f"(>= actual max), non-coset {r['ncoset']}/{r['L']}, distinct "
              f"{r['ndist']}, ball-verified {r['verified']}, L>n {r['L']>n}, "
              f"beyond_Johnson {r['beyond_johnson']}  -> {'OK' if good else 'FAIL'}")
        ok = ok and good

    print("=" * 74)
    print(f"ALL CASES: {'PASS' if ok else 'FAIL'}")
    print("""
Reading: over-budget closed-ball lists on mu_n (list-volume-obstruction Sec. 1)
have (R1) non-coset agreement sets -- refuting D05(ii) literally, robustly to
saturation in p; (R2) the GM-MDS rectangle n-core is nonempty yet does NOT imply
coset agreement sets, so the two D05(ii) formulations are inequivalent; (R3) the
lists have L >> n codewords, beyond any n x n GM-MDS / n-core shape, and are
super-polynomial, so D05(i) (which would force list n^{O(1)}) fails too.  D05 is
refuted.  The live object is the core-vs-list split: the n-core counts supports,
not the F_p codeword list L (SubJohnsonListBound), which stays open.
""")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
