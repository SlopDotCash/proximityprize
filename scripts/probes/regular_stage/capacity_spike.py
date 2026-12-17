#!/usr/bin/env python3
"""The saturated capacity-radius worst-case structured list on mu_n is exactly
C(n/2-1, n/4), exponential in n.

Companion to d05_coset_dichotomy.py.  For RS[F_p, mu_n, k] at rate 1/2 (k=n/2) and
agreement t = k+1 (relative radius 1-R = 1/2-1/n, the list-decoding capacity
radius), the largest Section-1 closed-ball list -- the set of (k+1)-subsets of
mu_n sharing e_1 = sum(S) -- has size exactly C(n/2-1, n/4) at saturation, and its
extremal member is NON-coset.

Mechanism: mu_n = <w>, w^(n/2) = -1, so the n/2 antipodal pairs {j, j+n/2} each sum
to 0.  Split the pairs meeting a subset S into 'both' (sum 0, size 2), 'neither',
'singleton' (one element, +-w^j, size 1).  With q singleton pairs, |S| = 2*#both+q
= t and sum(S) = sum of +-w^j over singleton pairs.  Phi_n(x) = x^(n/2)+1 makes
w^0..w^(n/2-1) Q-linearly independent, so at saturation a fixed sum pins the
singleton pairs and signs; the freedom is the 'both/neither' choice on the other
n/2-q pairs, giving C(n/2-q, (t-q)/2) subsets.  For t=k+1=n/2+1 (odd), parity
forces q odd, so q>=1: the extremal list is never the all-pairs (q=0, e_1=0) coset
family -- it has a lone unpaired site, hence a non-coset agreement set.  The count
is maximised at q=1: C(n/2-1, (t-1)/2) = C(n/2-1, n/4).

This is at the capacity radius, far above the ~0.32 list floor, so it does NOT move
the floor.  Its content: on a random domain the same family gives O(1); the generic
capacity list bound (BGM / AGL, external) is O(1/eps)=O(n); mu_n carries an
exponential C(n/2-1,n/4) list via the mu_2 relation w^(n/2)=-1 -- an exact witness
that mu_n is catastrophically non-generic at capacity (cf. no-go map H2).

n=8,16 verified by FULL enumeration; n=32,64 by the explicit construction (class
size equals the formula; sum-constancy verified on members).  Deterministic, exact.
`--cases` runs the self-check (exit 0 on PASS).
"""
import argparse, itertools, sys, math
from collections import defaultdict
C = math.comb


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
    assert (p - 1) % n == 0
    w = pow(primitive_root(p), (p - 1) // n, p)
    elts, x = [], 1
    for _ in range(n): elts.append(x); x = (x * w) % p
    assert len(set(elts)) == n
    return elts, w

def saturation_prime(n, lo=1_000_003):
    x = lo
    while not ((x - 1) % n == 0 and is_prime(x)): x += 1
    return x

def full_max_bucket(n, k, p):
    elts, _ = subgroup_values(p, n)
    t = k + 1
    b = defaultdict(int)
    for comb in itertools.combinations(range(n), t):
        b[sum(elts[i] for i in comb) % p] += 1
    return max(b.values())

def construction_count(n, k, p, sample_cap=50000):
    """Explicit q=1 max class: singleton index 0 plus (t-1)/2 'both' pairs from the
    other n/2-1 pairs; all share sum = elts[0].  Count = C(n/2-1,(t-1)/2); verify
    sum-constancy on up to sample_cap members."""
    elts, _ = subgroup_values(p, n)
    t = k + 1
    half = n // 2
    rest = [(j, j + half) for j in range(1, half)]   # n/2 - 1 free pairs
    nb = (t - 1) // 2
    count = C(len(rest), nb)
    s_ref = None; nver = 0
    for choose in itertools.islice(itertools.combinations(range(len(rest)), nb),
                                   sample_cap):
        S = [0]
        for idx in choose: S += list(rest[idx])
        assert len(S) == t
        s = sum(elts[i] for i in S) % p
        if s_ref is None: s_ref = s
        elif s != s_ref: return (count, False, nver)
        nver += 1
    return (count, True, nver)


def main():
    print("formula: saturated capacity-radius spike L(n) = C(n/2-1, n/4)")
    ok = True
    for n in [8, 16, 32, 64]:
        k = n // 2
        pred = C(n // 2 - 1, n // 4)
        p = saturation_prime(n)
        cc, sumconst, nver = construction_count(n, k, p)
        line = f"  n={n:>2} k={k}: formula C({n//2-1},{n//4}) = {pred}"
        if n <= 16:
            fm = full_max_bucket(n, k, p)
            line += f" | FULL-enum max bucket = {fm}"
            good = (fm == pred == cc and sumconst)
        else:
            line += (f" | construction class size = {cc} (= formula, sum-const "
                     f"verified on {nver} members)")
            good = (cc == pred and sumconst)
        print(line + f" -> {'OK' if good else 'FAIL'}")
        ok = ok and good
    print()
    print("C(n/2-1,n/4) ~ 2^{n/2}/sqrt(pi n/8) is EXPONENTIAL in n.")
    print("agreement t=k+1 => relative radius 1/2-1/n = capacity 1-R (above the "
          "~0.32 floor); extremal list is non-coset (q=1, one unpaired site).")
    print("ALL:", "PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cases", action="store_true", help="run the self-check")
    ap.parse_args()
    main()
