#!/usr/bin/env python3
"""Why the linear-size-field RS list bounds (Yuan-Zhu 2612.20746, AGG26b,
Guruswami-Wang folded RS) are vacuous on the full multiplicative subgroup mu_n.

The near-capacity O(1/eps) list bound of Yuan-Zhu rests on a root-equidistribution
step (their eq. around line 304 of the arXiv text):

    sum_i  min{r, ord_{g^i} F}  <=  n * D / p  +  o(n),

where F is a nonzero F_p-combination of the order-r minors of the subspace-design
matrix, deg F = D, and the g^i are the n evaluation points.  The bound is proved
by showing the roots of F equidistribute among ALL p-1 powers of a PRIMITIVE
element, so the first n powers (an arc) get only their fair share ~ n*D/(p-1).

Their evaluation sets are (Thm 1.1) an arc {1,gamma,...,gamma^{n-1}} of a primitive
gamma (order p-1 >> n), or (Thm 1.3 / Rmk 1.5) a union of c = n/m cosets of a
subgroup mu_m with c >= ceil(log2 n), dilatable by S={1,gamma,...,gamma^{s-1}} to
|E*S| <= 2n.

The prize code uses E = mu_n, the SINGLE coset (c=1) of the order-m=n subgroup,
whose ratio generator g has order EXACTLY n.  This script verifies, by exact
arithmetic on small instances, the two reasons the hypothesis and the root bound
both fail for E = mu_n:

  (A) Dilation test: E = mu_n is invariant under multiplication by its own
      generator (g*mu_n = mu_n), and any dilation by an outside primitive gamma
      lands on a disjoint coset, so |E*S| = s*n (s = ceil(log2 n)), NOT <= 2n.
      Condition (b) of Thm 1.3 fails by a factor s/2 ~ (log2 n)/2.  For the arc
      E' = {1,gamma,...,gamma^{n-1}} it holds: |E'*S| = n + O(log n).

  (B) Root-concentration test: a degree-D divisor F of X^n-1 has ALL D of its
      roots inside E = mu_n, so sum_i min{r,ord} >= D, while the Yuan-Zhu bound
      n*D/p is < 1 for D < p/n.  The bound is violated by the full factor p/n.
      The SAME polynomial on the primitive arc E' has only ~1 root in E'
      (roots of X^n-1 are spaced (p-1)/n apart along the primitive orbit),
      matching the equidistribution prediction n*D/(p-1).

Deterministic, exact.  No dependence on the paper's constants.
"""
import argparse, sys


def is_prime(x):
    if x < 2:
        return False
    if x % 2 == 0:
        return x == 2
    d = 3
    while d * d <= x:
        if x % d == 0:
            return False
        d += 2
    return True


def factorize(x):
    f = {}
    d = 2
    while d * d <= x:
        while x % d == 0:
            f[d] = f.get(d, 0) + 1
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        f[x] = f.get(x, 0) + 1
    return f


def primitive_root(p):
    """Least primitive root mod p (p prime)."""
    fac = list(factorize(p - 1).keys())
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac):
            return g
    raise RuntimeError("no primitive root")


def subgroup(gamma, p, n):
    """mu_n = <w>, w = gamma^((p-1)/n), returned as a sorted set."""
    assert (p - 1) % n == 0
    w = pow(gamma, (p - 1) // n, p)
    s = set()
    x = 1
    for _ in range(n):
        s.add(x)
        x = (x * w) % p
    assert len(s) == n, "n must equal the group order"
    return s, w


def dilate_size(E, gamma, p, s):
    """|E * {1,gamma,...,gamma^{s-1}}|."""
    out = set()
    mult = 1
    for _ in range(s):
        for e in E:
            out.add((e * mult) % p)
        mult = (mult * gamma) % p
    return len(out)


def ceil_log2(n):
    b = n.bit_length()
    return b - 1 if (1 << (b - 1)) == n else b


def det_mod(M, p):
    """Determinant of integer matrix M modulo prime p, by Gaussian elimination."""
    M = [row[:] for row in M]
    nrows = len(M)
    det = 1
    for col in range(nrows):
        piv = next((r for r in range(col, nrows) if M[r][col] % p != 0), None)
        if piv is None:
            return 0
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = (-det) % p
        inv = pow(M[col][col], p - 2, p)
        det = (det * M[col][col]) % p
        for r in range(col + 1, nrows):
            f = (M[r][col] * inv) % p
            if f:
                for c in range(col, nrows):
                    M[r][c] = (M[r][c] - f * M[col][c]) % p
    return det % p


def homds_certificate(beta, w, p, n):
    """GM-MDS/HOMDS certificate det(w^{beta_j * i}) over mu_n = <w>, w of order n.
    Returns (det mod p, n_core_empty, corank = n - #distinct(beta mod n))."""
    M = [[pow(w, (beta[j] * i) % n, p) for j in range(n)] for i in range(n)]
    d = det_mod(M, p)
    res = sorted(b % n for b in beta)
    distinct = len(set(res))
    return d, (distinct == n), n - distinct


def beta_of_partition(lam, n):
    """beta_j = lambda_j + (n-1-j) for a partition lam (len n, weakly decreasing)."""
    assert len(lam) == n
    return [lam[j] + (n - 1 - j) for j in range(n)]


def run(p, n, D, k=None, verbose=True):
    if k is None:
        k = n // 2                       # rate 1/2 by default
    assert is_prime(p), f"{p} not prime"
    assert (p - 1) % n == 0, f"n={n} must divide p-1={p-1}"
    assert n & (n - 1) == 0, "n should be a power of two (prize domain)"
    gamma = primitive_root(p)
    mu, w = subgroup(gamma, p, n)
    s = ceil_log2(n)

    # ---- (A) dilation / condition-(b) test -------------------------------
    es_mu = dilate_size(mu, gamma, p, s)                       # E = mu_n
    arc = [pow(gamma, i, p) for i in range(n)]                 # E' = primitive arc
    es_arc = dilate_size(set(arc), gamma, p, s)

    # ---- (B) root-concentration test -------------------------------------
    # F = product over a size-D subset of mu_n of (X - root): a divisor of X^n-1.
    # deterministic subset: the first D elements of mu_n in <w> order.
    roots_mu = []
    x = 1
    for _ in range(D):
        roots_mu.append(x)
        x = (x * w) % p
    roots_mu = set(roots_mu)
    conc_in_mu = len(roots_mu & mu)            # == D: all roots land in mu_n
    conc_in_arc = len(roots_mu & set(arc))     # how many of those roots sit on the arc
    yz_bound = n * D / p                        # Yuan-Zhu allowance n*D/p
    fair_share_arc = n * D / (p - 1)            # equidistribution prediction for the arc

    if verbose:
        print(f"p = {p}  (p-1 = {p-1}, factor 2-part/odd split: "
              f"2^{factorize(p-1).get(2,0)} * odd)")
        print(f"n = {n}   gamma(primitive) = {gamma}   w=gamma^((p-1)/n)={w} (order {n})")
        print(f"s = ceil(log2 n) = {s}")
        print("  --- (A) dilation test  |E * S|,  Yuan-Zhu Thm1.3(b) needs <= 2n = "
              f"{2*n} ---")
        print(f"     E = mu_n   : |E*S| = {es_mu:>6}  = {es_mu/n:.3g} * n   "
              f"{'OK' if es_mu <= 2*n else 'FAILS condition (b)'}")
        print(f"     E'= prim arc: |E*S| = {es_arc:>6}  = {es_arc/n:.3g} * n   "
              f"{'OK' if es_arc <= 2*n else 'FAILS'}")
        print(f"  --- (B) root-concentration test, F = size-{D} divisor of X^n-1 ---")
        print(f"     roots of F inside E = mu_n : {conc_in_mu} of {D}  (fraction "
              f"{conc_in_mu/D:.3g})")
        print(f"     roots of F inside E'= arc  : {conc_in_arc} of {D}  (fraction "
              f"{conc_in_arc/D:.3g})")
        print(f"     Yuan-Zhu allowance n*D/p        = {yz_bound:.4g}")
        print(f"     equidistribution share n*D/(p-1)= {fair_share_arc:.4g}")
        print(f"     violation factor on mu_n (roots/allowance) = "
              f"{conc_in_mu/yz_bound:.4g}  (~ p/n = {p/n:.4g})")

    # ---- (C) the same coset obstruction via the in-tree HOMDS certificate -----
    # H1 (HOMDSSmoothObstruction): det(zeta^{beta_j i}) over mu_n is nonzero iff
    # the beta-numbers are distinct mod n (n-core empty).  n-core nonempty is a
    # cyclic/coset condition -- the SAME obstruction as the root concentration.
    # (a) capacity-regime interior rectangle a^h (h = n/2 parts of size a); H1 says
    #     its n-core is nonempty when n does not divide a -> certificate vanishes.
    # (b) a "staircase" generic shape with beta = {0,1,...,n-1} (n-core empty) ->
    #     certificate nonzero.
    homds = None
    if n <= 64:
        a_rect = max(1, k - 1)              # interior rectangle height ~ (k-1)
        h = n // 2
        lam_rect = [a_rect] * h + [0] * (n - h)
        beta_rect = beta_of_partition(lam_rect, n)
        d_rect, empty_rect, cork_rect = homds_certificate(beta_rect, w, p, n)
        lam_gen = [0] * n                   # beta = (n-1, n-2, ..., 0): distinct mod n
        beta_gen = beta_of_partition(lam_gen, n)
        d_gen, empty_gen, cork_gen = homds_certificate(beta_gen, w, p, n)
        homds = {"rect_det0": d_rect == 0, "rect_ncore_nonempty": not empty_rect,
                 "rect_corank": cork_rect, "gen_det_nonzero": d_gen != 0,
                 "gen_ncore_empty": empty_gen}
        if verbose:
            print(f"  --- (C) HOMDS certificate det(zeta^(beta_j i)) over mu_n (H1) ---")
            print(f"     capacity rectangle a^(n/2), a={a_rect}: det==0 ? {d_rect==0}; "
                  f"n-core nonempty ? {not empty_rect}; corank={cork_rect}")
            print(f"     generic staircase beta=(n-1..0): det!=0 ? {d_gen!=0}; "
                  f"n-core empty ? {empty_gen}")
            print(f"     -> vanishing <=> n-core nonempty <=> beta collide mod n "
                  f"(a coset/cyclic condition), matching (det==0)==(not empty): "
                  f"{(d_rect==0)==(not empty_rect) and (d_gen==0)==(not empty_gen)}")
    # Real claim: mu_n fails the dilation condition (|E*S| > 2n); the primitive
    # arc satisfies it (|E*S| <= 2n); and every root of the X^n-1 divisor F lands
    # in mu_n, so the root count exceeds the Yuan-Zhu allowance n*D/p.
    # |mu_n*S| = min(s, (p-1)//n) * n  (it caps at p-1 once S wraps the coset set).
    cosets = (p - 1) // n
    ok_demo = (es_mu == min(s, cosets) * n) and (es_mu > 2 * n) \
        and (es_arc <= 2 * n) and (conc_in_mu == D) and (conc_in_mu > yz_bound)
    if homds is not None:
        # H1 consistency: det==0 <=> n-core nonempty, for both shapes; and the
        # capacity rectangle is degenerate (vanishes) while the generic one is not.
        ok_demo = ok_demo and homds["rect_det0"] and homds["rect_ncore_nonempty"] \
            and homds["gen_det_nonzero"] and homds["gen_ncore_empty"]
    return {
        "p": p, "n": n, "s": s, "D": D,
        "es_mu": es_mu, "es_arc": es_arc,
        "conc_in_mu": conc_in_mu, "conc_in_arc": conc_in_arc,
        "yz_bound": yz_bound, "homds": homds, "ok_demo": ok_demo,
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cases", action="store_true",
                    help="run the built-in deterministic case list and self-check")
    ap.add_argument("-p", type=int, help="prime p (n must divide p-1)")
    ap.add_argument("-n", type=int, help="subgroup order n (power of two)")
    ap.add_argument("-D", type=int, help="degree of the test divisor F (<= n)")
    args = ap.parse_args()

    if args.p and args.n:
        D = args.D or (args.n // 2)
        r = run(args.p, args.n, D)
        sys.exit(0 if r["ok_demo"] else 1)

    # default: deterministic case list.  Each p is prime with n | p-1 and a large
    # odd part of p-1 (so the primitive orbit is much longer than n).
    cases = [
        (97, 16, 8),          # p-1 = 96 = 2^5 * 3
        (193, 64, 32),        # p-1 = 192 = 2^6 * 3
        (7681, 512, 100),     # p-1 = 7680 = 2^9 * 15
        (12289, 1024, 200),   # p-1 = 12288 = 2^12 * 3
        (40961, 4096, 500),   # p-1 = 40960 = 2^13 * 5
        (65537, 1024, 300),   # p-1 = 2^16 ; large 2-part, odd part 1
        (786433, 256, 100),   # p-1 = 2^18 * 3 ; n small vs orbit
    ]
    allok = True
    for p, n, D in cases:
        print("=" * 78)
        r = run(p, n, D)
        allok = allok and r["ok_demo"]
        print(f"  demo invariants hold: {r['ok_demo']}")
    print("=" * 78)
    print(f"ALL CASES: {'PASS' if allok else 'FAIL'}")
    print("""
Reading:
 * |mu_n * S| = min(s, (p-1)/n) * n  (s = ceil(log2 n)): the full subgroup never
   satisfies the Yuan-Zhu / subspace-design dilation condition |E*S| <= 2n,
   because mu_n is a single coset and each power of a primitive gamma moves it to
   a disjoint coset.  (On the small test primes with few cosets the product caps
   at p-1, but it is still > 2n.)  For the prize, (p-1)/n ~ 2^226 >> s=30, so
   |mu_n*S| = 30n.  The primitive arc E' satisfies |E'*S| = n + O(log n) <= 2n.
 * Every root of a divisor F of X^n-1 lies in mu_n, so the root-count the list
   bound must control equals deg F, exceeding the allowance n*deg F/p by the
   factor p/n.  On the primitive arc the same roots are spread (p-1)/n apart, so
   only ~1 lands on the arc: equidistribution holds there and fails on mu_n.
Hence the linear-size-field near-capacity list bound gives nothing for the prize
code RS[F_p, mu_{2^30}, k]; the binding configurations are exactly the coset /
divisor-of-X^n-1 structures where the equidistribution step is maximally violated.
""")
    sys.exit(0 if allok else 1)


if __name__ == "__main__":
    main()
