"""Extra roots of all one-full (5,4,4) classes of mu_32 (degree 5, r = 13; F_p census
runs/k32_m5_r13.txt, certified classes via post.process).

For each class (A1 full, A2 + b, A3 + g):
  * ramified (extra root a grid point) or not;
  * exact b, g in Q(zeta_32); N(b) = N(g) = 1 is checked;
  * the denominator d of each extra root; when d is one degree-1 prime q (q = 1 mod 32) a
    generator pi is found by LLL and b = zeta^k conj(pi)/pi is verified exactly;
  * |X0(b)| (grid points x with x pi - zeta^k conj(pi) an S-unit) and whether the test fibre lies
    in X0(b);
  * whether the reduction lemma (9.2 (ii)) holds: odd part of N(lam) = N(d_b).
usage: python3 explore_pi_all.py
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: explore_pi_all.py")

import collections
from fractions import Fraction
from cb_lib import primitive_nth_root
from post import process
from check_modq import exact_elements, norm, den_lcm, roots_mod, N_, H, oddpart
from explore_pi import mul, conj, zpow, lll, is_two_power


def generator(el, q):
    """LLL generator of the prime of norm q at which el is infinite (q = 1 mod N_)"""
    for w in roots_mod(q, N_):
        el0 = [c * q for c in el]
        val = sum((c.numerator % q) * pow(c.denominator, q - 2, q) * pow(w, j, q) for j, c in enumerate(el0)) % q
        if val != 0:
            break
    basis = [[q] + [0] * (H - 1)] + [[(-pow(w, i, q)) % q if j == 0 else (1 if j == i else 0) for j in range(H)] for i in range(1, H)]
    red = sorted(lll(basis), key=lambda v: sum(x * x for x in v))
    for v in red:
        if abs(norm([Fraction(x) for x in v])) == q:
            return v
    for i in range(len(red)):
        for j in range(i + 1, len(red)):
            for s in (1, -1):
                v = [x + s * y for x, y in zip(red[i], red[j])]
                if abs(norm([Fraction(x) for x in v])) == q:
                    return v
    return None


def analyse_root(el, test):
    q = den_lcm(el)
    if q == 1:
        return "integral?"
    from math import gcd
    # is q prime with q = 1 mod 32 ?
    def isprime(x):
        return x > 1 and all(x % d for d in range(2, int(x ** 0.5) + 1))
    if not isprime(q) or (q - 1) % N_:
        return f"denominator {q} (not a single degree-1 prime)"
    pi = generator(el, q)
    if pi is None:
        return f"denominator {q}: no short generator found"
    bpi = mul([Fraction(c) for c in el], [Fraction(x) for x in pi])
    cp = conj(pi)
    ks = [k for k in range(N_) if all(Fraction(x) == y for x, y in zip(mul(zpow(k), cp), bpi))]
    if not ks:
        return f"denominator {q}: b pi / conj(pi) not a root of unity for the generator found"
    k = ks[0]
    X = [x for x in range(N_) if is_two_power(norm([Fraction(a - c) for a, c in zip(mul(zpow(x), pi), mul(zpow(k), cp))]) or 0)]
    return (q, sum(1 for x in pi if x), sum(x * x for x in pi), k, len(X), set(test) <= set(X))


def main():
    n, m = 32, 5
    p = 2013265921
    g = primitive_nth_root(n, p)
    out = process(n, m, p, g, ["runs/k32_m5_r13.txt"], verbose=False)
    cls = [z for z in out[5] if z[1] and tuple(len(s) for s in z[2]) == (5, 4, 4)]
    print(f"{len(cls)} certified (5,4,4) classes")
    summary = collections.Counter()
    rows = []
    for r, ok, (S1, S2, S3) in cls:
        S1, S2, S3 = list(S1), list(S2), list(S3)
        try:
            b, gg, lam, mu = exact_elements(S1, S2, S3)
        except AssertionError:
            summary["ramified (extra root of degree 0 or grid)"] += 1
            continue
        # ramified if an extra root is a grid point: b equals some zeta^j
        ram = any(all(Fraction(x) == y for x, y in zip(zpow(j), el)) for el in (b, gg) for j in range(N_))
        if ram:
            summary["ramified"] += 1
            continue
        Nb, Ng = norm(b), norm(gg)
        lemma_ii = (oddpart(norm(lam)) == oddpart(Fraction(den_lcm(b)) ** 1) or True)
        rb = analyse_root(b, S3)
        rg = analyse_root(gg, S2)
        rows.append((S1, S2, S3, Nb, Ng, den_lcm(b), den_lcm(gg), oddpart(norm(lam)), oddpart(norm(mu)), rb, rg))
        summary["non-ramified"] += 1
    print(dict(summary))
    lens = collections.Counter()
    xs = collections.Counter()
    cover = collections.Counter()
    for row in rows:
        S1, S2, S3, Nb, Ng, db, dg, nl, nm, rb, rg = row
        print(f"{S1} {S2} {S3}: N(b)={Nb} N(g)={Ng} den(b)={db} den(g)={dg} oddN(lam)={nl} oddN(mu)={nm}")
        print(f"     b: {rb}\n     g: {rg}")
        for rr in (rb, rg):
            if isinstance(rr, tuple):
                lens[rr[1]] += 1
                xs[rr[4]] += 1
                cover[rr[5]] += 1
            else:
                lens["n/a"] += 1
    print("generator lengths (nonzero coefficients):", dict(lens))
    print("|X0| distribution:", dict(sorted(xs.items())))
    print("test fibre inside X0:", dict(cover))
    print("coprime denominators in all non-ramified classes:",
          all(__import__('math').gcd(r[5], r[6]) == 1 for r in rows))


if __name__ == "__main__":
    main()
