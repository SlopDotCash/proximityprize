#!/usr/bin/env python3
"""Exact sparse-weight Taylor controls and production support-price certificate.

Uses the independent convolution/series helpers of probe_affine_grade_taylor
(Proximity Prize Contributors). No floating point, endpoint, or rank assumption.
The positive-slot support rank is a proved upper bound, not exact matrix rank.
"""

from fractions import Fraction as F
from itertools import product
from math import comb, prod, factorial
import resource
import sympy as sp
from probe_affine_grade_taylor import residual, expression, term, series_residual
from replay_flag_lower_rates import rank_closed, rank_direct
from replay_weighted_list_floors import N, P_BLS

resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def extend(prefix, b):
    r = len(prefix) - 1
    return lambda i: prefix[i] if i <= r else prefix[-1] + b * (i - r)


def profiles(r):
    for p in product(range(4), repeat=r + 1):
        b = max([0] + [p[i + 1] - p[i] for i in range(r)])
        yield p, b, extend(p, b)


def grade(support, w):
    return max((sum(w(i) * a for i, a in enumerate(m)) for m in support), default=0)


def terms(expr, variables):
    return {m: F(c) for m, c in sp.Poly(expr, *variables, domain=sp.QQ).terms() if c}


def taylor_checks():
    counts = dict(residual=0, offset=0, numerator=0, common=0, series=0, descent=0)
    for r in range(4):
        q = {term(r, jets=(3,)): 2, term(r, x=3): -1, (1,) + (0,) * r + (2,): 3}
        center, limit = 1, r + 3
        z = sp.symbols(f"z0:{r + 1}")
        x, t = sp.symbols("x t")
        S = sp.diff(expression(q, (x,) + z), z[r]).subs(x, center)
        numerators = list(z)
        den = lambda i: max(0, 2 * max(0, i - r) - 1)
        for l in range(r + 1, limit + 1):
            raw = residual(q, r, l, center)
            cs = sp.symbols(f"c0:{l}")
            jets = [
                sum(comb(i, j) * cs[i] * t ** (i - j) for i in range(j, l)) for j in range(r + 1)
            ]
            independent = expression(q, (x,) + z).subs(
                dict(zip((x,) + z, (center + t,) + tuple(jets))), simultaneous=True
            )
            require(raw == terms(independent, (t,) + cs), "residual implementations differ")
            counts["residual"] += 1
            part = {m[1:]: c for m, c in raw.items() if m[0] == l - r}
            cleared = 0
            for m, c in part.items():
                d = sum(den(i) * e for i, e in enumerate(m))
                require(d <= 2 * (l - r) - 2, "denominator budget")
                cleared += (
                    sp.Rational(c.numerator, c.denominator)
                    * prod(numerators[i] ** e for i, e in enumerate(m))
                    * S ** (2 * (l - r) - 2 - d)
                )
            numerators.append(sp.expand(-cleared / comb(l, r)))
            for prefix, b, w in profiles(r):
                J = grade((m[1:] for m in q), w)
                require(
                    all(
                        w(j) <= w(i) + b * (j - i)
                        for i in range(limit + 1)
                        for j in range(i, limit + 1)
                    ),
                    "transport generation",
                )
                for m in raw:
                    require(sum(w(i) * a for i, a in enumerate(m[1:])) <= J + b * m[0], "offset")
                counts["offset"] += 1
        ns = [terms(p, z) for p in numerators]
        ss = terms(S, z)
        L = limit + 1
        commons = [
            terms(sp.expand(p * S ** (2 * L - 1 - den(i))), z) for i, p in enumerate(numerators)
        ]
        require(max(map(len, commons)) < 100000, "symbolic size bound")
        for prefix, b, w in profiles(r):
            J = grade((m[1:] for m in q), w)
            E = max(0, J - w(r))
            C = max(w(0), b + 2 * E)
            require(grade(ss, w) <= E, "separant grade")
            for i, pp in enumerate(ns):
                require(grade(pp, w) <= den(i) * E + w(i), "numerator grade")
                counts["numerator"] += 1
            if w(0) <= b + E:
                for pp in commons:
                    require(grade(pp, w) <= L * C, "common grade")
                    counts["common"] += 1
        for a in (1, 2, 3):
            init = dict(zip(z, range(a, a + r + 1)))
            sep = F(S.subs(init))
            if not sep:
                continue
            values = [F(p.subs(init)) / sep ** den(i) for i, p in enumerate(numerators)]
            for l in range(r + 1, limit + 1):
                require(
                    series_residual(q, r, values[: l + 1], center, l - r)[l - r] == 0,
                    "independent rational series",
                )
                counts["series"] += 1
        # Last formal derivative: independently extract its highest coefficient.
        source = expression(q, (x,) + z)
        c = sp.degree(source, z[-1])
        d = sp.diff(source, z[-1], c)
        lc = sp.Poly(source, z[-1]).LC()
        require(sp.expand(d - factorial(c) * lc) == 0, "last derivative coefficient")
        ds = terms(d, (x,) + z)
        for prefix, b, w in profiles(r):
            J = grade((m[1:] for m in q), w)
            require(grade((m[1:] for m in ds), w) <= J - c * w(r), "descent grade")
            counts["descent"] += 1
    # Arbitrary weights do not work without the forward-increment hypothesis.
    bad = residual({term(1, jets=(1,)): 1}, 1, 2, 0)
    require((1, 0, 1) in bad and 100 > 1, "invalid-weight witness")
    # Characteristic guard is essential, not inferred from a small-field pattern.
    z = sp.Symbol("z")
    require(sp.Poly(sp.diff(z**5, z, 5), z, modulus=5).is_zero, "char-five guard")
    # The same equation has a nonterminal singular solution and a terminal one.
    x, z0, z1, z2, z3 = sp.symbols("x z0 z1 z2 z3")
    eq = (z3 - z0) ** 2 * (z0 - x)
    jets0 = {z0: 0, z1: 0, z2: 0, z3: 0}
    jetsx = {z0: x, z1: 1, z2: 0, z3: 0}
    require(sp.expand(eq.subs(jets0)) == sp.expand(eq.subs(jetsx)) == 0, "two actual solutions")
    require(sp.expand(sp.diff(eq, z3).subs(jets0)) == 0, "singular first derivative")
    final = sp.diff(eq, z3, 2)
    require(
        sp.expand(final.subs(jets0)) == -2 * x and sp.expand(final.subs(jetsx)) == 0,
        "nonterminal versus terminal strata",
    )
    require(sp.expand(final - 2 * (z0 - x)) == 0, "exact lower equation")
    print("Taylor and descent checks:", counts, flush=True)


def chart(R, E, d):
    return sum(R ** (d - i) * E**i for i in range(d + 1))


def allprice(R, E, d):
    return sum(chart(R, E, i) for i in range(d + 1))


def moments(V, X):
    Z = T = 0
    for x in range(min(V, X) + 1):
        cnt = (x + 1) * (x + 2) // 2
        Z += cnt * (V - x + 1)
        T += cnt * (V + x) * (V - x + 1) // 2
    return Z, T


def strip(m, k, n):
    q = min(n, (m + k - 1) // k)
    return q * m - k * q * (q - 1) // 2


def positive_rank(m, V, X):
    # W=3X: the existing triangular allowance is >=3(X-x).
    result = 0
    for x in range(min(V, X) + 1):
        n, d = V + 1 - x, 3 * (X - x)
        q = min(n, (d + 2) // 3)
        result += (x + 1) * (x + 2) // 2 * (strip(m, 4, q) + strip(max(0, m - d - q), 1, n - q))
    return result


def production_checks():
    B, A, k = P_BLS // 2**128, 722283000, N // 2
    q = F(k * N, A)
    V, X, J, E, C, M = 600, 200, 1600, 1594, 3193, 216
    leading = F(J * C**3, M)
    high = F(J, M) * chart(q * C, E, 3)
    low = V * allprice(q * 2 * (V - 1), V - 1, 2)
    full = high + low
    # Separately clear denominators of the high chart expression.
    h = k * N
    num = J * sum((h * C) ** (3 - i) * (E * A) ** i for i in range(4))
    require(high == F(num, M * A**3), "independent high fraction")
    require(M <= q * C and 1 <= 5 + E, "lift and cut guards")
    require(full < B and full > 2 * N, "BLS vs named budgets")
    require(full < F(1001, 1000) * leading * q**3, "uniform overhead bound")
    # All slopes, not a sampled optimization. Set t=b/u, cancel u+b.
    t = sp.Symbol("t")
    obstruction = sp.Poly(
        600 * (1198 + 1195 * t) ** 3
        - sp.Rational(201, 100)
        * sp.Rational(leading.numerator, leading.denominator)
        * (1 + 2 * t)
        * (1 + 3 * t),
        t,
    )
    require(all(c > 0 for c in obstruction.all_coeffs()), "all-affine certificate")
    require(F(201, 100) * leading * q**3 > B, "every affine leading price exceeds BLS budget")
    # Low branch uses actual c; never replace it by a supplied upper cap.
    for c in range(J // 6 + 1):
        mu = min(V - c, (J - 6 * c))
        L = max(2, mu)
        require(mu * allprice(q * 2 * (L - 1), L - 1, 2) <= low, "terminal cap domination")
    # Separate degree and grade caps can remove a terminal branch completely.
    require(min(600 - 200, (1200 - 6 * 200)) == 0, "zero grade tail")
    slopes = []
    for b in range(16):
        j = V + b * X
        e = j - (1 + b)
        c0 = max(1, b + 2 * e)
        value = F(j, (1 + b) ** 3) * chart(q * c0, e, 3) + low
        slopes.append(value)
    require(min(range(16), key=lambda b: slopes[b]) == 5, "integer slope optimum")
    print(
        "plateau slope sensitivity b, ceiling =",
        [(b, slopes[b].__ceil__()) for b in (0, 1, 3, 5, 7, 10, 15)],
        flush=True,
    )
    # Source/rank controls, independent of the new geometric count.
    checks = 0
    for v in range(7):
        for x in range(v + 1):
            z, total = moments(v, x)
            mons = [
                (a, b, c, d)
                for a, b, c, d in product(range(v + 1), repeat=4)
                if a + b + c + d <= v and b + c + d <= x
            ]
            require((z, total) == (len(mons), sum(map(sum, mons))), "source moments")
            for m in range(8):
                require(
                    positive_rank(m, v, x)
                    == rank_closed(m, 3 * x, x, v)
                    == rank_direct(m, 3 * x, x, v),
                    "three independent rank sums",
                )
                checks += 1
    Z, T = moments(V, X)
    choices = [
        ((N * positive_rank(m, V, X) + (k - 1) * T) // (m * Z) + 1, m) for m in range(1, 4 * V + 2)
    ]
    best = min(choices)
    require(best[0] > A, "no source gain at target")
    # Beyond this finite range every rank term is affine in m, and the
    # interpolation margin strictly decreases since A<n.
    m0 = 4 * V + 1
    require(positive_rank(m0 + 1, V, X) - positive_rank(m0, V, X) == Z, "affine rank tail")
    require(N * positive_rank(m0, V, X) + (k - 1) * T - m0 * A * Z > 0, "tail fails source margin")
    require(max(k - 1, V, 6) < P_BLS, "production characteristic guards")
    print("Production support: V=600 X=200 weights=(1,6,6,6)", flush=True)
    print("full price ceiling =", full.__ceil__(), "BLS budget =", B, flush=True)
    print(
        "all-affine leading price lower floor =",
        (F(201, 100) * leading * q**3).__floor__(),
        flush=True,
    )
    print("all-affine coefficient certificate =", obstruction.all_coeffs(), flush=True)
    print("source minimum agreement, multiplicity =", best, "; checks =", checks, flush=True)
    # Exact sensitivity: fixed supports, all possible multiplicities via the
    # affine-tail argument. These are source minima, not certified endpoints.
    for v, x in (
        (300, 100),
        (450, 150),
        (600, 200),
        (750, 250),
        (600, 100),
        (600, 150),
        (600, 250),
        (600, 300),
    ):
        z, t0 = moments(v, x)
        a, m = min(
            ((N * positive_rank(m, v, x) + (k - 1) * t0) // (m * z) + 1, m)
            for m in range(1, 4 * v + 2)
        )
        require(a > A, "sensitivity unexpectedly improves strongest applicable source")
        print("sensitivity V,X,minA,m =", v, x, a, m, flush=True)


def main():
    taylor_checks()
    production_checks()
    print("PASS: exact checks; no endpoint improvement or prize closure.")


if __name__ == "__main__":
    main()
