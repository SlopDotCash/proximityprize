"""Controls for half-successor-log-tangent.md. Requires Python 3.10 or later.

Tests include punctured lists over F_17, tangent expansions over both named
primes, four auxiliary matrices where U=z^s, and exact rational jets.
These controls alone cannot decide a production instance.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import isqrt, prod


def test_patterns():
    # Reconstruct error sets from four-fiber-quadratic-characters.md.
    p = 17
    cases = [
        (
            "six",
            {2: 2, 3: 10, 4: 4, 5: 3, 14: 1},
            [
                (1, [8, 10, 11, 12, 13, 16]),
                (11, [7, 8, 9, 10, 15, 16]),
                (5, [6, 7, 8, 11, 12, 15]),
            ],
            4,
            2,
            2,
        ),
        (
            "five",
            {5: 3, 7: 5, 10: 7, 13: 12, 15: 5},
            [
                (1, [6, 8, 9, 12, 14, 16]),
                (12, [2, 3, 4, 9, 12, 14]),
                (14, [2, 4, 6, 8, 11, 16]),
            ],
            2,
            2,
            3,
        ),
        (
            "triple",
            {4: 4, 6: 16, 9: 10, 13: 1, 15: 14},
            [
                (1, [2, 3, 7, 10, 11, 14]),
                (2, [3, 5, 7, 8, 10, 12]),
                (5, [2, 8, 11, 12, 14, 16]),
            ],
            3,
            1,
            3,
        ),
    ]
    H = set(range(1, 17))

    def f(roots, x):
        return prod(x - r for r in roots) % p

    for name, y, heads, t, rho, extra in cases:
        val = [[0] + [b * f(roots, x) % p for b, roots in heads] for x in range(17)]
        E = [{x for x in H - {1} if val[x][i] != y.get(x, 0)} for i in range(4)]
        assert all(len(e) == 5 for e in E)
        good = []
        for tri in combinations(range(4), 3):
            meets = [E[i] & E[j] for i, j in combinations(tri, 2)]
            if all(len(e) == 1 for e in meets) and len(set.union(*meets)) == 3:
                good.append(set(tri))
        assert len(good) == t

        def pencil(i, j, k, E=E, val=val):
            a, b, c = (
                E[u] - (E[v] | E[w]) for u, v, w in ((i, j, k), (j, k, i), (k, i, j))
            )
            assert all(len(S) == 3 for S in (a, b, c))
            x = min(c)
            coef = f(b, x) * pow(f(a, x), -1, p) % p
            assert {x for x in H if (coef * f(a, x) - f(b, x)) % p == 0} == c
            for x in H:
                assert (
                    (val[x][k] - val[x][i]) * coef * f(a, x)
                    - (val[x][k] - val[x][j]) * f(b, x)
                ) % p == 0
            return a, b, c, coef

        tests = 0
        for left, right in permutations(good, 2):
            for i, j in permutations(left & right):
                (k,) = left - right
                (other,) = right - left
                a, b, c, alpha = pencil(i, j, k)
                u, v, w, beta = pencil(i, j, other)
                assert not (a | u) & (b | v)
                num = (a - u) | (v - b)
                den = (b - v) | (u - a)
                assert len(num) == len(den) == rho and not num & den
                sites = w - (a | b | c)
                assert len(sites) == extra and sites == E[other] - (E[i] | E[j] | E[k])
                for x in sites:
                    assert f(a | b | num | den, x) != 0
                    assert (
                        alpha * f(a, x) * beta * f(den, x) - f(b, x) * alpha * f(num, x)
                    ) % p == 0
                tests += 1
        print(
            name,
            "triangles",
            t,
            "ordered and oriented checks",
            tests,
            "rho",
            rho,
            "extra",
            extra,
        )


def test_jets(p):
    # Expand the homogeneous numerator for B-a with t=T-a.
    # v=u-1, L=2v'^2-vv''. B-a=(tL-2vv')/L.
    def mul(f, g):
        v = [0] * (len(f) + len(g) - 1)
        for i, a in enumerate(f):
            for j, b in enumerate(g):
                v[i + j] = (v[i + j] + a * b) % p
        return v

    def deriv(f):
        return [(i * c) % p for i, c in enumerate(f) if i]

    def sub(f, g):
        return [(x - y) % p for x, y in zip(f, g)]

    count = 0
    for a in (1, 7, p - 1):
        for b in (0, 5, p - 3):
            for c in (0, 4, p - 2):
                v = [0, a, b, c, 17, 9]
                d = deriv(v)
                L = sub(mul([2], mul(d, d)), mul(v, deriv(d)))
                num = sub([0] + L, mul([2], mul(v, d)))
                assert L[0] != 0 and num[:3] == [0, 0, 0]
                assert num[3] == 2 * (b * b - a * c) % p
                count += 1
    # z(z^3+2)-(2z^3+1)=(z-1)^3(z+1)
    assert mul(mul([-1, 1], [-1, 1]), mul([-1, 1], [1, 1])) == [p - 1, 2, 0, p - 2, 1]
    print("p", p, "jet checks", count)


# A prime containing all roots of unity of orders 9 and 15.
p_matrix = 1801


def check(s, rho):
    p = p_matrix
    assert all(p % i for i in range(2, isqrt(p) + 1))
    assert (p - 1) % (3 * s) == 0
    g = next(
        i for i in range(2, p) if all(pow(i, (p - 1) // q, p) != 1 for q in (2, 3, 5))
    )
    w = pow(g, (p - 1) // (3 * s), p)
    assert pow(w, 3 * s, p) == 1
    assert len({pow(w, i, p) for i in range(3 * s)}) == 3 * s
    q, h, ell = 3 * s, 14, 5 * s
    # Let M=z^s-x^rho and P=z^q-1. G = zA+PMC.
    # The constraints at a are A = -P'(a)MC and
    # A_z = -P''(a)MC/2-P'(a)(MC)_z. Also [z^(ell+1)]G = 0.
    # Solve as sparse row equations over F_p.
    cols = [(0, i, j) for i in range(h + 1) for j in range(ell + 1)]
    cols += [(1, i, j) for i in range(h - rho + 1) for j in range(s + 2)]
    index = {c: i for i, c in enumerate(cols)}
    basis = {}

    def process(row):
        row = {index[k]: v % p for k, v in row.items() if v % p}
        while row:
            b = min(row)
            if b not in basis:
                inv = pow(row[b], -1, p)
                basis[b] = {k: v * inv % p for k, v in row.items()}
                return
            scale = row[b]
            for k, v in basis[b].items():
                r = (row.get(k, 0) - scale * v) % p
                if r:
                    row[k] = r
                else:
                    row.pop(k, None)

    for i in range(h + 1):
        top = {(0, i, ell): 1}
        if i <= h - rho:
            top[(1, i, s + 1)] = 1
        process(top)
        for t in range(q):
            a = pow(w, t, p)
            for order in (0, 1):
                row = defaultdict(int)
                for j in range(ell + 1):
                    row[0, i, j] += pow(a, j, p) if not order else j * pow(a, j - 1, p)
                for j in range(s + 2):
                    for shift, power, sign in ((0, s, 1), (rho, 0, -1)):
                        if 0 <= i - shift <= h - rho:
                            r = power + j
                            coeff = (
                                q * pow(a, q - 1 + r, p)
                                if not order
                                else (q * (q - 1) // 2 + q * r) * pow(a, q - 2 + r, p)
                            )
                            row[1, i - shift, j] += sign * coeff
                process(row)
    nullity = len(cols) - len(basis)
    assert nullity >= 2 * (h + 1) - rho * (s + 2)
    print(
        "auxiliary matrix",
        s,
        rho,
        "columns",
        len(cols),
        "rank",
        len(basis),
        "nullity",
        nullity,
        "required",
        2 * (h + 1) - rho * (s + 2),
    )


def check_production():
    test_patterns()
    for s, rho in product((3, 5), (1, 2)):
        check(s, rho)
    for p0 in (2**158 + 192 * 2**30 + 1, 2**159 + 13 * 2**30 + 1):
        assert p0 > 100 * 2**60
        test_jets(p0)
    n = 2**30
    p = 2**158 + 192 * n + 1
    H = 14
    D = n // 4 - 1
    for s, rho, loss in product((3, 5), (1, 2), (0, 1)):
        m = D // s
        assert s * m == D and 2 * H < m
        q, ell = 3 * s, 5 * s
        # G=zA+PMC. Top coefficient zero and two remaining jet equations per mark.
        cols = (H + 1) * (ell + 1) + (H - rho + 1) * (s + 2)
        rows = (H + 1) * (1 + 2 * q)
        forced = 3 * q * m + s * m - loss
        upper = n + 3 * m - 2
        remainder = max(0, H + ell * m + upper - forced + 1)
        kernel = cols - rows - remainder
        assert kernel > 0
        dcases = [
            d
            for d in range(ell + 1)
            if 2 * d >= 3 * q
            and 2 * H - 2 + (2 * d - 3 * q) * m >= 2 * m - 2
            and d * m - 2 * d * H <= upper
        ]
        print(
            "outer",
            s,
            "rho",
            rho,
            "lost",
            loss,
            "identity dimension >=",
            kernel,
            "possible d",
            dcases,
        )
        if s == 5:
            assert not dcases
            continue
        assert dcases == [15]
        cmin = 15 * m - 30 * H - n - m
        removed = 2 * cmin - rho - loss
        ht = max(4 * m - 4, 4 * m + H - rho) - removed
        print(" c >=", cmin, "common >=", removed, "ratio height <=", ht)
        assert cmin == 2 * m - 424 and ht <= 865 and ht + H <= 1000
        assert s * m - loss > ht + H and p > 100 * n * n

    # Multidegree ledger. 'union' takes the largest degree of summed terms.
    def times(*terms):
        return tuple(map(sum, zip(*terms)))

    def union(*terms):
        return tuple(map(max, zip(*terms)))

    X = (1, 0, 0)
    W = (0, 0, 1)
    J = (1000, 4, 0)
    K = (1000, 0, 0)
    A = (H, 15, 0)
    diag = (H, 16, 0)
    JK = times(J, K)
    E = union(times(J, K), times(J, K, W))
    # v=N/L for w^2=J/K
    N = union(times(W, A, X, JK), times(diag, JK), times(X, diag, E))
    L = times(X, diag, JK)

    def deriv(t):
        # 2JK D, assuming degree in w at most one, d_w removes w.
        assert t[2] <= 1
        if not t[2]:
            return times(JK, W, t)
        return union(times(JK, t), times(JK, W, t), times((t[0], t[1], 0), W, E))

    res = union(
        times(X, X, deriv(N), L),
        times(X, X, deriv(L), N),
        times(X, JK, N, L),
        times(JK, L, L),
        times(JK, X, X, N, N),
    )
    assert res[2] <= 2
    lift = times((res[0], res[1], 0), union(J, K))
    norm = times(lift, lift, union(J, K))
    print("N,L,residual,cleared linear,norm", N, L, res, lift, norm)
    assert norm[0] < m and res[0] <= 10000 and res[1] <= 100
    Y = times(union(times(X, N), L), (1000, 2, 0))
    assert Y[0] <= 4000 and Y[1] <= 30
    branch = (4 * 30 - 2) * 4000
    assert branch < n and branch + 58 * n < p
    print(
        "Y bidegree <=",
        Y[:2],
        "critical resultant x <=",
        branch,
        "max weight",
        branch + 58 * n,
    )

    # Exact jets in t, computed by the quotient rule modulo t^3.
    def add(a, b):
        return tuple(x + y for x, y in zip(a, b))

    def mul(a, b):
        return tuple(sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(3))

    def inv(a):
        return (1 / a[0], -a[1] / a[0] ** 2, a[1] ** 2 / a[0] ** 3 - a[2] / a[0] ** 2)

    def c(a):
        return (F(a), F(0), F(0))

    def scale(a, b):
        return mul(c(a), b)

    def pow_jet(a, m):
        ans = c(1)
        for i in range(m):
            ans = mul(ans, a)
        return ans

    checks = 0
    # T=x^3+2x; V(x,z)=9x^4+12x^2+4+b(z-T(x)); pullback T'^2.
    for k, x0, b in product((8, 16, 19), (2, -3, 4), (1, 7, -3)):
        x = (F(x0), F(1), F(0))
        u = pow_jet(x, k)
        w = add(scale(3, pow_jet(x, 2)), c(2))
        F0 = mul(mul(pow_jet(add(u, c(-1)), 2), w), inv(scale(k, pow_jet(x, k - 1))))
        log = (F0[1] / F0[0], 2 * F0[2] / F0[0] - (F0[1] / F0[0]) ** 2, F(0))
        tx = add(add(scale(36, pow_jet(x, 3)), scale(24, x)), scale(-b, w))
        correction = scale(F(1, 2), mul(add(tx, scale(b, w)), inv(mul(w, w))))
        v = add(log, scale(-1, add(correction, inv(x))))
        v0 = scale(k, mul(inv(x), mul(add(u, c(1)), inv(add(u, c(-1))))))
        assert v[:2] == v0[:2]
        assert v[1] == -v[0] / x0 + (F(k * k, x0 * x0) - v[0] ** 2) / 2
        xv = mul(x, v)
        y = mul(add(xv, c(k)), inv(add(xv, c(-k))))
        assert y[:2] == u[:2] and y[1] == k * y[0] / x0
        checks += 1
    print("differential checks over Q", checks)
    # At a moving root with alpha'=b, test that the two demanded coefficients differ.
    for a, b in product((1, 2, 5, -7), (1, 3, 11, -2)):
        assert 2 * (F(a) - b) / a != 2 * (-F(a) - b) / (-a)
    print("opposite-sheet sign checks", 16)

    # All possible outer factors, without relying on a monodromy restriction.
    divs = {d for d in range(1, isqrt(D) + 1) if D % d == 0}
    divs.update({D // d for d in divs})
    survivors = []
    for s in sorted(divs - {1, D}):
        m = D // s
        assert m >= 3 and m % 2 and s % 2
        lower = (9 * s + 1) // 2 * m
        upper = n + 3 * m - 2
        assert lower - upper == ((s - 5) // 2) * m - 2
        if lower <= upper:
            survivors.append(s)
    assert survivors == [3, 5]
    print("proper outer divisors", len(divs) - 2, "fixed-contact survivors", survivors)


if __name__ == "__main__":
    check_production()
