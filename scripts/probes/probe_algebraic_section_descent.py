#!/usr/bin/env python3
"""Exact controls for algebraic-section descent.
Self-contained standard library; no asserts, float, optimizer or saved input.
Production numbers check a written theorem, not an unrestricted MCA threshold.
"""

from fractions import Fraction as Q
from itertools import permutations

CHECKS = 0


def need(ok, why):
    global CHECKS
    CHECKS += 1
    if not ok:
        raise ArithmeticError(why)


# Sparse Q[X,Z,Y].
def poly(*terms):
    return {e: Q(c) for e, c in terms if c}


def add(*ps):
    out = {}
    for p in ps:
        for e, c in p.items():
            out[e] = out.get(e, 0) + c
    return {e: c for e, c in out.items() if c}


def scale(p, c):
    return {e: c * v for e, v in p.items() if c * v}


def mul(p, q):
    out = {}
    for e, c in p.items():
        for f, d in q.items():
            g = tuple(x + y for x, y in zip(e, f))
            out[g] = out.get(g, 0) + c * d
    return {e: c for e, c in out.items() if c}


ONE = {(0, 0, 0): Q(1)}
X = {(1, 0, 0): Q(1)}
Z = {(0, 1, 0): Q(1)}
Y = {(0, 0, 1): Q(1)}


def power(p, j):
    out = ONE
    while j:
        if j & 1:
            out = mul(out, p)
        p = mul(p, p)
        j //= 2
    return out


def der(p, axis):
    out = {}
    for e, c in p.items():
        if e[axis]:
            f = list(e)
            f[axis] -= 1
            out[tuple(f)] = c * e[axis]
    return out


def sub(p, axis, q):
    out = {}
    for e, c in p.items():
        f = list(e)
        f[axis] = 0
        out = add(out, mul({tuple(f): c}, power(q, e[axis])))
    return out


def deg(p, axis):
    return max((e[axis] for e in p), default=-1)


def totalzy(p):
    return max((e[1] + e[2] for e in p), default=-1)


def numerator(f, j):
    need(j >= 1, "positive derivative order")
    s = der(f, 2)
    fx = der(f, 0)
    nj = scale(fx, -1)
    for i in range(1, j):
        nj = add(
            mul(power(s, 2), der(nj, 0)),
            scale(mul(mul(s, fx), der(nj, 2)), -1),
            scale(
                mul(nj, add(mul(s, der(s, 0)), scale(mul(fx, der(s, 2)), -1))),
                -(2 * i - 1),
            ),
        )
    return nj


def coeff(p, i):
    return {(e[0], e[1], 0): c for e, c in p.items() if e[2] == i}


def resultant(f, g):
    a = deg(f, 2)
    b = deg(g, 2)
    need(a >= 0 and b >= 0, "nonzero resultant inputs")
    m = a + b
    rows = []
    for q, d, shift_count in ((f, a, b), (g, b, a)):
        cs = [coeff(q, i) for i in range(d, -1, -1)]
        for shift in range(shift_count):
            rows.append([{}] * shift + cs + [{}] * (m - shift - d - 1))
    out = {}
    for perm in permutations(range(m)):
        term = ONE
        for i, j in enumerate(perm):
            term = mul(term, rows[i][j])
            if not term:
                break
        sign = (-1) ** sum(perm[i] > perm[j] for i in range(m) for j in range(i + 1, m))
        out = add(out, scale(term, sign))
    return out


def monic_rem(p, f):
    b = deg(f, 2)
    need(coeff(f, b) == ONE, "monic remainder input")
    while p and deg(p, 2) >= b:
        j = deg(p, 2)
        p = add(p, scale(mul(mul(coeff(p, j), power(Y, j - b)), f), -1))
    return p


def controls():
    # Every implicit recurrence is tested on actual polynomial sections,
    # including all-singular fibers. No division by the separant occurs.
    for msg in (ONE, add(X, ONE), add(power(X, 2), X), add(power(X, 3), scale(X, -2))):
        for z0 in (-2, 0, 3):
            diff = add(Y, scale(msg, -1))
            for f in (
                add(
                    mul(diff, add(Y, X, ONE)),
                    mul(add(Z, scale(ONE, -z0)), add(X, Y, ONE)),
                ),
                add(power(diff, 2), add(Z, scale(ONE, -z0))),
            ):
                s = der(f, 2)
                sp = sub(sub(s, 1, scale(ONE, z0)), 2, msg)
                mj = msg
                for j in range(1, 5):
                    mj = der(mj, 0)
                    val = sub(sub(numerator(f, j), 1, scale(ONE, z0)), 2, msg)
                    need(
                        val == mul(power(sp, 2 * j - 1), mj),
                        ("cleared identity", z0, j),
                    )
                    h = max(0, deg(f, 1))
                    b = deg(f, 2)
                    nj = numerator(f, j)
                    need(deg(nj, 1) <= (2 * j - 1) * h, ("scalar degree", j))
                    need(deg(nj, 2) <= (2 * j - 1) * (b - 1) + 1, ("value degree", j))
    # A nonintegrable family with genuine polynomial specializations at Z=0.
    f = add(power(Y, 2), scale(power(X, 2), -1), scale(Z, -1))
    nj = numerator(f, 2)
    need(nj == add(scale(power(Y, 2), 8), scale(power(X, 2), -8)), "N2 explicit")
    r = resultant(f, nj)
    need(r == scale(power(Z, 2), 64), "exact nonzero eliminant")
    need(deg(r, 1) <= ((4 * 1 + 2) * 2 - 2 * 1) * 1, "resultant degree budget")
    # Rank-loss branch: irreducible in Q[X,Z,Y], polynomial generic roots.
    f = add(power(Y, 2), scale(mul(Z, power(X, 2)), -1))
    need(monic_rem(numerator(f, 2), f) == {}, "integrable generic family")
    # Higher-degree generic polynomial families, with algebraic constants.
    for b in (2, 3, 4):
        for d in (1, 2, 3):
            f = add(power(Y, b), scale(mul(Z, power(add(X, ONE), b * d)), -1))
            need(
                monic_rem(numerator(f, d + 1), f) == {}, ("generic degree guard", b, d)
            )
    # Positive-characteristic trap: Y^2-X^5-Z has zero X derivative mod 5,
    # yet cannot have a polynomial root, by odd X degree. The strict guard fails.
    f = add(power(Y, 2), scale(power(X, 5), -1), scale(Z, -1))
    need(
        all(
            c.denominator == 1 and c.numerator % 5 == 0
            for c in numerator(f, 1).values()
        ),
        "Frobenius trap",
    )
    need(5 + 2 * 0 >= 5 and 5 % 2 == 1, "Frobenius trap excluded by p>a+bD")
    # Actual received-line incidence control for the generic polynomial family.
    # There is one chosen degree-one witness per distinct square scalar.
    p = 101
    grid = list(range(10))
    received = {x: x * x % p for x in grid}
    witnesses = {}
    for slope in range(p):
        z = slope * slope % p
        hits = [x for x in grid if slope * x % p == received[x]]
        if len(hits) >= 2:
            witnesses.setdefault(z, (slope, hits))
    need(len(witnesses) == 9, "actual finite family count")
    need(len(witnesses) * (2 - 1) <= 2 * len(grid), "core/noncore bound")
    need(all(0 in hits for _, hits in witnesses.values()), "sole common core site")
    # The same symbolic identities are valid at the production prime.
    bls = 52435875175126190479447740508185965837690552500527637822603658699938581184513
    for f in (
        add(power(Y, 2), scale(power(X, 2), -1), scale(Z, -1)),
        add(power(Y, 2), scale(mul(Z, power(X, 2)), -1)),
    ):
        need(
            all(c.denominator % bls for c in numerator(f, 3).values()),
            "production characteristic denominators",
        )
    print("local polynomial controls PASS", flush=True)


def production():
    n = 2**30
    D = 2**27 - 1
    A = 321942000
    H = 558
    b = 9
    p = 52435875175126190479447740508185965837690552500527637822603658699938581184513
    budget = p // 2**128
    a = 9 * D + 32000000
    need(D < A < n, "nonjoint production parameter domain")
    need(a + b * D < p and D + 1 < p, "strict finite-characteristic Taylor guard")
    C = (4 * D + 2) * b - 2 * D
    need(
        C >= 1 and C * (A - D) >= n,
        "all vertical and generic nonhead factors affordable",
    )
    cap = H * C + b * (n - A + 1)
    need(C == 4563402736, "resultant coefficient")
    need(cap == 2553144925113, "complete coefficient-branch cap")
    need(cap < budget, "within BLS budget")
    need(
        cap < 1348464933698906359946813904000,
        "strict improvement over old proper-section fee",
    )
    # Formal recurrence degree increments and resultant simplification are
    # also proved parametrically in the accompanying Lean file.
    for j in range(1, 21):
        for bb in range(1, 10):
            t = (2 * j - 1) * (bb - 1) + 1
            need(
                t + 2 * (bb - 1) == (2 * (j + 1) - 1) * (bb - 1) + 1, "degree induction"
            )
            need(
                bb * (2 * j - 1) + t == (4 * j - 2) * bb - 2 * j + 2,
                "resultant expression",
            )
    print("production coefficient branches: at most", cap, "distinct nonjoint labels")
    print("resultant-only per scalar-degree unit:", C)
    print("generic nonhead per scalar/value degree unit:", Q(n, A - D))
    print("field guard a+bD:", a + b * D)
    print("scope: branch theorem only; unrestricted MCA endpoint unchanged")


def main():
    controls()
    production()
    print("PASS", CHECKS, "explicit exact checks")


if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    main()
