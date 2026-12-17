#!/usr/bin/env python3
"""Exact controls for apolar-spare-graph.md; standard library only.

These finite controls and production integer calculations do not decide
existence of an exceptional production locator. No repository code is imported.
"""

from collections import Counter
from random import Random
from itertools import permutations
import argparse


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def trim(a, p):
    a = [x % p for x in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def add(a, b, p):
    c = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        c[i] += x
    for i, x in enumerate(b):
        c[i] += x
    return trim(c, p)


def scale(a, c, p):
    return trim([c * x for x in a], p)


def mul(a, b, p):
    c = [0] * max(0, len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return trim(c, p)


def power(a, j, p):
    c = [1]
    for _ in range(j):
        c = mul(c, a, p)
    return c


def divmod_poly(a, b, p):
    a, b = trim(a, p), trim(b, p)
    require(bool(b), "polynomial division by zero")
    q = [0] * max(0, len(a) - len(b) + 1)
    inv = pow(b[-1], -1, p)
    while a and len(a) >= len(b):
        j = len(a) - len(b)
        c = a[-1] * inv % p
        q[j] = c
        for k, x in enumerate(b):
            a[j + k] = (a[j + k] - c * x) % p
        a = trim(a, p)
    return trim(q, p), a


def quotient(a, b, p):
    q, r = divmod_poly(a, b, p)
    require(not r, "nonexact polynomial quotient")
    return q


def gcd_poly(a, b, p):
    while b:
        _, r = divmod_poly(a, b, p)
        a, b = b, r
    return scale(a, pow(a[-1], -1, p), p) if a else []


def evaluate(a, x, p):
    y = 0
    for c in reversed(a):
        y = (y * x + c) % p
    return y


def derivative(a, p):
    return trim([j * a[j] for j in range(1, len(a))], p)


def vanisher(xs, p):
    a = [1]
    for x in xs:
        a = mul(a, [-x, 1], p)
    return a


def rank(rows, p):
    a = [[x % p for x in row] for row in rows]
    if not a:
        return 0
    r = 0
    for j in range(len(a[0])):
        s = next((s for s in range(r, len(a)) if a[s][j]), None)
        if s is None:
            continue
        a[r], a[s] = a[s], a[r]
        z = pow(a[r][j], -1, p)
        a[r] = [(x * z) % p for x in a[r]]
        for s in range(r + 1, len(a)):
            z = a[s][j]
            if z:
                a[s] = [(x - z * y) % p for x, y in zip(a[s], a[r])]
        r += 1
        if r == len(a):
            break
    return r


def locator(ell, t, p):
    e = 3 * ell
    a = [0] * (e + 1)
    for j in range(ell + 1):
        a[e - 3 * j] = pow(t, j, p)
    return a


def locator_t_derivative(ell, t, p):
    a = [0] * (3 * ell + 1)
    for j in range(1, ell + 1):
        a[3 * ell - 3 * j] = j * pow(t, j - 1, p) % p
    return trim(a, p)


def bivariate_remainder_x(poly, ell, p):
    """Remainder modulo sum_{j=0}^l T^j X^(3l-3j), monic in X."""
    a = {key: value % p for key, value in poly.items() if value % p}
    e = 3 * ell
    while True:
        key = max((k for k in a if k[1] >= e), key=lambda k: k[1], default=None)
        if key is None:
            return a
        it, ix = key
        c = a.pop(key)
        for j in range(1, ell + 1):
            k = (it + j, ix - 3 * j)
            z = (a.get(k, 0) - c) % p
            if z:
                a[k] = z
            else:
                a.pop(k, None)


def production():
    n = 2**30
    e = n // 4 - 1
    ell = e // 3
    m = e + 2
    require((n, e, ell) == (1073741824, 268435455, 89478485), "production values")
    require(3 * ell == e and n == 4 * e + 4 and ell > 16, "production residue class")
    require(e * m // (ell - 1) == 3 * e + 15, "active-coordinate upper bound")
    table = []
    for t in range(7):
        active = 3 * e + 9 + t
        defects = ell * (t + 3)
        full = active - defects
        require(ell * active - m * e == defects, "defect incidence count")
        require((ell - 1) * defects + ell * full == m * e, "total incidence count")
        require(full == ell * (6 - t) + 9 + t and full >= 0, "full-coordinate count")
        require(e - 5 - (n - active) == t, "inactive division degree")
        table.append((t, active, defects, full))
    require(ell * (6 - 7) + 9 + 7 < 0, "degree-seven exclusion")
    require(4 * ell - m == ell - 2 == 89478483, "unmarked defect lower bound")
    require(table[-1] == (6, 805306380, 805306365, 15), "last row")
    print("Production table (t, active, defects, full):")
    for row in table:
        print(" ", *row)


def cubic_control():
    p, n, k, ell = 73, 64, 32, 5
    e = 3 * ell
    require(len({pow(5, i, p) for i in range(p - 1)}) == p - 1, "F73 generator")
    core = {pow(5, i + 4 * j, p) for i in range(3) for j in range(18)}
    domain = sorted(core | set(sorted(set(range(p)) - core)[: n - len(core)]))
    labels = sorted({pow(x, 3, p) for x in core})
    require(len(core) == 54 and len(domain) == 64 and len(labels) == 18, "control sets")
    K, A = vanisher(domain, p), vanisher(core, p)
    inactive = quotient(K, A, p)
    Sall = vanisher(labels, p)
    require(len(inactive) - 1 == e - 5, "inactive degree")
    # W=1: lambda_0 is moment e-1, and lambda_1 is minus moment e+2.
    # Check K - Sall(T)*inactive(X) is identically zero modulo the bivariate locator.
    identity = {(0, j): c for j, c in enumerate(K) if c}
    for it, a in enumerate(Sall):
        for ix, b in enumerate(inactive):
            identity[it, ix] = (identity.get((it, ix), 0) - a * b) % p
    require(not bivariate_remainder_x(identity, ell, p), "ambient W^3 K = S R identity")

    row0, row1 = K[e:], scale(K[e + 3 :], -1, p)
    require(k <= len(row1) - 1 < n - e, "nonjoint degree certificate")
    Kp = derivative(K, p)
    inv_deriv = {x: pow(evaluate(Kp, x, p), -1, p) for x in domain}
    supports = {}
    for t in range(p):
        moments = [(int(j == e - 1) - t * int(j == e + 2)) % p for j in range(n - k)]
        word = {
            x: (evaluate(row0, x, p) + t * evaluate(row1, x, p)) % p for x in domain
        }
        measured = [
            sum(word[x] * inv_deriv[x] * pow(x, j, p) for x in domain) % p
            for j in range(n - k)
        ]
        require(measured == moments, "actual syndrome moments")
        f = locator(ell, t, p)
        hankel = [moments[j : j + e + 1] for j in range(n - k - e)]
        require(rank(hankel, p) == e, "finite catalecticant rank")
        require(
            all(sum(a * b for a, b in zip(row, f)) % p == 0 for row in hankel),
            "locator apolarity",
        )
        roots = {x for x in domain if evaluate(f, x, p) == 0}
        if len(roots) != e:
            continue
        Q = vanisher(set(domain) - roots, p)
        q = scale(Q[e + 3 :], -pow(t, ell + 1, p), p)
        require(len(q) <= k, "decoding polynomial degree")
        require(
            {x for x in domain if evaluate(q, x, p) != word[x]} == roots,
            "exact codeword error support",
        )
        supports[t] = roots
    require(sorted(supports) == labels, "complete finite hit census")
    require(
        set(Counter(x for D in supports.values() for x in D).values()) == {ell},
        "saturated incidence",
    )
    for omitted in labels:
        retained = [t for t in labels if t != omitted]
        counts = Counter(x for t in retained for x in supports[t])
        require(set(counts) == core, "deletion changed active coordinates")
        require(set(counts.values()) == {ell - 1, ell}, "deleted occurrence profile")
        defects = {x for x, count in counts.items() if count == ell - 1}
        require(defects == supports[omitted], "constant-graph defect support")
        C = locator(ell, omitted, p)
        require(
            gcd_poly(C, derivative(C, p), p) == [1], "nonreduced spare intersection"
        )
        require(quotient(A, C, p), "defect vanisher does not divide active vanisher")
        S = vanisher(retained, p)
        require(mul(S, [-omitted, 1], p) == Sall, "deleted parameter factor")
        require(len(core) - (3 * e + 9) == 0, "deleted spare degree")
        for t in retained:
            ft = locator(ell, t, p)
            require(
                gcd_poly(ft, locator_t_derivative(ell, t, p), p) == [1],
                "unexpected repeated marked root",
            )
        # This is the full coefficient-span / tangent rank test, not just
        # a check of the displayed constant spare label.
        f0, f1 = locator(ell, omitted, p), locator_t_derivative(ell, omitted, p)
        require(
            rank([f0, f1 + [0] * (e + 1 - len(f1))], p) == 2,
            "failed parameter immersion",
        )
    print(
        "F73 control: all 73 ranks and actual rows; 18 deletions; exact bivariate identity."
    )


def moment_value(poly, index, p):
    return (poly[index] if index < len(poly) else 0) % p


def graph_controls():
    rng = Random(20261217)
    checks = roots_checked = nonzero_residues = 0
    for p in (73, 193, 1009):
        for ell in (2, 3, 5):
            e = 3 * ell
            for t in (0, 1, 2):
                for _ in range(5):
                    while True:
                        a = [rng.randrange(p) for _ in range(t)] + [1]
                        b = [rng.randrange(p) for _ in range(t)] + [rng.randrange(1, p)]
                        if gcd_poly(a, b, p) == [1]:
                            break
                    F = []
                    for j in range(ell + 1):
                        coefficient = mul(power(b, j, p), power(a, ell - j, p), p)
                        F = add(F, [0] * (e - 3 * j) + coefficient, p)
                    require(len(F) - 1 == e + ell * t, "graph specialization degree")

                    def nu(g):
                        return (
                            moment_value(mul(a, g, p), e - 1, p)
                            - moment_value(mul(b, g, p), e + 2, p)
                        ) % p

                    limit = e + 1 - (ell + 1) * t
                    require(limit >= 0, "substitution test outside proven range")
                    for j in range(limit + 1):
                        require(nu([0] * j + F) == 0, "substituted apolarity identity")
                    for x in range(p):
                        if evaluate(F, x, p):
                            continue
                        require(
                            evaluate(a, x, p) != 0, "root over a pole in cubic control"
                        )
                        rho = evaluate(b, x, p) * pow(evaluate(a, x, p), -1, p) % p
                        fx = locator(ell, rho, p)
                        qF = quotient(F, [-x, 1], p)
                        qf = quotient(fx, [-x, 1], p)
                        original = (
                            moment_value(qf, e - 1, p)
                            - rho * moment_value(qf, e + 2, p)
                        ) % p
                        expected = pow(evaluate(a, x, p), ell + 1, p) * original % p
                        require(nu(qF) == expected, "graph socle identity")
                        require(expected != 0, "unit residue vanished")
                        roots_checked += 1
                        nonzero_residues += int(expected != 0)
                    checks += 1
    require(
        roots_checked > 100 and roots_checked == nonzero_residues,
        "insufficient residue controls",
    )
    print(
        f"Graph controls: {checks} polynomial identities; {roots_checked} nonzero root residues."
    )
    # Degree-three boundary: no unavailable moments are silently supplied.
    ell = 89478485
    e = 3 * ell
    require((ell + 1) * 3 - 1 == e + 2 > e + 1, "degree-three multiplier boundary")
    require(e + 3 * ell == 2 * e > (2 * e + 1 - 3) + 1, "degree-three support boundary")


def determinant_poly(matrix, p):
    n = len(matrix)
    out = []
    for sigma in permutations(range(n)):
        inversions = sum(sigma[i] > sigma[j] for i in range(n) for j in range(i + 1, n))
        term = [(-1) ** inversions]
        for i in range(n):
            term = mul(term, matrix[i][sigma[i]], p)
        out = add(out, term, p)
    return out


def dual_controls():
    p = 1009
    checked = 0
    for ell in (2, 3, 5):
        moments = [[] for _ in range(2 * ell)]
        moments[ell - 1] = [1]
        moments[ell] = [0, 0, 0, -1]
        H0 = [[moments[i + j] for j in range(ell)] for i in range(ell)]
        H1 = [[moments[i + j + 1] for j in range(ell)] for i in range(ell)]
        unit = determinant_poly(H0, p)
        require(len(unit) == 1 and unit[0] != 0, "dual Gram unit")
        for t in range(7):
            a = [2] + [0] * max(0, t - 1) + ([1] if t else [])
            b = [3] + [1] * t
            if gcd_poly(a, b, p) != [1]:
                b[0] += 1
            require(gcd_poly(a, b, p) == [1], "dual graph coprimality")
            F = []
            for j in range(ell + 1):
                term = mul(power(b, j, p), power(a, ell - j, p), p)
                F = add(F, [0] * (3 * ell - 3 * j) + term, p)
            matrix = [
                [
                    add(mul(b, H0[i][j], p), scale(mul(a, H1[i][j], p), -1, p), p)
                    for j in range(ell)
                ]
                for i in range(ell)
            ]
            require(
                determinant_poly(matrix, p) == scale(F, unit[0], p),
                "dual cubic Hankel determinant identity",
            )
            checked += 1

    c, v = [1, 1, 0, 1], [3, 0, 2, 1]
    f = [scale(c, -2, p), scale(mul(c, v, p), -2, p), [1]]
    half = pow(2, -1, p)
    m = [scale(v, -half, p), [half], [], c]
    det_coeff = [
        add(mul(m[1], m[3], p), scale(mul(m[2], m[2], p), -1, p), p),
        add(mul(m[1], m[2], p), scale(mul(m[0], m[3], p), -1, p), p),
        add(mul(m[0], m[2], p), scale(mul(m[1], m[1], p), -1, p), p),
    ]
    require(
        det_coeff == [scale(z, -pow(4, -1, p), p) for z in f], "noncubic determinant"
    )
    D = mul(c, add(mul(c, mul(v, v, p), p), [2], p), p)
    require(
        len(D) - 1 == 12 and gcd_poly(D, derivative(D, p), p) == [1],
        "geometric integrality discriminant control",
    )
    conic = [
        [1],
        c,
        mul(c, v, p),
        power(c, 2, p),
        mul(power(c, 2, p), v, p),
        mul(power(c, 2, p), power(v, 2, p), p),
    ]
    width = max(map(len, conic))
    require(
        rank([z + [0] * (width - len(z)) for z in conic], p) == 6,
        "coefficient curve could be a conic",
    )
    # Direct syndrome certificate for the noncubic locator; no matrix solver
    # and no imported apolar theorem are used by this finite check.
    lam0 = [0, 0, 710, 0, 299, 299, 710, 411, 0, 897, 598, 766, 934, 785]
    lam1 = [0, 0, 0, 0, 0, 0, 0, 0, 355, 299, 710, 841, 504, 1]
    for r in range(4):
        for j in range(8):
            value = 0
            if r < 3:
                value += sum(z * lam0[j + k] for k, z in enumerate(f[r]))
            if r > 0:
                value += sum(z * lam1[j + k] for k, z in enumerate(f[r - 1]))
            require(value % p == 0, "noncubic apolar coefficient relation")
    P = []
    for r in range(4):
        out = []
        for fr, lam in (
            (f[r] if r < 3 else [], lam0),
            (f[r - 1] if r > 0 else [], lam1),
        ):
            for j, z in enumerate(fr):
                for k in range(j):
                    out = add(out, [0] * (j - 1 - k) + [z * lam[k]], p)
        P.append(out)
    require(P == [[598], scale(v, 598, p), [], []], "noncubic divided-polynomial unit")
    # Multiply the actual two representatives and reduce T^2 by f.
    left0, left1 = [1], v
    right0, right1 = (
        add([1], scale(mul(c, power(v, 2, p), p), 2, p), p),
        scale(v, -1, p),
    )
    degree_two = mul(left1, right1, p)
    constant = add(mul(left0, right0, p), scale(mul(c, degree_two, p), 2, p), p)
    tcoeff = add(
        add(mul(left0, right1, p), mul(left1, right0, p), p),
        scale(mul(mul(c, v, p), degree_two, p), 2, p),
        p,
    )
    require(constant == [1] and not tcoeff, "noncubic unit inverse")
    print(
        f"Dual model: {checked} polynomial Hankel identities; noncubic unit and conic obstruction."
    )


def repeated_local_controls():
    checks = 0
    for p in (73, 193, 1009):
        for t in range(7):
            h = [0] + [j + 1 for j in range(t)]
            # D: X=T(T-h(X)), A=X, S=T, E=T-h(X), W=1.
            # Substitution T=h(X) is exactly X=0: intersection length one.
            C = add(add(power(h, 2, p), scale(mul(h, h, p), -1, p), p), [0, -1], p)
            require(C == [0, p - 1], "repeated local graph intersection")
            delta = add(power(h, 2, p), [0, 4], p)
            require(
                evaluate(delta, 0, p) == 0
                and evaluate(derivative(delta, p), 0, p) == 4,
                "simple tame discriminant zero",
            )
            # The q-fiber at X=0 is T^2; pi is smooth since f_X(0,0)=-1.
            require(evaluate(h, 0, p) == 0, "local graph root")
            H0 = [[[], [1]], [[1], h]]
            H1 = [[[1], h], [h, add(power(h, 2, p), [0, 1], p)]]
            matrix = [
                [add(mul(h, H0[i][j], p), scale(H1[i][j], -1, p), p) for j in range(2)]
                for i in range(2)
            ]
            require(determinant_poly(matrix, p) == [0, 1], "repeated local determinant")
            require(
                rank([[evaluate(z, 0, p) for z in row] for row in matrix], p) == 1,
                "repeated local corank",
            )
            checks += 1
    # In characteristic two the same double branch need not give a simple
    # discriminant zero; this verifies that the stated characteristic guard matters.
    h = [0, 1]
    delta = add(power(h, 2, 2), [0, 4], 2)
    require(delta == [0, 0, 1] and not derivative(delta, 2), "characteristic-two guard")
    print(
        f"Local controls: {checks} repeated marked roots, simple intersections and corank-one matrices."
    )


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    production()
    cubic_control()
    graph_controls()
    dual_controls()
    repeated_local_controls()
    print("PASS: exact controls only; production predecessor remains open.")


if __name__ == "__main__":
    main()
