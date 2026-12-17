#!/usr/bin/env python3
"""Exact controls for apolar-saturated-wronskian.md; no production search.
Standard library only. All checks survive python -BO.
"""

import argparse
from fractions import Fraction
from itertools import permutations, product

CHECKS = 0


def check(ok, message):
    global CHECKS
    CHECKS += 1
    if not ok:
        raise ArithmeticError(message)


def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def add(a, b):
    c = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        c[i] += x
    for i, x in enumerate(b):
        c[i] += x
    return trim(c)


def neg(a):
    return [-x for x in a]


def sub(a, b):
    return add(a, neg(b))


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return trim(c)


def deriv(a):
    return trim([i * a[i] for i in range(1, len(a))] or [0])


def scale(a, c):
    return trim([c * x for x in a])


def valuation(a):
    return next((i for i, x in enumerate(a) if x), None)


def det3(rows):
    out = [0]
    for s in permutations(range(3)):
        inv = sum(s[i] > s[j] for i in range(3) for j in range(i + 1, 3))
        z = [1]
        for i in range(3):
            z = mul(z, rows[i][s[i]])
        out = add(out, scale(z, (-1) ** inv))
    return out


def differential_controls():
    for coeff in product(range(-1, 2), repeat=6):
        f = [0, *coeff[:3]]
        g = [0, *coeff[3:]]
        fg = mul(f, g)
        rows = [
            [f, g, fg],
            [deriv(f), deriv(g), deriv(fg)],
            [deriv(deriv(f)), deriv(deriv(g)), deriv(deriv(fg))],
        ]
        actual = det3(rows)
        fp, gp = deriv(f), deriv(g)
        rhs = add(
            mul(mul(f, g), sub(mul(gp, deriv(fp)), mul(fp, deriv(gp)))),
            scale(mul(mul(fp, gp), sub(mul(f, gp), mul(g, fp))), 2),
        )
        check(actual == rhs, "Wronskian Leibniz identity")
        check(valuation(actual) is None or valuation(actual) >= 3, "marked order")
    f = [0, 1]
    g = [0, 1, 1]
    fg = mul(f, g)
    w = det3(
        [
            [f, g, fg],
            [deriv(f), deriv(g), deriv(fg)],
            [deriv(deriv(f)), deriv(deriv(g)), deriv(deriv(fg))],
        ]
    )
    check(w == [0, 0, 0, 2], "local order three is sharp")
    # The boundary sum used in the three-function determinant, for every
    # tested pair of signed valuations, is the three smallest rectangle slots.
    for a, b in product(range(-24, 25), repeat=2):
        slots = sorted([0, a, b, a + b])
        check(sum(slots[:3]) == 2 * a + 2 * b - max(0, a) - max(0, b), "boundary slots")


def index_on(objects, action):
    unseen = set(objects)
    cycles = 0
    while unseen:
        cycles += 1
        z = next(iter(unseen))
        while z in unseen:
            unseen.remove(z)
            z = action(z)
    return len(objects) - cycles


def permutation_controls():
    for r in range(2, 9):
        sites = tuple(range(r))
        pairs = tuple((i, j) for i in sites for j in sites if i != j)
        for s in permutations(sites):
            ix = index_on(sites, lambda i: s[i])
            iy = index_on(pairs, lambda z: (s[z[0]], s[z[1]]))
            check(iy <= (2 * r - 3) * ix, "ordered-pair inertia index")
            if r % 2 == 0 and all(s[i ^ 1] == (s[i] ^ 1) for i in sites):
                rem = tuple((i, j) for i, j in pairs if j != (i ^ 1))
                iz = index_on(rem, lambda z: (s[z[0]], s[z[1]]))
                check(iz == iy - ix, "remove a commuting deck graph")
                check(iz <= (2 * r - 4) * ix, "refined inertia index")
        swap = list(sites)
        swap[0], swap[1] = swap[1], swap[0]
        check(
            index_on(pairs, lambda z: (swap[z[0]], swap[z[1]])) == 2 * r - 3,
            "transposition is the sharp universal charge",
        )


def mobius_controls():
    # Every Mobius map fixing 1 has the following unique normalization.
    p = 17
    n = 8
    H = sorted({pow(z, (p - 1) // n, p) for z in range(1, p)})
    check(len(H) == n, "control subgroup")
    count = 0
    for a, c in product(range(p), repeat=2):
        if a == c:
            continue
        if (a, c) in [(1, 0), (0, 1)]:
            continue  # toric identity/inversion
        count += 1
        simple = []
        if a and a != 1:
            simple.append(((a - 1) * pow(a, -1, p)) % p)
        if c and c != 1:
            simple.append(((c - 1) * pow(c, -1, p)) % p)
        check(bool(simple) and all(simple), "nonzero simple zero or pole exists")
        for x, y in product(H, repeat=2):
            xn = pow(x, n, p)
            yn = pow(y, n, p)
            q = ((c * xn + 1 - c) * yn - (a * xn + 1 - a)) % p
            dy = ((c * xn + 1 - c) * n * pow(y, n - 1, p)) % p
            check(q == 0 and dy != 0, "all Cartesian grid points are smooth")
    check(count == 270, "all nonmonomial normalized maps checked")
    # A nonfree four-element dihedral action CAN preserve a set of size 2 mod 4.
    # The proof must use etaleness to remove this possibility.
    A = {0, 1, 3, 4, 5, 7}
    n = 8
    acts = [lambda i: i, lambda i: (i + 4) % 8, lambda i: -i % 8, lambda i: (4 - i) % 8]
    check(all({f(i) for i in A} == A for f in acts), "nonfree guard invariant")
    check(any(f(i) == i for f in acts[1:] for i in A), "nonfree guard has fixed sites")
    check(len(A) % 4 == 2, "cardinality alone does not bound a nonfree group by two")


def production_controls():
    n = 2**30
    e = n // 4 - 1
    ell = e // 3
    M = e + 3
    A = 3 * M
    B = n - A
    C = n // 4 - 12
    check(
        (n, e, ell, M, A, B)
        == (1073741824, 268435455, 89478485, 268435458, 805306374, 268435450),
        "production parameters",
    )
    check(A & -A == 2 and M & -M == 2, "dyadic valuation of active set")
    bound = 2 * n * ell * (3 * ell - 1)
    check(bound == 51580834393763427249029120, "uniform Wronskian degree bound")
    boundary = 91343853062927602073649116268957764822404956161
    p1 = 365375409332725729550921208179070755120141565953
    p2 = 730750818665451459101842416358141509841924915201
    check(bound < boundary < p1 < p2, "characteristic bound, not a primality test")
    check(
        all((p - 1) % n == 0 for p in [boundary, p1, p2]),
        "literal fields admit the domain size",
    )
    floor = (n // 4 + 36 + 35) // 36
    check(floor == 7456542 and ell // floor == 11, "component cutoff and count")
    check(12 * floor > ell, "twelve components cannot fit")
    for a in [1, 2, 3, 466033, 466034, floor - 1, floor, floor + 1, ell]:
        for d in [1, 2]:
            r = 3 * a
            for g in [
                0,
                (a - 1) * (r - 1),
                Fraction(C * a, 12),
                Fraction(C * a + 12, 12),
            ]:
                R = 2 * g + 2 * r - 2
                chi = -2 * r * (r - d) + (2 * r - d - 2) * R + 4 * a * (r - d)
                expanded = (
                    (12 * a - 2 * d - 4) * g
                    + 30 * a * a
                    - 24 * a
                    - 4 * a * d
                    + 2 * d
                    + 4
                )
                check(chi == expanded, "ramification expansion")
                gap = 3 * chi - (9 * M - 2 * n) * a * (3 * a - d)
                q = 12 * g - C * a
                rhs = (
                    (12 * a - 2 * d - 4) * q
                    + a * ((2 * d - 4) * (9 * M - 2 * n) + 12 * d - 168)
                    + 24 * d
                    + 48
                )
                check(4 * gap == rhs, "linear genus certificate")
                if d == 2:
                    check(4 * gap == (12 * a - 8) * (q - 12), "involution exact factor")
                else:
                    check(
                        4 * gap == (12 * a - 6) * q - (n // 2 + 192) * a + 72,
                        "odd-degree factor",
                    )
    total = (C * ell + 44739259 + 11) // 12
    check(total == 2001599741180134, "normalization genus total")
    # Exact exclusion of ALL a below floor, by factoring the quadratic:
    # 12*gmax-C*a-12 = a*(36*a-C-48), negative on 1..floor-1.
    check(
        36 * (floor - 1) - C - 48 < 0 <= 36 * floor - C - 48, "whole excluded interval"
    )
    # A surviving large-degree numerical profile is deliberately retained.
    a = ell
    d = 1
    g = (a - 1) * (3 * a - 1)
    chi = (12 * a - 6) * g + 30 * a * a - 28 * a + 6
    check(
        3 * chi >= (9 * M - 2 * n) * a * (3 * a - 1),
        "does not falsely claim production closure",
    )
    image_floor = (9 * M - 2 * n + 5) // 6
    check(image_floor == 44739246, "coordinate-image cutoff")
    check(
        6 * (image_floor - 1) < 9 * M - 2 * n <= 6 * image_floor,
        "whole image exclusion interval",
    )
    check(2 * image_floor - ell == 7, "only one component with a nontoric deck map")
    check(2 * 23170**2 < n <= 2 * 23171**2, "Kummer-image degree cutoff")
    for b in [1, 2, 3, image_floor - 1, image_floor, ell]:
        lhs = 6 * (b - 1) ** 2 - ((9 * M - 2 * n - 12) * b + 6)
        check(lhs == b * (6 * b - (9 * M - 2 * n)), "coordinate genus factor")
    print(
        "coordinate-image degree floor:",
        image_floor,
        "power-image degree floor:",
        23171,
    )
    print("degree floor:", floor, "component cap:", ell // floor)
    print("total normalization genus at least:", total)
    print("large-characteristic sufficient bound:", bound)
    print("surviving irreducible maximal genus:", g)


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    differential_controls()
    permutation_controls()
    mobius_controls()
    production_controls()
    print(
        "PASS:", CHECKS, "explicit exact checks; no production enumeration or closure"
    )


if __name__ == "__main__":
    main()
