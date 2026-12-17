#!/usr/bin/env python3
"""Exact evidence for apolar-spare-normalization.md; no repo imports."""

import argparse
from math import gcd, isqrt


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def cube_root_production():
    n = 2**30
    ell = (n // 4 - 1) // 3
    m = 3 * ell + 2
    cut = 699052

    def gap(u, q):
        return 8 * n * n * (3 * u - 1) * (3 * u - 2) - m**3 * (3 * u - q)

    require((ell, m) == (89478485, 268435457), "production parameters")
    # A convex quadratic is at most the larger endpoint value on an interval.
    require(72 * n * n > 0, "positive quadratic coefficient")
    for u in (1, cut - 1):
        require(gap(u, 2) < 0, ("q<=2 exclusion endpoint", u))
    for u in (4, cut - 2):
        require(gap(u, 4) < 0, ("q=4 exclusion endpoint", u))
    require((cut - 1) % 2 == 1, "last degree has no even symmetry group")
    require(gap(cut, 1) >= 0, "bound should not falsely exclude next degree")
    require(
        12 * n * n * (cut * (3 * cut - 1)) ** 2 < 2**145, "characteristic comparison"
    )
    require(127 * cut <= ell < 128 * cut, "component count")
    # Independent exhaustive small-prefix check of the t-dependent group bound.
    for t in range(1, 7):
        for u in range(1, 10001):
            q = 1
            while u % (2 * q) == 0 and t % (2 * q) == 0:
                q *= 2
            require(q <= 4 and 3 * u - q > 0, "symmetry bound or cancellation")
            require(gap(u, q) < 0, ("direct exclusion", t, u))
    print("Independent cube-root check: u>=699052; at most 127 components.")
    print("Characteristic certificate: 12*n^2*[cut*(3*cut-1)]^2 < 2^145.")


def wronskian_production():
    n = 2**30
    ell = 89478485
    m = 268435457
    cut = 7456542
    constant = 9 * m - 2 * n
    require(constant == 268435465, "Wronskian constant")
    require(12 * (3 * (cut - 1) - 1) < constant <= 12 * (3 * cut - 1), "q<=2 cutoff")

    def gap(u, q):
        return 12 * (3 * u - 1) * (3 * u - 2) - constant * (3 * u - q)

    for u in (4, cut - 2):
        require(gap(u, 4) < 0, ("q=4 convex exclusion endpoint", u))
    require((cut - 1) % 2 == 1 and 108 > 0, "parity and convexity")
    require(gap(cut, 1) >= 0, "first degree remains allowed")
    require(11 * cut <= ell < 12 * cut, "eleven-component bound")
    require(2 * n * (cut * (3 * cut - 1)) < 2**79, "Wronskian characteristic")
    print(
        "Wronskian production: every component u>=7456542; at most 11 components; p>=2^79."
    )


def dependent_square_controls():
    # Smooth Fermat curves x^n+y^n=2: genus (n-1)(n-2)/2,
    # boundary 3n distinct geometric points, hence chi=n^2.
    # The image U+V=2 has three boundary points and the map has degree n^2.
    for n in (2, 4, 8, 16):
        a = n
        genus = (n - 1) * (n - 2) // 2
        chi = 2 * genus - 2 + 3 * n
        require(chi == n * a, "Fermat dependent-square log Euler characteristic")
        p = next(
            p
            for p in (97, 193, 257, 769, 12289, 65537)
            if (p - 1) % n == 0 and p > 2 * n * a
        )
        h = [x for x in range(1, p) if pow(x, n, p) == 1]
        points = [
            (x, y) for x in h for y in h if (pow(x, n, p) + pow(y, n, p) - 2) % p == 0
        ]
        require(len(h) == n and len(points) == n * a, "dependent square point count")
        require(3 * len(points) <= 2 * n * a + 3 * chi, "dependent branch inequality")
        require(
            all((1 + 1 - 2) % p == 0 for _ in points), "literal monomial dependence"
        )
    print("Dependent unit square: four Fermat controls with P=chi=n*a and p>2*n*a.")


def partitions(n, minimum=1):
    if n == 0:
        yield ()
    else:
        for first in range(minimum, n + 1):
            for rest in partitions(n - first, first):
                yield (first,) + rest


def ramification():
    checks = 0
    for d in range(2, 23):
        for cycles in partitions(d):
            r = d - len(cycles)
            delta = sum(b - gcd(a, b) for a in cycles for b in cycles)
            # Count actual orbits on ordered distinct sheets independently.
            perm = []
            start = 0
            for b in cycles:
                perm.extend(start + (j + 1) % b for j in range(b))
                start += b
            unseen = {(i, j) for i in range(d) for j in range(d) if i != j}
            orbits = 0
            while unseen:
                pair = next(iter(unseen))
                orbits += 1
                while pair in unseen:
                    unseen.remove(pair)
                    pair = (perm[pair[0]], perm[pair[1]])
            defect = d * (d - 1) - orbits
            require(defect == (d - 1) * r + delta, ("cycle defect identity", cycles))
            require(delta <= (len(cycles) - 1) * r, ("delta bound", cycles))
            require(defect <= (2 * d - 3) * r, ("ramification envelope", cycles))
            checks += 1
    for u in range(1, 101):
        d = 3 * u
        genus = (u - 1) * (d - 1)
        ram = 2 * genus - 2 + 2 * d
        require(ram == 2 * u * (d - 1), "source genus bound")
        lhs = -2 * d * (d - 1) + (2 * d - 3) * ram + 4 * u * (d - 1)
        require(lhs == 4 * u * (d - 1) * (d - 2), "normalized Euler characteristic")
    print(f"Ramification: {checks} cycle partitions with explicit pair permutations.")


def trim(a, p):
    a = [x % p for x in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def add(a, b, p):
    c = [0] * max(len(a), len(b))
    for j, z in enumerate(a):
        c[j] += z
    for j, z in enumerate(b):
        c[j] += z
    return trim(c, p)


def mul(a, b, p):
    c = [0] * max(0, len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return trim(c, p)


def value(a, x, p):
    z = 0
    for c in reversed(a):
        z = (z * x + c) % p
    return z


def transform(a, t, c, invert, p):
    out = [0] * (t + 1)
    for j, z in enumerate(a):
        out[t - j if invert else j] = z * pow(c, j, p) % p
    return trim(out, p)


def symmetry_controls():
    p = 97
    require(all(p % d for d in range(2, isqrt(p) + 1)), "control prime")
    h = {pow(5, 3 * j, p) for j in range(32)}
    require(len(h) == 32, "control dyadic grid")
    # Each map has homogeneous degree t and coprime numerator/denominator.
    maps = [(t, [1], [0] * t + [1]) for t in range(1, 7)]
    maps += [(2, [0, 1], [1, 0, 1]), (4, [0, 0, 1], [1, 0, 0, 0, 1])]
    checks = 0
    orders = []
    for t, a, b in maps:
        group = []
        for inv in (False, True):
            for c in sorted(h):
                aa = transform(a, t, c, inv, p)
                bb = transform(b, t, c, inv, p)
                cross = add(mul(bb, a, p), [-z for z in mul(b, aa, p)], p)
                roots = sum(value(cross, x, p) == 0 for x in h)
                if not cross:
                    group.append((inv, c))
                else:
                    require(
                        roots <= len(cross) - 1 <= 2 * t, "coincidence degree bound"
                    )
                checks += 1
        q = len(group)
        require(q > 0 and q & (q - 1) == 0 and t % q == 0, "fixed-field order control")
        orders.append((t, q))
    require(orders[-2:] == [(2, 2), (4, 4)], "inversion and Klein four sharpness")
    print(f"Symmetry: {checks} exact rational-map comparisons; orders {orders}.")


def forgotten_parameter_control():
    # C: T^2=X^6-1 over F_97. This is NOT an apolar counterexample:
    # it lacks the full coefficient span, and its grid here has order 96.
    # It tests the distinction between triples and coordinate-pair images.
    p = 97
    marked = {
        t: tuple(x for x in range(1, p) if (x**6 - 1 - t * t) % p == 0)
        for t in range(1, p)
    }
    marked = {t: xs for t, xs in marked.items() if len(xs) == 6}
    require(len(marked) > 0, "nonempty split-fiber control")
    triples = {(t, x, y) for t, xs in marked.items() for x in xs for y in xs if x != y}
    pairs = {(x, y) for _, x, y in triples}
    require(len(triples) == len(marked) * 6 * 5, "normalized marked incidence count")
    require(len(triples) == 2 * len(pairs), "forgetting T loses a factor two")
    # Marked fibers are unramified for C->T and all affine points smooth.
    require(all((6 * x**5) % p and 2 * t % p for t, x, _ in triples), "smooth controls")
    print(
        f"Forgotten-parameter control: {len(marked)} fibers, "
        f"{len(triples)} triples, {len(pairs)} coordinate pairs."
    )


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    cube_root_production()
    wronskian_production()
    dependent_square_controls()
    ramification()
    symmetry_controls()
    forgotten_parameter_control()
    print(
        "PASS: written structural exclusion; all six t values and prize thresholds remain open."
    )
