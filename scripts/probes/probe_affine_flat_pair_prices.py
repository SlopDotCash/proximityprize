#!/usr/bin/env python3
"""Exact certificates for affine-flat-pair-prices.md; standard library only."""

import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd
from random import Random

B = F(81, 406)
COST = F(118, 145)
BETA = F(9283, 6960)
ALPHA = F(1, 40)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def balanced(w, total):
    a, b = divmod(total, w)
    return (w - b) * comb(a, 2) + b * comb(a + 1, 2)


def edge_upper(w, total, lines):
    if lines < 2:
        return 0
    m = (w - 1) // 3
    require(m > 1, "invalid four-line degree cap")
    a, b = divmod(total - w, m - 1)
    return min(comb(lines, 2), a * comb(m, 2) + comb(b + 1, 2))


def local_certificate():
    states = 0
    excluded = 0
    tight = []
    for x in range(5, 33):
        for largest in range(2, x):
            r = x - largest
            if largest < 4:
                maximum = 0
            elif largest == 4:
                maximum = x * ((x - 1) // 3) // 4
            else:
                maximum = (
                    largest * (r // 3) + r * min((x - 1) // 3, (r - 1) // 2)
                ) // 4
            for lines in range(maximum + 1):
                if largest == 4 and lines == 0:
                    continue
                unions = (
                    [0]
                    if lines == 0
                    else [4]
                    if lines == 1
                    else range(7, min(4 * lines, x) + 1)
                )
                for union in unions:
                    if union and (
                        4 * lines > union * ((union - 1) // 3)
                        or balanced(union, 4 * lines) > comb(lines, 2)
                    ):
                        continue
                    # Twelve four-lines on thirteen sites force characteristic 3.
                    if union == 13 and lines in (12, 13):
                        excluded += 1
                        continue
                    if largest == 2:
                        q = F(comb(x, 2) * (x - 2), 30)
                    elif largest <= 4:
                        triples = (
                            x * ((x - 1) // 2) // 3
                            if largest == 3
                            else (comb(x, 2) - 6 * lines) // 3
                        )
                        if x == 5:
                            triples = 2 if largest == 3 else 0
                        if (x, lines, union) == (12, 9, 12):
                            triples = min(triples, 1)
                        ordinary = comb(x, 2) - 6 * lines - 3 * triples
                        require(ordinary >= 0, "negative ordinary-pair count")
                        q = (
                            F(6 * lines * (x - 4), 28)
                            + F(3 * triples * (x - 3), 29)
                            + F(ordinary * (x - 2), 30)
                        )
                    else:
                        t = max(
                            comb(x - 1, 2),
                            comb(x, 3)
                            - comb(largest, 3)
                            - min(largest, r + 1) * comb(r, 2) // 3,
                        )
                        q = (
                            F(t, 10)
                            + F(lines * (x - 4), 70)
                            + F(comb(largest, 3) * (x - largest), 10 * (32 - largest))
                        )
                    h = 4 * lines - union
                    e = edge_upper(union, 4 * lines, lines)
                    value = q + B * lines * (x - 4) - BETA * h - ALPHA * e
                    require(
                        value >= COST,
                        "local price fails: " + str((x, largest, lines, union, value)),
                    )
                    critical = (x, largest, lines, union) == (12, 4, 9, 12)
                    if h > 0 and not critical:
                        require(
                            value - COST >= F(10799, 6960), "noncritical heavy surplus"
                        )
                    if h > 0 and not critical and union % 4 == 0:
                        require(
                            value - COST >= F(6751, 1740),
                            "four-divisible exceptional union",
                        )
                    if x >= 6 and largest <= 6 and not critical:
                        require(
                            value - COST >= F(28, 27) - COST,
                            "six-hit small-core surplus",
                        )
                    if x >= 6 and largest <= 4 and not critical:
                        require(
                            value - COST >= F(24, 29), "six-hit maximum-four surplus"
                        )
                    if value == COST:
                        tight.append((x, largest, lines, union))
                    states += 1
    require(
        set(tight) == {(5, 3, 0, 0), (5, 4, 1, 4), (12, 4, 9, 12)},
        "unexpected tight local states",
    )
    print(
        "local certificate:",
        states,
        "permissive states;",
        excluded,
        "characteristic-three profiles removed; tight",
        tight,
    )


def global_certificate():
    rows = []
    for lines in range(83):
        h = max(0, 4 * lines - 32)
        e = balanced(32, 4 * lines)
        require(e >= 8 * lines - 96 and e >= 12 * lines - 192, "degree tangent")
        rows.append(((496 + 28 * B * lines - BETA * h - ALPHA * e) / COST, lines))
    maximum = max(rows)
    require(maximum == (F(117952, 177), 24), "wrong global optimum")
    require(maximum[0].numerator // maximum[0].denominator == 666, "wrong cap")
    require(
        [COST * 48720, BETA * 48720, ALPHA * 48720, B * 48720]
        == [39648, 64981, 1218, 9720],
        "Lean coefficient mismatch",
    )
    require(666 * 39648 <= 26421248 < 667 * 39648, "integer rounding")
    require([j for j in range(1, 9) if pow(3, j, 32) == 1] == [8], "order of 3")
    require(3**80 < 662 * 2**128 < 1128 * 2**128 < 3**88, "characteristic exclusion")
    require(496 <= 662 and 662 * 2**128 > 1271288, "operational range")
    print(
        "global certificate: 83 populations, maximum",
        maximum,
        "intermediate integer cap 666",
    )
    gap = (maximum[0] - 663) * COST
    sigma = F(10799, 6960)
    require(gap == F(1202, 435), "near-extremal gap")
    require(
        gap < 3 * BETA and gap - BETA < sigma and gap < 2 * sigma,
        "at most two covering defects and one exceptional plane",
    )
    require(gap < F(6751, 1740), "four-divisible exceptional union excluded")
    for degree in (5, 7, 9):
        require(
            F(degree * (degree - 1), 3) - (degree - 1) > 2,
            "nonplanar all-critical star defect",
        )
    require(all((32 - defect) % 4 for defect in (1, 2)), "covered-site residue")
    for components in range(3):
        isolated = 8 - 3 * components
        lines = 9 * components + isolated
        h, e = 24 * components, 36 * components
        cap = (496 + 28 * B * lines - BETA * h - ALPHA * e) / COST
        require(cap == F(39200 + 44 * components, 59), "component accounting")
        allowance = (cap - 663) * COST
        require(allowance <= F(342, 145), "component slack allowance")
        require(allowance < 3 + 4 * B - COST, "exclude lines of size at least five")
        if components == 0:
            require(allowance < F(24, 5) - COST, "two disjoint four-cores excluded")
            require(allowance < 3 * F(24, 29), "three-line pencils excluded")
            require(
                allowance < (663 - 224) * (1 - COST),
                "ordinary five-hit planes excluded",
            )
        else:
            require(
                allowance < F(9 * components, 5),
                "ordinary-pencil residue contradiction",
            )
    require(F(24, 29) > F(2, 5), "large plane pays both critical-plane pencils")
    require(20 % 3 == 2 and 12 - 3 == 9, "ordinary-line pencil counts")
    require(
        F(9, 5) * 48720 == 87696 and (1 - COST) * 48720 == 9072, "Lean residual charges"
    )
    print(
        "near-extremal rigidity: all three component allocations excluded at M>=663; cap 662"
    )


def cross(a, b, p):
    return (
        (a[1] * b[2] - a[2] * b[1]) % p,
        (a[2] * b[0] - a[0] * b[2]) % p,
        (a[0] * b[1] - a[1] * b[0]) % p,
    )


def normalized(v, p):
    if not any(v):
        return None
    inverse = pow(next(x for x in v if x), -1, p)
    return tuple(x * inverse % p for x in v)


def projective_lines(points, p):
    result = set()
    for i, j in combinations(range(len(points)), 2):
        equation = cross(points[i], points[j], p)
        result.add(
            frozenset(
                k
                for k, point in enumerate(points)
                if sum(a * b for a, b in zip(equation, point)) % p == 0
            )
        )
    return result


def local_actual(support, lines):
    x = len(support)
    local = [line for line in lines if line <= support]
    four = [line for line in local if len(line) == 4]
    union = set().union(*four) if four else set()
    h = 4 * len(four) - len(union)
    e = sum(bool(a & b) for a, b in combinations(four, 2))
    q = sum(
        (F(comb(len(line), 2) * (x - len(line)), 32 - len(line)) for line in local),
        F(0),
    )
    t = comb(x, 3) - sum(comb(len(line), 3) for line in local)
    identity = F(t, 10) + sum(
        (
            F(comb(len(line), 3) * (x - len(line)), 10 * (32 - len(line)))
            for line in local
        ),
        F(0),
    )
    require(q == identity, "pair/triple charge identity")
    return q + B * len(four) * (x - 4) - BETA * h - ALPHA * e, q, h, e, len(four)


def characteristic_controls():
    points = sorted({normalized(v, 3) for v in product(range(3), repeat=3) if any(v)})
    require(len(points) == 13, "PG(2,3) point count")
    for name, pts, expected in [
        ("PG(2,3)", points, {4: 13}),
        ("PG(2,3) minus a point", points[:-1], {3: 4, 4: 9}),
    ]:
        lines = projective_lines(pts, 3)
        require(dict(Counter(map(len, lines))) == expected, name + ": line counts")
        value, _, _, _, _ = local_actual(frozenset(range(len(pts))), lines)
        require(value < COST, name + ": negative control did not fail")
        print("characteristic-three negative control:", name, "price", value)


def geometry_control(name, points, p):
    require(
        len(points) == 32 and len({v[0] for v in points}) == 32,
        name + ": grid not injective",
    )
    lines = set()
    for i, j in combinations(range(32), 2):
        inverse = pow((points[j][0] - points[i][0]) % p, -1, p)
        slopes = [(points[j][a] - points[i][a]) * inverse % p for a in (1, 2)]
        lines.add(
            frozenset(
                k
                for k, v in enumerate(points)
                if all(
                    (v[a] - points[i][a] - (v[0] - points[i][0]) * slopes[a - 1]) % p
                    == 0
                    for a in (1, 2)
                )
            )
        )
    planes = {}
    for i, j, k in combinations(range(32), 3):
        a = tuple((points[j][d] - points[i][d]) % p for d in range(3))
        b = tuple((points[k][d] - points[i][d]) % p for d in range(3))
        normal = normalized(cross(a, b, p), p)
        if normal is None:
            continue
        rhs = sum(v * w for v, w in zip(normal, points[i])) % p
        equation = (*normal, rhs)
        if equation not in planes:
            planes[equation] = frozenset(
                i
                for i, point in enumerate(points)
                if sum(v * w for v, w in zip(normal, point)) % p == rhs
            )
    require(planes, name + ": collinear control")
    q_total = F(0)
    h_total = e_total = population = exterior = 0
    for support in planes.values():
        value, q, h, e, four_count = local_actual(support, lines)
        q_total += q
        h_total += h
        e_total += e
        exterior += four_count * (len(support) - 4)
        if len(support) >= 5:
            require(value >= COST, name + ": actual local price")
            population += 1
        else:
            require(h == e == four_count == 0 and value >= 0, name + ": small plane")
    four = [line for line in lines if len(line) == 4]
    degrees = Counter(i for line in four for i in line)
    e_direct = sum(comb(degrees[i], 2) for i in range(32))
    require(q_total == 496, name + ": global pair partition")
    require(exterior == 28 * len(four), name + ": exterior partition")
    require(e_total == e_direct, name + ": edge partition")
    require(h_total >= 4 * len(four) - 32, name + ": anchored covering")
    require(population <= 662, name + ": geometric bound")
    print(
        "geometry control:",
        name,
        "line profile",
        dict(sorted(Counter(map(len, lines)).items())),
        "five-rich planes",
        population,
    )


def geometric_controls():
    p = 65537
    rng = Random(202612170666)
    for block_size in (4, 6):
        heads = [[rng.randrange(p) for _ in range(4)] for _ in range(8)]
        points = []
        for x in range(32):
            a, b, c, d = heads[x // block_size]
            points.append((x, (a + b * x) % p, (c + d * x) % p))
        geometry_control("disjoint cores " + str(block_size), points, p)
    points = [
        (a + 4 * b + 16 * c, a, b) for a, b, c in product(range(4), range(4), range(2))
    ]
    geometry_control("four by four by two", points, p)
    points = [(a + 3 * b + 9 * c, a, b) for a, b, c in product(range(3), repeat=3)]
    points += [(x, x * x % p, x * x * x % p) for x in range(27, 32)]
    geometry_control("cube with five additions", points, p)
    # Dual Hesse: nine four-lines on twelve sites, no three-line.
    p = 97
    omega = next(x for x in range(2, p) if pow(x, 3, p) == 1)
    nine = []
    for j in range(3):
        w = pow(omega, j, p)
        nine.extend([(0, 1, -w % p), (1, 0, -w % p), (1, -w % p, 0)])
    twelve = sorted(
        {
            normalized(cross(nine[i], nine[j], p), p)
            for i, j in combinations(range(9), 2)
        }
    )
    require(len(twelve) == 12, "dual Hesse size")
    require(
        dict(Counter(map(len, projective_lines(twelve, p)))) == {2: 12, 4: 9},
        "dual Hesse line profile",
    )
    transformed = None
    for t in range(p):
        den = [(a + t * b + t * t * c) % p for a, b, c in twelve]
        if 0 in den:
            continue
        for s in range(p):
            pairs = [
                (((v[1] + s * v[2]) * pow(h, -1, p)) % p, (v[2] * pow(h, -1, p)) % p)
                for v, h in zip(twelve, den)
            ]
            if len({a for a, b in pairs}) == 12:
                transformed = [(a, b, 0) for a, b in pairs]
                break
        if transformed is not None:
            break
    require(transformed is not None, "dual Hesse chart")
    used = {v[0] for v in transformed}
    for x in range(p):
        if x not in used:
            transformed.append((x, (3 * x * x + 1) % p, (x * x * x + 7) % (p - 1) + 1))
        if len(transformed) == 32:
            break
    geometry_control("dual Hesse with twenty additions", transformed, p)


def prime_certificate(p, a):
    require((p - 1) % 2**80 == 0 and 2**160 > p, "two-power certificate size")
    require(pow(a, p - 1, p) == 1, "Fermat equality")
    require(gcd(pow(a, (p - 1) // 2, p) - 1, p) == 1, "full two-part order")
    z = pow(a, (p - 1) // 32, p)
    require(pow(z, 32, p) == 1 and pow(z, 16, p) != 1, "order 32")
    return z


def find_prime(budget):
    for offset in range(1, 1000, 2):
        p = (budget * 2**48 + offset) * 2**80 + 1
        for a in range(2, 40):
            if pow(a, p - 1, p) == 1 and gcd(pow(a, (p - 1) // 2, p) - 1, p) == 1:
                return p, a, offset
    raise ArithmeticError("bounded exact prime search exhausted")


def four_hit_witness():
    p, a, offset = find_prime(662)
    z = prime_certificate(p, a)
    require(p // 2**128 == 662 and p < 2**256, "wrong prime budget")
    xs = [pow(z, j, p) for j in range(32)]
    constant = pow(z, 2, p)
    polynomials = []
    for indices in combinations(range(32), 4):
        if sum(indices) % 32 != 2:
            continue
        locator = [1]
        for i in indices:
            new = [0] * (len(locator) + 1)
            for j, c in enumerate(locator):
                new[j] = (new[j] - xs[i] * c) % p
                new[j + 1] = (new[j + 1] + c) % p
            locator = new
        require(locator[0] == constant, "locator constant")
        polynomials.append((indices, tuple(-locator[j] % p for j in range(1, 4))))
    require(len(polynomials) == 1128, "product class count")
    anchor = None
    for candidate in range(2, 102):
        if candidate in xs:
            continue
        values = [
            (f[0] + candidate * f[1] + candidate * candidate * f[2]) % p
            for _, f in polynomials
        ]
        if len(set(values)) == 1128:
            anchor = candidate
            break
    require(anchor is not None, "bounded anchor search exhausted")
    v = [pow((x - anchor) % p, -1, p) for x in xs]
    u = [((pow(x, 4, p) + constant) * pow(x, -1, p) * vi) % p for x, vi in zip(xs, v)]
    labels = set()
    for (indices, f), value in zip(polynomials, values):
        label = -value % p
        labels.add(label)
        intercept = (f[1] + anchor * f[2]) % p
        for i in indices:
            require(
                (u[i] + label * v[i] - intercept - f[2] * xs[i]) % p == 0,
                "four-hit affine fold",
            )
        i, j, k = indices[:3]
        obstruction = (
            (xs[j] - xs[i]) * (v[k] - v[i]) - (xs[k] - xs[i]) * (v[j] - v[i])
        ) % p
        require(obstruction != 0, "four-hit witness became joint")
    require(len(labels) == 1128, "label collision")
    print("budget-662 prime", p, "= (662*2^48+" + str(offset) + ")*2^80+1; base", a)
    print(
        "actual four-hit witnesses: 1128 distinct finite nonjoint labels; anchor",
        anchor,
    )


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    local_certificate()
    global_certificate()
    characteristic_controls()
    geometric_controls()
    four_hit_witness()
    print("PASS: 662 five-hit upper bound certificate and adjacent operational witness")


if __name__ == "__main__":
    main()
