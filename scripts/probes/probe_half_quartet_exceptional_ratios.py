#!/usr/bin/env python3
"""Test paired locator reconstruction over F_17 and production arithmetic."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()


from collections import defaultdict
from itertools import combinations, product
from math import prod


P = 17
H = set(range(1, P))
LABELS = set(range(4))

# Paired pencil markings and private classes from four-fiber-quadratic-characters.md.
EXAMPLES = [
    ("complete", (2, 3, 6, 9, 4, 13, 1, 8), ({5, 14}, {7, 15}, {11, 12}, {10, 16})),
    ("missing", (5, 13, 11, 3, 7, 1), ({10, 15}, {2, 4}, {6, 8, 16}, {9, 12, 14})),
    ("triple", (16, 5, 15, 9, 1), ({4, 6, 13}, {8, 12}, {2, 11, 14}, {3, 7, 10})),
]


def require(ok, message):
    if not ok:
        raise AssertionError(message)


def div(a, b):
    return a * pow(b, -1, P) % P


def loc(sites, x):
    return prod(x-y for y in sites) % P


def det(a, b):
    return (a[0]*b[1] - a[1]*b[0]) % P


def controls(shape, marks, private):
    if shape == "complete":
        a, b, c, d, e, f, _, _ = marks
        f0, f1, f2, g0, g1, g3 = {b}, {d}, {f}, {a}, {c}, {f}
    elif shape == "missing":
        a, b, c, d, e, _ = marks
        f0, f1, f2, g0, g1, g3 = {b}, {d}, set(), {a}, {c}, set()
    else:
        c, d, e, _, _ = marks
        f0, f1, f2, g0, g1, g3 = set(), {d}, set(), set(), {c}, set()
    num, den = f0 | g1, f1 | g0
    scale = div(loc(den, e), loc(num, e))
    extra = [(f0, set()), (f1, set()), (f2, set()), (f0 | g3, g0)]

    def ratio(x):
        return div(scale * loc(num, x), loc(den, x))

    def genuine(colors):
        u = [{x for x in H if colors[x] == i} for i in range(4)]
        a = {div(loc(u[1] | f1, x), loc(u[0] | f0, x)) for x in u[2] | f2}
        b = {div(loc(u[1] | g1, x), loc(u[0] | g0, x)) for x in u[3] | g3}
        return len(a) == len(b) == 1 and a.pop() == scale * b.pop() % P

    def targets(x):
        return ((0, 1), (1, 0), (1, 1), (ratio(x), 1))

    def weight(x, i, k, l):
        pts = targets(x)
        return div(det(pts[i], pts[k]), det(pts[i], pts[l]))

    colors = {x: i for i, sites in enumerate(private) for x in sites}
    require(set(colors) == H-set(marks), "bad input partition")
    colors.update({x: 4 for x in marks})
    require(genuine(colors), "inconsistent control")
    ordinary = H - set(marks)

    def single_class(sites):
        """Recover Q by cube roots and its missing coefficients by differentiation."""
        others = ordinary-sites

        def u(x):
            return div(loc(f0, x), loc(f1, x))

        def v(x):
            return div(loc(g0, x), scale*loc(g1, x))

        def y(x):
            return div(loc(f2, x)**2*loc(others, x), loc(g1 | f1, x))

        q = {x: pow(y(x), (2*P-1)//3, P) for x in sites}
        bary = {x: div(q[x], loc(sites-{x}, x)) for x in sites}

        def q0(x):
            return sum(bary[j]*loc(sites-{j}, x) for j in sites) % P

        def logder(z, x):
            return sum(div(1, x-w) for w in z)

        rows = []
        for x in sorted(sites):
            dp = loc(sites-{x}, x)
            dq = (q[x]*logder(sites-{x}, x)
                  + dp*sum(div(bary[j], x-j) for j in sites-{x}))
            dy = y(x)*(2*logder(f2, x)+logder(others, x)-logder(f1 | g1, x))
            rows.append(((u(x)+v(x)) % P, div(div(dy, q[x]**2)-3*dq, dp)))
        # The toy grid may have just two private points. Track all solutions
        # of the tiny linear system, including rank-deficient controls.
        found = set()
        for alpha in H:
            lam = div(rows[0][1]+alpha*rows[0][0], 3)
            if len(sites) == 3 and lam:
                continue
            if any((3*lam-alpha*coef-rhs) % P for coef, rhs in rows):
                continue
            qvals = {x: (q0(x)+lam*loc(sites, x)) % P for x in others}
            assigned = {x: 4 if x in marks else 0 for x in H}
            for x in others:
                choices = [0, alpha*u(x), alpha*v(x)]
                hits = [i for i, val in enumerate(choices, 1)
                        if (val*loc(sites, x)-qvals[x]) % P == 0]
                if len(hits) != 1:
                    break
                assigned[x] = hits[0]
            else:
                if all(list(assigned.values()).count(i) == len(private[i]) for i in LABELS):
                    if genuine(assigned):
                        found.add(tuple(assigned[x] for x in sorted(H)))
        return found, len(set(a for a, _ in rows)) >= 2

    recovered_single = set()
    ranks = 0
    for subset in combinations(sorted(ordinary), len(private[0])):
        cases, full_rank = single_class(set(subset))
        require(not full_rank or len(cases) <= 1, "single-class uniqueness")
        ranks += int(full_rank)
        recovered_single.update(cases)
    expected = {"complete": 1, "missing": 1, "triple": 2}[shape]
    require(len(recovered_single) == expected, "different from exhaustive pencil census")
    require(tuple(colors[x] for x in sorted(H)) in recovered_single, "lost witness")
    print(f"{shape}: {ranks} full-rank private classes, {len(recovered_single)} solutions")
    tested = constraints = 0
    for tau in range(P):
        def s(x):
            return div(tau, x) if tau else (-x) % P

        # Equality on more than 4 regular points would be an identity.
        # For the tiny field we only need one point witnessing inequality.
        exceptional = set(marks) | {x for x in H-set(marks) if ratio(x) == 1}
        if not any(ratio(x) != ratio(s(x)) for x in H if x not in den and s(x) not in den):
            continue
        tested += 1
        orbits = [tuple(sorted({x, s(x)})) for x in sorted(H) if x <= s(x)]
        fixed = {}
        mixed = []
        for pair in orbits:
            key = sorted(colors[x] for x in pair)
            if len(pair) == 1 or key[0] == key[1]:
                fixed.update({x: key[0] for x in pair})
            elif key[-1] == 4:
                fixed.update({x: 4 if x in marks else key[0] for x in pair})
            else:
                mixed.append((pair, tuple(key)))
        sample = fixed.copy()
        for pair, key in mixed:
            sample.update(zip(pair, key))

        def nominal(i, x):
            top, bottom = extra[i]
            sites = [v for v in H if sample[v] == i]
            return div(loc(top, x) * loc(sites, x), loc(bottom, x))

        groups = defaultdict(list)
        for pair, (i, j) in mixed:
            x, y = pair
            if x in exceptional or y in exceptional or ratio(x) == ratio(y):
                groups[("exception", x)].append((pair, (i, j), (0, 1)))
                continue
            k, l = sorted(LABELS - {i, j})
            q = div(nominal(k, x)*nominal(k, y), nominal(l, x)*nominal(l, y))
            possible = tuple(div(weight(x, a, k, l)*weight(y, b, k, l), q)
                             for a, b in ((i, j), (j, i)))
            require(possible[0] != possible[1], "ambiguous regular ratio")
            groups[i, j].append((pair, (i, j), possible))
            constraints += 1
        require(len(groups) <= 9, "orientation guess cap")

        def record(assignment):
            return tuple(assignment[v] for v in sorted(H))

        direct = set()
        for bits in product((0, 1), repeat=len(mixed)):
            trial = fixed.copy()
            for (pair, key), bit in zip(mixed, bits):
                trial.update(zip(pair, key[::-1] if bit else key))
            if genuine(trial):
                direct.add(record(trial))
        recovered = set()
        for bits in product((0, 1), repeat=len(groups)):
            trial = fixed.copy()
            for group, bit in zip(groups.values(), bits):
                factor = group[0][2][bit]
                for pair, key, possible in group:
                    if factor in possible:
                        trial.update(zip(pair, key if factor == possible[0] else key[::-1]))
            if len(trial) == len(H) and genuine(trial):
                recovered.add(record(trial))
        require(direct == recovered and record(colors) in recovered, "failed reconstruction")
    require(tested and constraints, "missing controls")
    print(f"{shape}: {tested} involutions, {constraints} regular orientation checks")


def numerical():
    n = 2**30
    movement = tuple(n-marks-(2*n-discount)//3
                     for marks, discount in ((8, 16), (6, 12), (5, 14)))
    rotated = (min(movement)-160+13)//14
    fixed = (n//2-56+13)//14
    require(movement == (357913939, 357913940, 357913941), "wrong rotation bounds")
    require((rotated, fixed) == (25565270, 38347919), "wrong pair bounds")
    require(2*(3*6)+5*4+8 == 64, "degree costs")
    print(f"rotation {movement}, unordered rotation {rotated}, fixed marks {fixed}")


if __name__ == "__main__":
    numerical()
    for example in EXAMPLES:
        controls(*example)
