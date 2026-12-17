#!/usr/bin/env python3
"""Exact checks for the locator-only quotient and maximal support proof.

The general geometry is written in pp26-maximal-support.md.
No finite-field test is used to infer a change of characteristic.
"""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import combinations, product
from math import comb, factorial, gcd
from random import Random

N = 2**30
D = 2**29 - 1
A = 549453955
E, G = N - A, A - D
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = BLS // 2**128


def check(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def rank(rows, p):
    pivots = {}
    for row in rows:
        v = [x % p for x in row]
        for i in range(len(v)):
            if v[i]:
                if i not in pivots:
                    s = pow(v[i], -1, p)
                    pivots[i] = [s * x % p for x in v]
                    break
                v = [(x - v[i] * y) % p for x, y in zip(v, pivots[i])]
    return len(pivots)


def mul(f, g, p):
    z = [0] * (len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            z[i + j] = (z[i + j] + x * y) % p
    return z


def ev(f, x, p):
    v = 0
    for y in reversed(f):
        v = (x * v + y) % p
    return v


def vanisher(t, p):
    f = [1]
    for x in t:
        f = mul(f, [-x, 1], p)
    return f


def basis_checks():
    tests = 0
    for p in (101, 1009, BLS):
        for h in range(1, 7):
            for d in range(6):
                a, b = [0] * h + [1], [1] + [0] * (h - 1) + [1]
                rows = []
                for j in range(d + 1):
                    f = [1]
                    for k in range(d):
                        f = mul(f, a if k < j else b, p)
                    for u in range(h):
                        rows.append([0] * u + f + [0] * (h - 1 - u))
                check(rank(rows, p) == h * (d + 1), p, h, d)
                tests += 1
    print("complete rational-map bases", tests)


def unequal_field_list(p):
    # X^2/(1+X^2) has complete two-point fibres above the parameter grid.
    # The translated message ratio is (1+X)/(2-3X), of degree one.
    xs = range(1, 9)
    fibres = {j: (j, -j % p) for j in xs}
    t = {j: j * j * pow(1 + j * j, -1, p) % p for j in xs}
    check(len(set(t.values())) == 8 and 1 not in t.values())
    hits = [{1, 2, 3}, {1, 4, 5}, {6, 7, 8}]
    # Two reduced locator ratios have degrees two and three on the t-line.
    check(gcd(*(len(hits[i] - hits[0]) for i in (1, 2))) == 1)
    check(not set.intersection(*hits) and set.union(*hits) == set(xs))
    grid = {0, 9} | set().union(*fibres.values())
    q, c, d, h = 8, 5, 1, 2
    C, common_locator = [0, 1], [-9, 1]
    b = [1, 0, 1]
    a0 = [-t[1], 0, 1 - t[1]]
    coeff = [(0, 0), (1, 1), (2, -3)]
    messages = [mul(C, mul(a0, v, p), p) for v in coeff]
    check(len(grid) == 18 and 7 - (len(messages[1]) - 1) == h + 1)
    check(q - c - 2 == d and (d + 1) * h - 1 == len(messages[1]) - 2)
    received = {0: 0, 9: 7}
    locators, normalized = [], []
    for i, marked in enumerate(hits):
        for j in marked:
            for x in fibres[j]:
                y = ev(messages[i], x, p)
                check(received.setdefault(x, y) == y)
        roots = set(xs) - marked
        Q = vanisher((t[j] for j in roots), p)
        normalized.append(Q)
        L = vanisher({9} | set().union(*(fibres[j] for j in roots)), p)
        locators.append(L)
        scale = 1
        for j in roots:
            scale = scale * (1 - t[j]) % p
        for x in grid:
            bx = ev(b, x, p)
            tx = x * x * pow(bx, -1, p) % p
            rhs = ev(common_locator, x, p) * pow(bx, c, p) * ev(Q, tx, p)
            check((scale * ev(L, x, p) - rhs) % p == 0, i, x)
    check(rank(locators, p) == rank(normalized, p) == 3)
    check(rank(messages, p) == 2)
    check(all(ev(f, x, p) == 0 for x in fibres[1] for f in messages))
    check(1 not in hits[2])  # both unmarked points of fibre 1 are actual hits
    # The two packed coefficients are kept formally, with no finite z sampling.
    for j, (x, y) in fibres.items():

        def scaled(w):
            return received[w] * pow(ev(C, w, p) * ev(b, w, p), -1, p) % p

        slope = (scaled(x) - scaled(y)) * pow(x - y, -1, p) % p
        word = ((scaled(x) - x * slope) % p, slope)
        for i, (u, v) in enumerate(coeff):
            pred = (u * (t[j] - t[1]) % p, v * (t[j] - t[1]) % p)
            if ev(normalized[i], t[j], p):
                check(pred == word, p, i, j)
    print("unequal-field quotient, p =", p, "18 -> 8 sites, 3 labels, strict gap 3")


def components(space, target, p):
    matrix = {x: [ev(f, x, p) for f in space] for x in target}
    r = len(space)
    for x in target:
        check(rank((matrix[y] for y in target - {x}), p) == r)
    edges = set()
    for x, y in combinations(sorted(target), 2):
        drop = r - rank((matrix[u] for u in target - {x, y}), p)
        check(drop in (0, 1))
        if drop:
            edges.add((x, y))
    classes = []
    unseen = set(target)
    while unseen:
        x = min(unseen)
        S = {x} | {y for y in unseen if (x, y) in edges}
        check(all(pair in edges for pair in combinations(sorted(S), 2)), edges)
        unseen -= S
        classes.append(S)
    check(sum(comb(len(S), 2) for S in classes) == len(edges))
    check(sum(len(S) - 1 for S in classes) <= r)
    for S in classes:
        if len(S) > 1:
            f = vanisher(target - S, p)
            # The FULL subspace of polynomial multiples must lie in the parent.
            for j in range(len(S) - 1):
                member = [0] * j + f + [0] * (len(S) - 2 - j)
                check(rank([*space, member], p) == r)
    return classes, len(edges)


def graph_family(space, targets, p, counts):
    r = len(space)
    profiles = [(Q, *components(space, Q, p)) for Q in targets]
    counts["targets"] += len(targets)
    biggest = max(len(S) - 1 for _, cs, _ in profiles for S in cs)
    if 2 * biggest <= r:
        counts["small"] += 1
        for _, _, e in profiles:
            check(2 * e <= r * (1 + r // 2))
        return
    a = r - biggest
    for target, classes, _ in profiles:
        for S in classes:
            if len(S) - 1 != biggest:
                continue
            T = target - S
            for Q, cs, edges in profiles:
                if T <= Q:
                    counts["fixed"] += 1
                    continue
                counts["rest"] += 1
                check(max(len(U) - 1 for U in cs) <= a, target, T, Q, cs)
                check(2 * edges <= r * (a + 1))
                for U in cs:
                    if len(U) > 1:
                        # The complement of ANY other nontrivial component
                        # cannot contradict the forced-support inequality.
                        check(T <= Q - U or biggest + len(U) - 1 <= r)


def graph_checks():
    counts = Counter()
    targets = [set(S) for S in combinations(range(7), 5)]
    families = 0
    # All hyperplanes of the four-dimensional cubic space over F_7.
    for j in range(4):
        for tail in product(range(7), repeat=3 - j):
            equation = (0,) * j + (1,) + tail
            space = []
            for k in range(4):
                if j == k:
                    continue
                v = [0] * 4
                v[k], v[j] = 1, -equation[k]
                space.append(v)
            graph_family(space, targets, 7, counts)
            families += 1
    check(families == 400)
    rng = Random(130133)
    for p in (101, 1009):
        for d in (5, 7, 9):
            for attempt in range(18):
                r = d - 1
                if attempt < 9:
                    # Contain a complete subspace with a prescribed vanisher.
                    f = vanisher(range(3), p)
                    space = [[0] * j + f + [0] * (d - 3 - j) for j in range(d - 2)]
                else:
                    space = []
                while len(space) < r:
                    row = [rng.randrange(p) for _ in range(d + 1)]
                    if rank([*space, row], p) > len(space):
                        space.append(row)
                targets = [set(range(d + 2))]
                targets.extend(set(rng.sample(range(d + 6), d + 2)) for _ in range(11))
                graph_family(space, targets, p, counts)
                families += 1
    check(all(counts[k] for k in ("fixed", "rest", "small")))
    print("graph families", families, "controls", dict(counts))


def production():
    check((G, E, B) == (12583044, 524287869, 154095187621958656428822154526901524485))
    cells = 0
    worst = (0, 0, 0)
    end = (0, 0, 0)
    for r in range(61, 73):
        s = 133 - r
        check(E // s < G and min(r, s) > 0)
        for a in range(1 + r // 2):
            free = comb(r + 2, 2) - r * (a + 1) // 2
            check(free > 0)
            fixed = comb(135 - a, s) // (s + 1)
            for excess in (6, 7):
                z = 135 + excess
                cap = fixed + comb(z, r) // free
                # Cross-check the integer floors without any binomial routine.
                other = factorial(135 - a) // (factorial(s + 1) * factorial(135 - a - s))
                other += factorial(z) // (factorial(r) * factorial(z - r) * free)
                check(other == cap)
                if excess == 6:
                    worst = max(worst, (cap, r, a))
                    cells += 1
                elif r <= 63:
                    end = max(end, (cap, r, a))
            if r == 66 and a == 33:
                check(cap > B, cap)
    check(cells == 408 and worst[0] == 143765831240223036834427931505583639062)
    check(worst[0] < B and end[0] < B)
    print("production cells", cells, "worst dV<=s+6", worst, "reserve", B - worst[0])
    print("r<=63, worst dV<=s+7", end, "reserve", B - end[0])


if __name__ == "__main__":
    production()
    basis_checks()
    for prime in (1009, 65537, BLS):
        unequal_field_list(prime)
    graph_checks()
    print("PASS: numerical certificates and finite controls. The geometry is written.")
