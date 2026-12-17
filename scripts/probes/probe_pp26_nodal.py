#!/usr/bin/env python3
"""Exact nodal support, rank-loss, and BLS population regressions.

The universal arguments are written in pp26-nodal.md. All arithmetic here
is integral, rational, or in an explicitly specified prime field.
No campaign checker or numerical solver is imported.
"""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import combinations
from math import comb
from random import Random

N = 2**30
D = N // 2 - 1
A = 549453955
E = N - A
GAP = A - D
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = P // 2**128
SMALL = 70318723702074556949746338049951409775


def check(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def graded(i, j):
    x, y = i - 3, j - 3
    v = x + y
    return (
        4 * choose(v, x)
        + choose(v + 1, y + 2)
        + 3 * choose(v, x + 1)
        + 2 * choose(v, x + 2)
        + choose(v, x + 3)
    )


def small_dimension_cap():
    # For every binomial not already below SMALL, check both low-degree
    # alternatives and the degree-resolved high-degree count independently.
    checked = 0
    worst = (0, 0, 0)
    for total in range(132):
        for r in range(total + 1):
            s = total - r
            cap = choose(total, r)
            if cap > SMALL:
                check(r >= 3 and s >= 2, total, r)
                check(D // (r - 1) < GAP and E // s < GAP, total, r)
                low_u = choose(total + 4, s) // (s + 1)
                low_v = choose(total + 4, r) // (r + 1)
                high = graded(r, s + 1)
                cap = min(cap, max(low_u, low_v, high))
                checked += 1
            check(cap <= SMALL, total, r, cap)
            worst = max(worst, (cap, total, r))
    check(worst[0] == SMALL, worst)
    print("sum-at-most-131 ceiling", SMALL, "nontrivial cases", checked)


def production():
    check((E, GAP, B) == (524287869, 12583044, 154095187621958656428822154526901524485))
    small_dimension_cap()
    rows = []
    universal = 0
    checks = 0
    for r in range(61, 73):
        s = 133 - r
        check(E // s < GAP and 2 * (E // s) < A, r)
        for c in range(2, r - 1):
            du = r + c - 1
            free = choose(r + 2, 2) - (du + 2) // 2
            check(du >= 2 * c + 1 and free > 0, r, c)
            cap = SMALL + choose(r + (s + 6) + 2, r) // free
            check(cap < B, r, c, cap)
            universal = max(universal, cap)
            checks += 1
        limits = []
        for c in (2, r - 2):
            free = choose(r + 2, 2) - (r + c + 1) // 2
            dv = s
            while SMALL + choose(r + dv + 2, r) // free <= B:
                dv += 1
            limits.append(dv - 1)
        rows.append((r, s, *limits))
    check(universal == 145264916239357839771286638749093859122, universal)
    balanced = SMALL + choose(141, 66) // 2244
    check(balanced == 132954192919039699679657939670703290540, balanced)
    check(SMALL + choose(142, 66) // 2244 > B)
    print("rows (r,s,last excluded dV for c=2,for all c<=r-2)", rows)
    print("nodal parameter cases", checks, "uniform dV<=s+6 ceiling", universal)
    print("uniform reserve", B - universal)
    print("balanced c=2,dV<=73 ceiling", balanced, "reserve", B - balanced)
    # Updated all-order lower profile from degree 71, and the nodal degree 74.
    for q in range(1, 101):
        for degree, expected in ((71, 71 * q - 3), (74, 74 * q - 6)):
            lower = 1 + sum(min(degree, j * 66 + 1) for j in range(1, q + 1))
            check(lower == expected, q, degree)


def rref(rows, p):
    a = [[v % p for v in row] for row in rows]
    pivots = []
    if not a:
        return a, pivots
    for j in range(len(a[0])):
        k = next((k for k in range(len(pivots), len(a)) if a[k][j]), None)
        if k is None:
            continue
        i = len(pivots)
        a[i], a[k] = a[k], a[i]
        z = pow(a[i][j], -1, p)
        a[i] = [v * z % p for v in a[i]]
        for k in range(len(a)):
            if k != i and a[k][j]:
                z = a[k][j]
                a[k] = [(v - z * w) % p for v, w in zip(a[k], a[i])]
        pivots.append(j)
        if len(pivots) == len(a):
            break
    return a, pivots


def rank(rows, p):
    return len(rref(rows, p)[1])


def kernel(rows, p):
    a, pivots = rref(rows, p)
    out = []
    for j in range(len(rows[0])):
        if j in pivots:
            continue
        v = [0] * len(rows[0])
        v[j] = 1
        for i, k in enumerate(pivots):
            v[k] = -a[i][j] % p
        out.append(v)
    return out


def evaluate(f, x, p):
    value = 0
    for c in reversed(f):
        value = (value * x + c) % p
    return value


def nodal(d, pairs, p, weights=None):
    weights = weights or [1] * len(pairs)
    return kernel(
        [
            [(pow(a, j, p) - w * pow(b, j, p)) % p for j in range(d + 1)]
            for (a, b), w in zip(pairs, weights)
        ],
        p,
    )


def edge_graph(space, points, p):
    matrix = [[evaluate(f, x, p) for f in space] for x in points]
    r = len(space)
    check(rank(matrix, p) == r)
    for a in range(len(points)):
        check(rank([row for j, row in enumerate(matrix) if j != a], p) == r)
    edges = []
    for a, b in combinations(range(len(points)), 2):
        drop = r - rank([row for j, row in enumerate(matrix) if j not in (a, b)], p)
        check(drop <= 1, points, a, b, drop)
        if drop:
            edges.append((a, b))
    return matrix, edges


def basis_product_rank(matrix, points, p):
    r = len(matrix[0])
    monomials = [(a, b, r - a - b) for a in range(r + 1) for b in range(r + 1 - a)]
    rows = []
    for inds in combinations(range(len(points)), r):
        if rank([matrix[i] for i in inds], p) != r:
            continue
        terms = {(0, 0, 0): 1}
        for i in inds:
            x = points[i]
            nxt = Counter()
            for exponent, value in terms.items():
                for j, coefficient in enumerate((1, x, x * x)):
                    key = tuple(v + int(k == j) for k, v in enumerate(exponent))
                    nxt[key] += value * coefficient
            terms = {k: v % p for k, v in nxt.items()}
        rows.append([terms.get(k, 0) for k in monomials])
    return rank(rows, p)


def graph_controls():
    rng = Random(743915)
    pairs = ((0, 1), (2, 3))
    tests = one_missing = both_missing = bad = 0
    for p in (101, 1009):
        for d in (7, 8, 9):
            for trial in range(30):
                weights = [1, 1] if trial < 3 else [rng.randrange(1, p) for _ in pairs]
                space = nodal(d, pairs, p, weights)
                if trial == 0:
                    points = list(range(d + 2))
                elif trial == 1:
                    points = [0, *range(4, d + 5)]
                elif trial == 2:
                    points = list(range(10, d + 12))
                else:
                    points = rng.sample(range(24), d + 2)
                check(len(points) == d + 2)
                matrix, edges = edge_graph(space, points, p)
                absent = [len({a, b} - set(points)) for a, b in pairs]
                if max(absent):
                    degrees = Counter(x for edge in edges for x in edge)
                    check(max(degrees.values(), default=0) <= 1, p, d, weights, points, edges)
                    check(len(edges) <= (d + 2) // 2)
                    if 1 in absent:
                        check(len(edges) <= 1, p, d, points, edges)
                        one_missing += 1
                    if 2 in absent:
                        both_missing += 1
                else:
                    # Keep the all-nodes-present exception as a negative control.
                    bad += 1
                    check(
                        rank([[evaluate(f, a, p) for f in space] for a, _ in pairs], p)
                        == len(pairs)
                    )
                if p == 101 and d == 7 and trial < 3:
                    actual = basis_product_rank(matrix, points, p)
                    check(actual >= choose(len(space) + 2, 2) - len(edges))
                    if trial == 0:
                        check(len(edges) > (d + 2) // 2, edges)
                    print("ternary basis products", trial, "rank", actual, "edges", len(edges))
                # A further point destroys every pair-deletion kernel by degree.
                extra = next(x for x in range(p) if x not in points)
                _, bigger_edges = edge_graph(space, [*points, extra], p)
                check(not bigger_edges)
                tests += 1
    print(
        "nodal graph cases",
        tests,
        "one missing",
        one_missing,
        "both missing",
        both_missing,
        "all nodes present",
        bad,
    )


def next_nodal_model():
    # This checks a polynomial-space model, NOT a marked list.
    omega = next(pow(a, (P - 1) // 3, P) for a in range(2, 30) if pow(a, (P - 1) // 3, P) != 1)
    check(pow(omega, 3, P) == 1 and (omega * omega + omega + 1) % P == 0)
    pairs = tuple((i, i * omega % P) for i in range(1, 8))
    check(len({x for pair in pairs for x in pair}) == 14)
    u, v = nodal(67, pairs[:2], P), nodal(74, pairs, P)
    check((len(u), len(v)) == (66, 68))
    check(u[0] == [1] + [0] * 67 and v[0] == [1] + [0] * 74)  # GCD is 1.
    # Three pair equations on quadratic-map coefficient minors are independent.
    conditions = [[1, (a + b) % P, a * b % P] for a, b in pairs[:3]]
    check(rank(conditions, P) == 3)
    # Multiplication by X^3 gives exactly growth three, checked by elimination.
    pencil = [f + [0] * 3 for f in v] + [[0] * 3 + f for f in v]
    check(rank(pencil, P) == 71)
    # Height/gcd bookkeeping for a potential pullback. This supplies no grid.
    h = 7000000
    du, dv = 67, 74
    check(du * h <= D and dv * h <= E and h < GAP <= 2 * h)
    check(3 * h >= GAP and 3 * h < 2 * GAP)
    print(
        "unexcluded degree-74 model: dimensions 66,68; normalized GCDs 1; "
        "own parameter height 1; cubic pencil growth 3"
    )
    print("hypothetical height", h, "requires common-factor degrees", D - du * h, E - dv * h)
    print("No split marked locators, centre, or shared remainder map constructed.")


def main():
    production()
    graph_controls()
    next_nodal_model()
    print("PASS: exact regressions. General theorems are written, not kernel-checked.")


if __name__ == "__main__":
    main()
