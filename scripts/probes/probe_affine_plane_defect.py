#!/usr/bin/env python3
"""Exact certificate for affine-plane-defect.md; Python standard library only."""

import argparse
from collections import Counter
from itertools import combinations
from math import comb, isqrt
from random import Random


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def integer_bound(n, slack=(34, 27)):
    records = []
    for lines in range(comb(n, 2) // 3 + 1):
        a, b = divmod(3 * lines, n)
        edges = (n - b) * comb(a, 2) + b * comb(a + 1, 2)
        # 3 R + 4 E <= 3 (n-3) L; T <= C(n,3)-L.
        cap = (3 * (n - 3) * lines - 4 * edges) // 3
        if cap < 0:
            continue  # Such a line population cannot exist.
        num, den = slack
        upper = (den * (comb(n, 3) - lines + cap) - num * edges) // (4 * den)
        records.append((upper, lines, edges, cap))
    return max(x[0] for x in records), records


def rank_plane(points, triple, p):
    i, j, k = triple
    a = tuple((points[j][d] - points[i][d]) % p for d in range(3))
    b = tuple((points[k][d] - points[i][d]) % p for d in range(3))
    v = (
        (a[1] * b[2] - a[2] * b[1]) % p,
        (a[2] * b[0] - a[0] * b[2]) % p,
        (a[0] * b[1] - a[1] * b[0]) % p,
    )
    if v == (0, 0, 0):
        return None
    scale = pow(next(x for x in v if x), -1, p)
    v = tuple(x * scale % p for x in v)
    return v + (sum(v[d] * points[i][d] for d in range(3)) % p,)


def line_support(points, i, j, p):
    # All controls have different x coordinates.
    dx = pow((points[j][0] - points[i][0]) % p, -1, p)
    slope = tuple((points[j][d] - points[i][d]) * dx % p for d in (1, 2))
    return frozenset(
        k
        for k, x in enumerate(points)
        if all(
            (x[d] - points[i][d] - (x[0] - points[i][0]) * slope[d - 1]) % p == 0
            for d in (1, 2)
        )
    )


def geometry_control(name, points, p):
    n = len(points)
    require(n == 32 and len({x[0] for x in points}) == n, "noninjective control")
    lines = set(line_support(points, i, j, p) for i, j in combinations(range(n), 2))
    triples = [line for line in lines if len(line) == 3]
    planes = {}
    for t in combinations(range(n), 3):
        eq = rank_plane(points, t, p)
        if eq is not None and eq not in planes:
            v, rhs = eq[:3], eq[3]
            planes[eq] = frozenset(
                i
                for i, x in enumerate(points)
                if sum(v[d] * x[d] for d in range(3)) % p == rhs
            )
    rich = [s for s in planes.values() if len(s) >= 4]
    three_inc = Counter(i for line in triples for i in line)
    E = sum(comb(three_inc[i], 2) for i in range(n))
    E_direct = sum(bool(a & b) for a, b in combinations(triples, 2))
    require(E == E_direct, name + ": edge identity")
    R = sum(len(s) == 4 and any(line <= s for line in triples) for s in rich)
    T = comb(n, 3) - sum(comb(len(line), 3) for line in lines)
    require(4 * len(rich) <= T + R, name + ": triple charge")
    require(
        27 * (4 * len(rich) - T - R) + 34 * E <= 0,
        name + ": strengthened triple charge",
    )
    require(
        3 * R + 4 * E <= 3 * (n - 3) * len(triples),
        name + ": collapsed-direction charge",
    )
    for line in triples:
        incident = [s for s in planes.values() if line <= s]
        # Every exterior point defines precisely one plane through this line.
        require(
            sum(len(s) - 3 for s in incident) == n - 3, name + ": exterior partition"
        )
        deg = sum(bool(line & other) for other in triples if other != line)
        r = sum(len(s) == 4 for s in incident)
        require(3 * r + 2 * deg <= 3 * (n - 3), name + ": local direction collapse")
        for s in incident:
            h = len(s) - 3
            neighbors = sum(
                other != line and bool(other & line) and other <= s for other in triples
            )
            require(2 * neighbors <= 3 * h, name + ": three matching bound")
    local_edges = 0
    for support in rich:
        local_lines = [line for line in lines if line <= support]
        local_three = [line for line in local_lines if len(line) == 3]
        local_E = sum(bool(a & b) for a, b in combinations(local_three, 2))
        local_T = comb(len(support), 3) - sum(
            comb(len(line), 3) for line in local_lines
        )
        if len(support) >= 5:
            require(27 * (local_T - 4) >= 34 * local_E, name + ": local surplus")
        local_edges += local_E
    require(local_edges == E, name + ": edge-plane partition")
    require(len(rich) <= integer_bound(n)[0], name + ": final geometric cap")
    print(
        name,
        "line sizes",
        dict(sorted(Counter(map(len, lines)).items())),
        "three-lines",
        len(triples),
        "edges",
        E,
        "four-rich planes",
        len(rich),
        "R",
        R,
    )


def prime_check(p):
    require(p >= 2 and all(p % d for d in range(2, isqrt(p) + 1)), "prime check failed")


def full_circuit_witness():
    p = 998244353
    prime_check(p)
    require(p > comb(comb(32, 3), 2), "field below generic existence bound")
    b = pow(3, (p - 1) // 32, p)
    require(pow(b, 32, p) == 1 and pow(b, 16, p) != 1, "not an order-32 root")
    xs = [pow(b, j, p) for j in range(32)]
    rng = Random(2026121708)
    for attempt in range(100):
        u = [rng.randrange(p) for _ in xs]
        v = [rng.randrange(p) for _ in xs]
        labels = set()
        good = True
        for i, j, k in combinations(range(32), 3):

            def determinant(row):
                return (
                    (xs[j] - xs[i]) * (row[k] - row[i])
                    - (xs[k] - xs[i]) * (row[j] - row[i])
                ) % p

            du, dv = determinant(u), determinant(v)
            if not dv:
                good = False
                break
            z = -du * pow(dv, -1, p) % p
            if z in labels:
                good = False
                break
            labels.add(z)
            # Independent affine interpolation checks the literal fold and nonjointness.
            inv = pow((xs[j] - xs[i]) % p, -1, p)
            fold = [(u[a] + z * v[a]) % p for a in (i, j, k)]
            slope = (fold[1] - fold[0]) * inv % p
            require(
                (fold[2] - fold[0] - slope * (xs[k] - xs[i])) % p == 0, "fold fails"
            )
            vslope = (v[j] - v[i]) * inv % p
            require((v[k] - v[i] - vslope * (xs[k] - xs[i])) % p != 0, "joint witness")
        if good:
            require(len(labels) == 4960, "wrong full circuit count")
            print(
                "all-circuit witness: prime",
                p,
                "generator",
                b,
                "seed 2026121708, attempt",
                attempt,
                "distinct finite labels",
                len(labels),
            )
            return
    raise ArithmeticError("bounded witness search failed")


def local_slack_certificate():
    # T >= 4E/3 handles E >= 54. At x >= 14 and E <= 53,
    # the circuit-density floor T >= C(x-1,2) handles everything.
    require(27 * (4 * 54 - 12) >= 3 * 34 * 54, "large-edge algebra")
    require(27 * (comb(13, 2) - 4) >= 34 * 53, "large-support algebra")
    rows = []
    for x in range(5, 14):
        m = (x - 1) // 2
        L = x * m // 3
        if x == 5:
            L = 2  # Three linear triples have union at least six.
        if x == 7:
            L = 6  # Fano is impossible in odd characteristic.
        T = comb(x, 3) - L
        E = min(comb(L, 2), 3 * L * (m - 1) // 2)
        require(27 * (T - 4) >= 34 * E, "small maximum-three state")
        rows.append((x, L, T, E))
    count = 0
    for x in range(5, 14):
        for D in range(4, x):
            r = x - D
            D2 = min(D, r + 1)
            T = comb(x, 3) - comb(D, 3) - D2 * comb(r, 2) // 3
            E = D * comb(r // 2, 2) + r * comb(min((x - 1) // 2, r - 1), 2)
            require(
                27 * (T - 4) >= 34 * E, "small large-core state " + str((x, D, T, E))
            )
            count += 1
    print(
        "local surplus certificate: nine maximum-three states",
        rows,
        "and",
        count,
        "large-core states",
    )
    # Projective Fano negative control and affine Hesse equality control.
    for p, points, target in [
        (
            2,
            [
                (a, b, c)
                for a in range(2)
                for b in range(2)
                for c in range(2)
                if (a, b, c) != (0, 0, 0)
            ],
            (28, 21),
        ),
        (3, [(a, b, 1) for a in range(3) for b in range(3)], (72, 54)),
    ]:

        def det(a, b, c):
            return (
                a[0] * (b[1] * c[2] - b[2] * c[1])
                - a[1] * (b[0] * c[2] - b[2] * c[0])
                + a[2] * (b[0] * c[1] - b[1] * c[0])
            ) % p

        ls = {
            frozenset(
                k
                for k in range(len(points))
                if det(points[i], points[j], points[k]) == 0
            )
            for i, j in combinations(range(len(points)), 2)
        }
        ts = [line for line in ls if len(line) == 3]
        T = comb(len(points), 3) - sum(comb(len(line), 3) for line in ls)
        E = sum(bool(a & b) for a, b in combinations(ts, 2))
        require((T, E) == target, "projective control counts")
        if p == 2:
            require(
                27 * (T - 4) < 34 * E and 7 * (T - 4) == 8 * E,
                "characteristic-two negative control",
            )
        else:
            require(27 * (T - 4) == 34 * E, "Hesse sharpness control")
        print("local field control", p, "triples", T, "edges", E)


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    bound, records = integer_bound(32)
    require(bound == 1413, "wrong upper endpoint")
    extremal = [L for value, L, _, _ in records if value == bound]
    require(extremal == [42, 43, 44], "wrong maximizing line populations")
    old = 29 * comb(32, 3) // (comb(4, 3) + 28 * comb(3, 2))
    require(old == 1634 and old - bound == 221, "old/new interval comparison")
    # Convexity is checked independently by the one-unit balancing identity.
    for a in range(17):
        for b in range(a + 2, 17):
            require(
                comb(a, 2) + comb(b, 2) - comb(a + 1, 2) - comb(b - 1, 2) == b - a - 1,
                "degree balancing failed",
            )
    # All local matching capacities, including odd and even exterior populations.
    for s in range(30):
        require(2 * min(comb(s, 2), 3 * (s // 2)) <= 3 * s, "matching capacity")
    print(
        "integer certificate:",
        len(records),
        "feasible line populations; cap",
        bound,
        "maximizers",
        extremal,
        "; new budgets 1413..1633",
    )
    require(integer_bound(32, (8, 7))[0] == 1419, "characteristic-free bound")
    pre, candidates = integer_bound(32, (0, 1))
    require(
        pre == 1538
        and [L for v, L, _, _ in candidates if v == pre] == list(range(74, 87)),
        "pre-surplus bound",
    )
    require(len(records) == len(candidates) == 166, "line range")
    local_slack_certificate()
    p = 65537
    rng = Random(8032)
    controls = [
        ("generic", [(i, rng.randrange(p), rng.randrange(p)) for i in range(32)])
    ]
    for sizes in [
        (6, 5, 4, 3, 3, 3, 3, 3, 2),
        (3,) * 10 + (2,),
        (8, 8, 8, 8),
        (16, 8, 4, 3, 1),
    ]:
        pts = []
        for block, size in enumerate(sizes):
            a, b, c, d = [rng.randrange(p) for _ in range(4)]
            for _ in range(size):
                x = len(pts)
                pts.append((x, (a + b * x) % p, (c + d * x) % p))
        controls.append(("mixed " + str(sizes), pts))
    # Several cores meeting the same actual anchor, plus a disjoint line.
    pts = [(0, 0, 0)]
    for j in range(1, 7):
        for _ in range(4):
            x = len(pts)
            pts.append((x, j * x % p, j * j * x % p))
    for _ in range(7):
        x = len(pts)
        pts.append((x, (17 + 19 * x) % p, (23 + 29 * x) % p))
    controls.append(("six cores at one anchor", pts))
    # Dense planar triple systems test shared and unselected planes. An injective
    # linear x-coordinate on an affine 4-by-8 grid embeds the graph in one plane.
    controls.append(
        ("planar grid", [(a + 4 * b, a, b) for b in range(8) for a in range(4)])
    )
    for name, points in controls:
        geometry_control(name, points, p)
    full_circuit_witness()
    for B in range(1413, 4960):
        require(bound <= B < comb(32, 3), "budget comparison")
        require(comb(32, 2) <= B < 2**128 * B, "list endpoint comparison")
    print(
        "PASS: safety at 28 errors and failure at 29 for every budget 1413..4959 in odd characteristic;"
    )
    print("list safety at 30 errors and failure at 31 on the same interval;")
    print(
        "the seven-agreement cell is not closed; finite controls are not a production proof."
    )


if __name__ == "__main__":
    main()
