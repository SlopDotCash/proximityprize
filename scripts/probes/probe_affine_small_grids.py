#!/usr/bin/env python3
"""Independent exact controls for AffineSmallGrids and SmallGraphLines.

Standard library only. These finite controls do not replace the universal
Lean proofs and imply no production threshold. Every check uses explicit
exceptions, so python -O preserves all validation.
"""

import argparse
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd
import json


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def prime(p):
    return p >= 2 and all(p % d for d in range(2, int(p**0.5) + 1))


def differences(points, p):
    return Counter((a - b) % p for a in points for b in points if a != b)


def normalize(v, p):
    first = next((a for a in v if a % p), None)
    require(first is not None, "zero projective representative")
    inv = pow(first, -1, p)
    return tuple(a * inv % p for a in v)


def projective_plane(p):
    require(prime(p), "prime field required")
    return sorted({normalize(v, p) for v in product(range(p), repeat=3) if any(v)})


def full_lines(points, p):
    """All full projective line intersections of size at least two."""
    lines = {}
    for coefficients in projective_plane(p):
        sites = frozenset(
            i
            for i, v in enumerate(points)
            if sum(a * b for a, b in zip(coefficients, v)) % p == 0
        )
        if len(sites) >= 2:
            require(sites not in lines, "two distinct lines share two sites")
            lines[sites] = coefficients
    return lines


def check_differences():
    counts = {}
    for p in (11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        require(prime(p), "nonprime in prime list")
        count = 0
        for points in combinations(range(p), 4):
            multiplicities = differences(points, p)
            require(sum(multiplicities.values()) == 12, "ordered pair count")
            require(
                any(n == 1 for n in multiplicities.values()),
                f"unique difference failed: p={p}, X={points}",
            )
            count += 1
        counts[p] = count
    # The field restriction is mathematically needed by the difference theorem.
    for p, points in ((5, (0, 1, 2, 3)), (7, (0, 1, 2, 4))):
        require(
            all(n >= 2 for n in differences(points, p).values()),
            f"missing small-characteristic difference counterexample: {p}",
        )
    return counts


def grid_controls():
    counts = {}
    exceptions = {}
    for p in (5, 7, 11, 13):
        coordinate_sets = [(0, 1) + rest for rest in combinations(range(2, p), 2)]
        checked = 0
        found = None
        # This explicitly enumerates only normalized coordinate sets and slope 1.
        # Universal slopes and arbitrary sets are the Lean theorem, not this test.
        for x in coordinate_sets:
            for y in coordinate_sets:
                for holes in permutations(range(4)):
                    sites = [
                        (x[i], y[j])
                        for i in range(4)
                        for j in range(4)
                        if j != holes[i]
                    ]
                    require(len(set(sites)) == 12, "punctured grid has wrong size")
                    require(
                        set(Counter(a for a, _ in sites).values()) == {3}, "column size"
                    )
                    require(
                        set(Counter(b for _, b in sites).values()) == {3}, "row size"
                    )
                    projected = Counter((a - b) % p for a, b in sites)
                    if p > 7:
                        require(
                            len(projected) > 4,
                            f"forbidden twelve-site projection: {p}, {x}, {y}, {holes}",
                        )
                    if len(projected) == 4 and set(projected.values()) == {3}:
                        if found is None:
                            found = sites
                    checked += 1
        counts[p] = checked
        if found is not None:
            exceptions[p] = found
    # A transparent characteristic-five twelve-point counterexample.
    sites = [(x, y) for x in range(1, 5) for y in range(1, 5) if x != y]
    for f in (lambda x, y: x, lambda x, y: y, lambda x, y: (x - y) % 5):
        require(
            Counter(f(*point) for point in sites)
            == Counter({a: 3 for a in range(1, 5)}),
            "characteristic-five triple partition",
        )
    # Characteristic-three full nine-point grid.
    sites = list(product(range(3), repeat=2))
    for f in (lambda x, y: x, lambda x, y: y, lambda x, y: (x - y) % 3):
        require(
            sorted(Counter(f(*point) for point in sites).values()) == [3, 3, 3],
            "characteristic-three grid control",
        )
    return counts, exceptions


def check_projective_exceptions():
    plane = projective_plane(3)
    require(len(plane) == 13, "PG(2,3) size")
    lines = full_lines(plane, 3)
    require(
        Counter(map(len, lines)) == Counter({4: 13}),
        "13-site characteristic-three control",
    )
    punctured = plane[1:]
    lines = full_lines(punctured, 3)
    require(
        Counter(map(len, lines)) == Counter({4: 9, 3: 4}),
        "12-site characteristic-three control",
    )
    return {
        "PG(2,3)": {"sites": 13, "four_lines": 13},
        "PG(2,3) minus one point": {"sites": 12, "four_lines": 9, "three_lines": 4},
    }


def check_degree_profiles():
    checked = 0
    for low in product(range(17), repeat=5):
        if sum(low) > 16:
            continue
        counts = low + (16 - sum(low),)
        flags = sum(j * n for j, n in enumerate(counts))
        if flags % 4:
            continue
        b = flags // 4
        h = counts[5]
        if h * (h - 1) > 2 * b:
            continue
        require(b <= 17, "sixteen-site line cap from high-pair inequality")
        if counts[0] == 0:
            e = sum((j * (j - 1) // 2) * n for j, n in enumerate(counts))
            require(e <= 2 * (4 * b - 16) + 12, "sixteen-site E44 bound")
        checked += 1
    # The thirteen-site final contradiction after b=11,h=5.
    require(5 * 4 > 2 * 4 * 5 - 2 * 11, "thirteen-site final contradiction")
    return checked


def poly_add(a, b, p):
    return tuple(
        ((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p
        for i in range(max(len(a), len(b)))
    )


def poly_scale(a, c, p):
    return tuple(c * x % p for x in a)


def poly_mul(a, b, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = (out[i + j] + x * y) % p
    return tuple(out)


def check_universal_chart():
    controls = {}
    for p in (2, 3, 5, 7, 11):
        points = projective_plane(p)
        for a, b, c in points:
            den = (a, b, c)
            num = (b, 0, 0, c)
            require(any(den), "chart denominator identically zero")
            for d, e, f in points:
                r = (f, 0, -d % p, -e % p, d)
                u = (e, -d % p)
                require(any(r), "nonzero line became vertical")
                lhs = poly_add(
                    poly_add(poly_scale(den, d, p), poly_mul(u, num, p), p),
                    poly_scale(r, c, p),
                    p,
                )
                require(
                    lhs == ((d * a + e * b + f * c) % p, 0, 0, 0, 0),
                    "homogeneous/affine chart identity",
                )
        for v, w in combinations(points, 2):
            nv, nw = (v[1], 0, 0, v[2]), (w[1], 0, 0, w[2])
            cross = poly_add(
                poly_mul(nv, w, p), poly_scale(poly_mul(nw, v, p), -1, p), p
            )
            require(any(cross), "two projective sites have equal rational abscissas")
            require(cross[0] == (v[1] * w[0] - w[1] * v[0]) % p, "minor at degree zero")
            require(cross[2] == (v[1] * w[2] - w[1] * v[2]) % p, "minor at degree two")
            require(
                cross[3] == (v[2] * w[0] - w[2] * v[0]) % p, "minor at degree three"
            )
        controls[p] = len(points)
    # Positive, nonvacuous twelve-site control: dual Hesse configuration.
    roots = [a for a in range(13) if pow(a, 3, 13) == 1]
    require(len(roots) == 3, "cube roots in F13")
    hesse = [(1, 0, 0), (0, 1, 0), (0, 0, 1)] + [
        (1, a, b) for a in roots for b in roots
    ]
    lines = full_lines(hesse, 13)
    require(
        Counter(map(len, lines)) == Counter({4: 9, 2: 12}),
        "dual Hesse incidence control",
    )
    return {
        "projective_point_counts": controls,
        "dual_hesse_F13": {
            "sites": 12,
            "four_lines": 9,
            "three_lines": 0,
            "two_lines": 12,
        },
    }


def check_nonternary_price():
    local_count = 0
    for size in range(7, 33):
        for lines in range(size * ((size - 1) // 3) // 4 + 1):
            if size == 13 and lines > 10:
                continue
            for ordered_pairs in range(
                1, min(lines * (lines - 1), 4 * lines * ((size - 1) // 3 - 1)) + 1
            ):
                triples = max(27, 2 * (size - 4) * lines, (3 * ordered_pairs + 1) // 2)
                require(
                    136 + 25 * ordered_pairs <= 17 * triples,
                    f"nonternary local price: {size, lines, ordered_pairs, triples}",
                )
                local_count += 1
    max_count = 0
    for lines in range(81):
        for ordered_pairs in range(
            max(0, 16 * lines - 192, 24 * lines - 384),
            min(lines * (lines - 1), 36 * lines) + 1,
        ):
            remaining = 112 * lines - 3 * ordered_pairs
            if remaining < 0:
                continue
            exceptional = remaining // 4
            triples = 4960 - 4 * lines
            upper = (17 * triples + 34 * exceptional - 25 * ordered_pairs) // 136
            require(upper <= 704, "global 704 price failed")
            max_count = max(max_count, upper)
    require(max_count == 704, "704 bound not attained in integer relaxation")
    require(
        3**86 < 704 * 2**128 and 705 * 2**128 < 3**87,
        "characteristic-three budget exclusion",
    )
    return {
        "local_profiles": local_count,
        "global_integer_bound": max_count,
        "budget_704_excludes_characteristic_three": True,
    }


def check_endpoint():
    p = 180271 * 2**120 + 1
    require(p - 1 == 2**120 * 7**2 * 13 * 283, "complete endpoint factorization")
    divisors = (2, 7, 13, 283)
    require(all(prime(q) for q in divisors), "endpoint factor primality")
    require(pow(3, p - 1, p) == 1, "endpoint Fermat identity")
    for q in divisors:
        require(
            gcd(pow(3, (p - 1) // q, p) - 1, p) == 1, "endpoint Lucas order certificate"
        )
    root = pow(3, (p - 1) // 32, p)
    require(root == 12886696528258569212875921644798894722234, "endpoint generator")
    require(pow(root, 32, p) == 1 and pow(root, 16, p) == p - 1, "endpoint root order")
    require(p // 2**128 == 704 and p < 2**256, "endpoint budget and size")
    return {"prime": p, "budget": 704, "root_order": 32, "Lucas_base": 3}


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    difference_counts = check_differences()
    grid_counts, grid_exceptions = grid_controls()
    projective_exceptions = check_projective_exceptions()
    profiles = check_degree_profiles()
    chart = check_universal_chart()
    price = check_nonternary_price()
    endpoint = check_endpoint()
    print(
        json.dumps(
            {
                "status": "all exact controls passed",
                "four_sets_per_prime": difference_counts,
                "punctured_grids_per_prime": grid_counts,
                "small_characteristic_grid_examples": grid_exceptions,
                "characteristic_three_exceptions": projective_exceptions,
                "sixteen_site_degree_profiles": profiles,
                "universal_chart_controls": chart,
                "nonternary_price_controls": price,
                "certified_endpoint": endpoint,
                "scope": "finite controls only; universal results are proved in Lean; no production closure",
            },
            sort_keys=True,
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
