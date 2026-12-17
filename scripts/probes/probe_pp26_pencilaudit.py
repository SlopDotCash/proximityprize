#!/usr/bin/env python3
"""Exact tests of local dependence and locator shadows; no external packages.

The general proofs are in pp26-pencilaudit.md. Finite-field enumerations below
are regression evidence, not a proof of an unrestricted prize threshold.
"""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb
from random import Random

BLS_PRIME = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = 154095187621958656428822154526901524485


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def hyper_tail(n, red, draws, threshold):
    assert 0 <= red <= n and 0 <= draws <= n
    if threshold <= 0:
        return Fraction(1)
    return Fraction(
        sum(choose(red, k) * choose(n - red, draws - k) for k in range(threshold, red + 1)),
        choose(n, draws),
    )


def seed_cutoff(d, c, t):
    return min(t, d - c, (d + 1) // (c + 1))


def shadow_probability(n, d, c, t, q=None):
    """Upper probability that t evaluations leave a nonzero polynomial."""
    assert 0 <= c < d and d < n and 0 <= t <= d
    if c == 0:
        return Fraction(1)
    if q is None:
        q = seed_cutoff(d, c, t)
    assert 0 <= q <= seed_cutoff(d, c, t)
    threshold = t - d + c
    answer = Fraction(0)
    for k in range(c + 2):
        weight = Fraction(choose(c + 1, k) * choose(n - c - 1, q - k), choose(n, q))
        b = max(k - 1, 0)
        answer += weight * hyper_tail(n - q, c - b, t - q, threshold - b)
    return answer


def johnson_packing(v, weight):
    """Constant-weight distance-four cap from repeated incidence counting."""
    assert 0 <= weight <= v
    answer = 1
    for j in range(2, weight + 1):
        answer = (v - weight + j) * answer // j
    return answer


def shadow_cap(n, d, c, t):
    return Fraction(
        choose(n, t) * johnson_packing(n - t, d - t), choose(d, t)
    ) * shadow_probability(n, d, c, t)


def rank(rows, p):
    if not rows:
        return 0
    a = [[x % p for x in row] for row in rows]
    out = 0
    for col in range(len(a[0])):
        pivot = next((j for j in range(out, len(a)) if a[j][col]), None)
        if pivot is None:
            continue
        a[out], a[pivot] = a[pivot], a[out]
        inv = pow(a[out][col], -1, p)
        a[out] = [x * inv % p for x in a[out]]
        for j in range(out + 1, len(a)):
            if a[j][col]:
                b = a[j][col]
                a[j] = [(x - b * y) % p for x, y in zip(a[j], a[out])]
        out += 1
        if out == len(a):
            break
    return out


def kernel(rows, cols, p):
    a = [[x % p for x in row] for row in rows]
    pivots = []
    for col in range(cols):
        j = next((j for j in range(len(pivots), len(a)) if a[j][col]), None)
        if j is None:
            continue
        i = len(pivots)
        a[i], a[j] = a[j], a[i]
        inv = pow(a[i][col], -1, p)
        a[i] = [x * inv % p for x in a[i]]
        for j in range(len(a)):
            if j != i and a[j][col]:
                b = a[j][col]
                a[j] = [(x - b * y) % p for x, y in zip(a[j], a[i])]
        pivots.append(col)
    out = []
    for col in range(cols):
        if col in pivots:
            continue
        v = [0] * cols
        v[col] = 1
        for j, pivot in enumerate(pivots):
            v[pivot] = -a[j][col] % p
        out.append(v)
    return out


def eval_rows(basis, grid, p):
    return [[sum(a * pow(x, j, p) for j, a in enumerate(f)) % p for f in basis] for x in grid]


def local_dependency_dimension(evals, q, p):
    n, m = len(evals), len(evals[0])
    relations = []
    for size in range(1, q + 1):
        for sites in combinations(range(n), size):
            rows = [[evals[i][j] for i in sites] for j in range(m)]
            for z in kernel(rows, size, p):
                v = [0] * n
                for i, x in zip(sites, z):
                    v[i] = x
                if rank(relations + [v], p) > len(relations):
                    relations.append(v)
    return len(relations)


def loopless_matroid_controls():
    tested = 0
    # Every multiset of six nonzero binary 3-vectors, and every multiset
    # of six projective ternary 2-vectors. These include parallel classes.
    for p, vectors in (
        (2, list(product(range(2), repeat=3))[1:]),
        (3, [(1, 0), (0, 1), (1, 1), (1, 2)]),
    ):
        n = 6
        for config in combinations_with_replacement(vectors, n):
            r = rank(config, p)
            c = n - r
            for t in range(n + 1):
                histogram = [0] * (c + 1)
                for sites in combinations(range(n), t):
                    b = t - rank([config[i] for i in sites], p)
                    histogram[b] += 1
                for b in range(c + 1):
                    actual = sum(histogram[b:])
                    model = sum(
                        choose(c + 1, k) * choose(n - c - 1, t - k)
                        for k in range(c + 2)
                        if max(k - 1, 0) >= b
                    )
                    assert actual <= model, (p, config, t, b, actual, model)
            tested += 1
    print("loopless matroid multiset configurations:", tested)


def polynomial_controls():
    cases = []
    # All hyperplanes of the four-dimensional polynomial space over F_7.
    p, d = 7, 3
    for first in range(d + 1):
        for tail in product(range(p), repeat=d - first):
            row = [0] * first + [1] + list(tail)
            cases.append((p, d, 1, list(range(p)), kernel([row], d + 1, p)))
    rng = Random(260716)
    for p, d, c, n, repeats in (
        (11, 5, 2, 8, 24),
        (101, 8, 2, 11, 16),
        (1009, 11, 3, 14, 5),
        (BLS_PRIME, 8, 2, 11, 3),
    ):
        grid = list(range(n))
        for _ in range(repeats):
            constraints = [[rng.randrange(p) for _ in range(d + 1)] for _ in range(c)]
            if rank(constraints, p) == c:
                cases.append((p, d, c, grid, kernel(constraints, d + 1, p)))
        # One cluster of c+1 parallel evaluations; all rows contain constants.
        constraints = [
            [(pow(j, a, p) - pow(0, a, p)) % p for a in range(d + 1)] for j in range(1, c + 1)
        ]
        cases.append((p, d, c, grid, kernel(constraints, d + 1, p)))
    accepted = shadow_tests = local_tests = 0
    for p, d, c, grid, basis in cases:
        ev = eval_rows(basis, grid, p)
        if any(not any(row) for row in ev):
            continue  # The theorem requires no evaluation loops on this grid.
        n, m = len(grid), len(basis)
        assert m == d + 1 - c
        q = seed_cutoff(d, c, d - 1)
        assert local_dependency_dimension(ev, q, p) <= c
        local_tests += 1
        for t in range(max(0, d - c), d + 1):
            nonspanning = sum(
                rank([ev[i] for i in sites], p) < m for sites in combinations(range(n), t)
            )
            bound = choose(n, t) * shadow_probability(n, d, c, t)
            old = hyper_tail(n, c, t, t - d + c)
            assert nonspanning <= bound, (p, d, c, t, nonspanning, bound)
            assert shadow_probability(n, d, c, t) <= old
            shadow_tests += 1
        accepted += 1
    # The cutoff cannot be silently discarded: two independent pair relations
    # in <1,X^2> over F_5, despite polynomial codimension one.
    ev = eval_rows([[1, 0, 0], [0, 0, 1]], list(range(5)), 5)
    assert local_dependency_dimension(ev, 1, 5) == 0
    assert local_dependency_dimension(ev, 2, 5) == 2 > 1
    print(
        "polynomial spaces:",
        accepted,
        "local-code tests:",
        local_tests,
        "shadow tests:",
        shadow_tests,
        "cutoff negative control: PASS",
    )


def multiply_linear(poly, linear, p):
    out = {}
    for powers, coeff in poly.items():
        for j, a in enumerate(linear):
            exponent = list(powers)
            exponent[j] += 1
            exponent = tuple(exponent)
            out[exponent] = (out.get(exponent, 0) + a * coeff) % p
    return {e: a for e, a in out.items() if a}


def basis_product_controls():
    rng = Random(134137)
    tested = 0
    for p in (5, 101, 1009, BLS_PRIME):
        for _ in range(65):
            groups = rng.randrange(3, min(p + 1, 7))
            r = rng.randrange(1, 5)
            vectors, labels = [], []
            for a in range(groups):
                for _ in range(rng.randrange(1, 3)):
                    vectors.append([rng.randrange(p) for _ in range(r)])
                    labels.append(a)
            if rank(vectors, p) != r:
                continue
            if any(
                rank([v for v, a in zip(vectors, labels) if a != b], p) != r for b in range(groups)
            ):
                continue
            h = 0
            for a, b in combinations(range(groups), 2):
                drop = r - rank([v for v, j in zip(vectors, labels) if j not in (a, b)], p)
                h += choose(drop + 1, 2)
            polynomials = []
            for sites in combinations(range(len(vectors)), r):
                if rank([vectors[i] for i in sites], p) != r:
                    continue
                f = {(0, 0, 0): 1}
                for i in sites:
                    a = labels[i]
                    f = multiply_linear(f, (1, a, a * a), p)
                polynomials.append(f)
            monomials = [(a, b, r - a - b) for a in range(r + 1) for b in range(r - a + 1)]
            actual = rank([[f.get(m, 0) for m in monomials] for f in polynomials], p)
            assert actual >= choose(r + 2, 2) - h, (p, r, labels, actual, h)
            tested += 1
    print("quadratic basis-product configurations:", tested)


def graph_controls():
    for r in range(61, 73):

        def edge_cap(q):
            return choose(min(q, r - 2) + 1, 2) + choose(max(q - r + 2, 0) + 1, 2)

        @lru_cache(None)
        def dp(remaining, previous, level):
            if remaining == 0 or level >= r - 1:
                return 0
            return max(
                [0]
                + [
                    level * edge_cap(q) + dp(remaining - q, q, level + 1)
                    for q in range(1, min(remaining, previous) + 1)
                ]
            )

        loss = dp(r, r, 1)
        dimension = choose(r + 2, 2) - loss
        assert dimension == 3 * r - 6  # An exact finite DP result, not a general theorem.
        assert BUDGET * dimension > choose(138, r)
    print("graph-partition bounds: PASS for all 12 splits, dimension 3r-6")


def compression_cap(total_dimension, c, r, codim):
    s = total_dimension - r
    d = s + c
    n = d + r + 1 - codim
    core = shadow_cap(n, d, c, d - 1)
    padded = (choose(n, d - 1) - d * core) / (1 + (d - 1) * (n - d + 1))
    # Core and padded labels spend disjoint faces of the same finite lattice.
    outside = (
        max([Fraction(choose(n, d - t - 1), d - t) for t in range(1, d)] + [Fraction(1)])
        if codim
        else Fraction(0)
    )
    return core + padded + outside


def lattice_controls():
    tested = 0
    for n in range(4, 10):
        universe = frozenset(range(n))
        for d in range(2, n):
            core = frozenset(range(d - 1))
            extensions = [core | {x} for x in universe - core]
            faces = {frozenset(s) for e in extensions for s in combinations(e, d - 1)}
            assert len(faces) == 1 + (d - 1) * (n - d + 1)
            for j in (d - 1, d):
                for other in combinations(range(n), j):
                    other = frozenset(other)
                    if len(core | other) <= d + 1:
                        continue
                    others = [other] if j == d else [other | {x} for x in universe - other]
                    other_faces = {frozenset(s) for e in others for s in combinations(e, d - 1)}
                    assert faces.isdisjoint(other_faces)
                    tested += 1
    print("shared finite-lattice face checks:", tested)


def production_controls():
    n, degree, agreement = 2**30, 2**29 - 1, 549453955
    gap = agreement - degree
    error = n - agreement
    assert (gap, error) == (12583044, 524287869)
    for r in range(61, 73):
        s, c = 133 - r, 3
        d = s + c
        assert error // d < gap
        assert choose(136, r) <= BUDGET * (r + 1)
        old = Fraction(choose(137, d - 1), d) * hyper_tail(137, c, d - 1, c - 1)
        new = shadow_cap(137, d, c, d - 1)
        assert new < old < BUDGET
        assert compression_cap(133, c, r, 0) < BUDGET
        assert compression_cap(133, c, r, 1) < BUDGET
    # Compare every split, not only central samples. These are bounds on the
    # specified compressed configuration, not unrestricted dimension exclusions.
    expected = {
        (133, 3): 72795540463247248403239582917286379496,
        (133, 6): 126732001454048271963859744279535558412,
        (134, 3): 143715105236066183112173696205836606222,
    }
    for (total, c), floor in expected.items():
        cap, at = max((compression_cap(total, c, r, 0), r) for r in range(2, total - 1))
        assert cap.numerator // cap.denominator == floor and cap < BUDGET
        print("compressed codim-zero:", total, c, "worst r", at, "floor cap", floor)
    for total, c, codim in ((133, 7, 0), (134, 3, 1), (135, 3, 0)):
        cap = max(compression_cap(total, c, r, codim) for r in range(2, total - 1))
        assert cap > BUDGET
    # More locator dimensions in the fully contained, unpadded stratum.
    for c in range(3, 11):
        r, s = 66, 67
        d, n = s + c, r + s + c + 1
        old = Fraction(choose(n, d - 1), d) * hyper_tail(n, c, d - 1, c - 1)
        cap = shadow_cap(n, d, c, d - 1)
        assert cap < old
        if 7 <= c <= 9:
            assert cap < BUDGET < old
        if c == 10:
            assert cap > BUDGET
        # All nontrivial lower shadows, plus the trivial full-root-set bound.
        alternatives = [(shadow_cap(n, d, c, t), t) for t in range(d - c, d + 1)]
        assert min(alternatives)[1] == d - 1
        print(
            "contained stratum:",
            "c",
            c,
            "q",
            seed_cutoff(d, c, d - 1),
            "floor cap",
            cap.numerator // cap.denominator,
        )
    print("production arithmetic and retained failures: PASS")


def combined_degree_controls():
    # Recompute the common-quotient numerical surface independently; do not
    # import the verifier on origin/main or assume that its tight cases close.
    def quotient_cap(r, message_degree, locator_degree):
        s = 133 - r
        return min(
            choose(133, r),
            choose(r + locator_degree + 1, r) // (r + 1),
            choose(s + message_degree + 3, s) // (s + 1),
        )

    tight = [
        (r, 133 - r, u, 137 - u)
        for r in range(1, 133)
        for u in range(max(1, r - 1), 137 - (133 - r) + 1)
        if quotient_cap(r, u, 137 - u) > BUDGET
    ]
    assert tight == [(66, 67, 67, 70), (67, 66, 68, 69)]
    assert all(v == s + 3 for r, s, u, v in tight)
    for r in range(61, 73):
        assert choose(135, r) <= BUDGET * (r + 1 - 43)
    next_survivors = [
        (r, 133 - r, u, 138 - u)
        for r in range(61, 73)
        for u in range(r - 1, 138 - (133 - r) - 3)
        if quotient_cap(r, u, 138 - u) > BUDGET
    ]
    assert next_survivors == [
        (63, 70, 64, 74),
        (64, 69, 65, 73),
        (65, 68, 66, 72),
        (66, 67, 67, 71),
        (67, 66, 68, 70),
    ]
    print(
        "joint intrinsic-degree consequence: excludes sum 137;"
        " five sum-138 numerical survivors retained"
    )


def quarter_controls():
    count = 0
    for f, x, h, v in product(range(-3, 8), range(5), range(-5, 15), range(6)):
        # h is the residual grade H-j*mu.
        direct = sum(t + 4 * x > h and 1 <= f + 1 - t <= v for t in range(x, f + 1))
        closed = max(0, min(v, f - h + 4 * x, f + 1 - x))
        assert direct == closed
        count += 1
    charge = 154023412200066681542646682917194898237
    assert BUDGET - charge == 71775421891974886175471609706626248
    assert 2**30 - 474079800 == 599662024
    print("quarter-note refund integer checks:", count, "reserve arithmetic: PASS")


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    loopless_matroid_controls()
    polynomial_controls()
    basis_product_controls()
    graph_controls()
    lattice_controls()
    production_controls()
    combined_degree_controls()
    quarter_controls()
    print("ALL EXACT REGRESSIONS PASSED; written mathematics, not a Lean certificate")


if __name__ == "__main__":
    main()
