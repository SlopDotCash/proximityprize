#!/usr/bin/env python3
"""Exact rotation-Casoratian rank certificates and compatible boundary triples.

The production theorem is uniform and written; this probe does not enumerate
production-size matrices. All finite computations use integers modulo primes.
"""

from itertools import combinations, product, permutations
import json
import random

PRIMES = (
    365375409332725729550921208179070755120141565953,
    730750818665451459101842416358141509841924915201,
    52435875175126190479447740508185965837690552500527637822603658699938581184513,
)
TARGETS = (("P1", 578816246), ("P2", 578814772), ("BLS", 549453955))


def emit(**kw):
    print(json.dumps(kw, sort_keys=True), flush=True)


def trim(a):
    a = list(a)
    while len(a) > 1 and not a[-1]:
        a.pop()
    return a


def add(a, b, p):
    c = [0] * max(len(a), len(b))
    for j, x in enumerate(a):
        c[j] += x
    for j, x in enumerate(b):
        c[j] += x
    return trim([x % p for x in c])


def scale(a, c, p):
    return trim([x * c % p for x in a])


def mul(a, b, p):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] = (c[i + j] + x * y) % p
    return trim(c)


def ev(a, x, p):
    y = 0
    for c in reversed(a):
        y = (y * x + c) % p
    return y


def rot(a, z, p):
    return [c * pow(z, j, p) % p for j, c in enumerate(a)]


def cas(a, b, z, p):
    return add(mul(a, rot(b, z, p), p), scale(mul(b, rot(a, z, p), p), -1, p), p)


def root(p, n):
    assert n & (n - 1) == 0 and (p - 1) % n == 0
    for a in range(2, p):
        z = pow(a, (p - 1) // n, p)
        if pow(z, n // 2, p) == p - 1:
            assert pow(z, n, p) == 1
            return z
    raise AssertionError


def loc(indices, z, p):
    a = [1]
    for j in indices:
        a = mul(a, [-pow(z, j, p) % p, 1], p)
    return a


def matrix(polys, e):
    b = len(polys[0]) - 1
    return [
        [P[j - k] if 0 <= j - k <= b else 0 for P in polys for k in range(e + 1)]
        for j in range(b + e + 1)
    ]


def rref(a, p):
    a = [row[:] for row in a]
    r = 0
    piv = []
    for j in range(len(a[0])):
        k = next((k for k in range(r, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        inv = pow(a[r][j], -1, p)
        a[r] = [x * inv % p for x in a[r]]
        for k in range(len(a)):
            if k != r and a[k][j]:
                c = a[k][j]
                a[k] = [(x - c * y) % p for x, y in zip(a[k], a[r])]
        piv.append(j)
        r += 1
        if r == len(a):
            break
    return a, piv


def null_vector(a, p):
    reduced, piv = rref(a, p)
    free = next(j for j in range(len(a[0])) if j not in piv)
    v = [0] * len(a[0])
    v[free] = 1
    for i, j in enumerate(piv):
        v[j] = -reduced[i][free] % p
    assert all(sum(x * y for x, y in zip(row, v)) % p == 0 for row in a)
    return v


def det(a, p):
    a = [r[:] for r in a]
    out = 1
    for j in range(len(a)):
        k = next((k for k in range(j, len(a)) if a[k][j]), None)
        if k is None:
            return 0
        if j != k:
            a[j], a[k] = a[k], a[j]
            out = -out
        x = a[j][j]
        out = out * x % p
        inv = pow(x, -1, p)
        for k in range(j + 1, len(a)):
            c = a[k][j] * inv % p
            a[k] = [(v - c * w) % p for v, w in zip(a[k], a[j])]
    return out % p


def rank_controls():
    full = dependent = square = 0
    # Different placements are important: the proof needs disjoint intervals,
    # not that the blocks themselves be consecutive with one another.
    rng = random.Random(286)
    for p, n in ((17, 16), (97, 32), (193, 64), (257, 64), *((p, 64) for p in PRIMES)):
        z = root(p, n)
        for m in range(2, 7):
            for b in range(1, min(n // m, 13) + 1):
                for gap in (0, 1):
                    if m * b + (m - 1) * gap > n:
                        continue
                    polys = [loc(range(i * (b + gap), i * (b + gap) + b), z, p) for i in range(m)]
                    for e in sorted(
                        {
                            0,
                            max(0, (b - 1) // (m - 1) - 1),
                            (b - 1) // (m - 1),
                            (b - 1) // (m - 1) + 1,
                        }
                    ):
                        a = matrix(polys, e)
                        rank = len(rref(a, p)[1])
                        cols = m * (e + 1)
                        if cols <= b + e + 1:
                            assert rank == cols, (p, n, m, b, e, gap, rank)
                            full += 1
                            if cols == len(a):
                                assert det(a, p) != 0
                                square += 1
                        else:
                            assert rank < cols
                            dependent += 1
        # Independent evaluation of the ordinary 2x2 determinant polynomial.
        for _ in range(50):
            M = rng.randrange(1, 12)
            A = [rng.randrange(p) for _ in range(M + 1)]
            B = [rng.randrange(p) for _ in range(M + 1)]
            W = cas(A, B, z, p)
            assert W[0] == 0 and len(W) - 1 < 2 * M
            for x in (0, 1, z, p - 1):
                assert (
                    ev(W, x, p)
                    == (ev(A, x, p) * ev(B, z * x % p, p) - ev(B, x, p) * ev(A, z * x % p, p)) % p
                )
    emit(
        test="all_block_rank_cases",
        full_column_rank=full,
        dimension_forced_relations=dependent,
        independent_nonzero_square_determinants=square,
        casoratian_polynomials=350,
    )


def support_sets(n, D, g, e):
    b = g + e
    c = D - g - 2 * e
    assert c >= 0 and c + 3 * b <= n
    blocks = [set(range(i * b, (i + 1) * b)) for i in range(3)]
    core = set(range(3 * b, 3 * b + c))
    # The block with index i is the equality locus of the two other labels.
    H = [core | blocks[(i + 1) % 3] | blocks[(i + 2) % 3] for i in range(3)]
    assert all(len(h) == D + g for h in H)
    assert all(len(H[i] & H[j]) == D - e for i, j in combinations(range(3), 2))
    return b, c, blocks, core, H


def boundary_triples():
    count = checks = 0
    for p in PRIMES:
        for n, g in ((16, 2), (64, 3), (128, 5)):
            D = n // 2 - 1
            z = root(p, n)
            for e in (g - 2, g - 1):
                b, c, blocks, core, H = support_sets(n, D, g, e)
                Ps = [loc(sorted(s), z, p) for s in blocks]
                mat = matrix(Ps, e)
                if e == g - 2:
                    assert len(rref(mat, p)[1]) == 3 * (e + 1)
                    assert len(mat) == len(mat[0])
                    assert det(mat, p) != 0
                    continue
                v = null_vector(mat, p)
                coeff = [trim(v[i * (e + 1) : (i + 1) * (e + 1)]) for i in range(3)]
                assert all(A != [0] for A in coeff)
                F = [mul(A, P, p) for A, P in zip(coeff, Ps)]
                assert add(add(F[0], F[1], p), F[2], p) == [0]
                L = loc(sorted(core), z, p)
                # f0-f1 vanishes on block2, f0-f2 on block1, f1-f2 on block0.
                fs = [[0], mul(L, F[2], p), scale(mul(L, F[1], p), -1, p)]
                assert all(len(f) - 1 <= D for f in fs)
                assert len({tuple(f) for f in fs}) == 3
                u = []
                for j in range(n):
                    x = pow(z, j, p)
                    required = {ev(fs[i], x, p) for i in range(3) if j in H[i]}
                    assert len(required) <= 1
                    if required:
                        u.append(next(iter(required)))
                    else:
                        used = {ev(f, x, p) for f in fs}
                        u.append(next(a for a in range(4) if a not in used))
                hits = [sum(u[j] == ev(f, pow(z, j, p), p) for j in range(n)) for f in fs]
                assert min(hits) >= D + g
                # The true supports may include extra hits, but the marked
                # block configuration already saturates the determinant budget.
                W = cas(F[0], F[1], z, p)
                M = b + e
                interiors = {j for block in blocks for j in block if (j + 1) % n in block}
                assert len(interiors) == 2 * M - 2
                assert W != [0] and len(W) - 1 == 2 * M - 1 and W[0] == 0
                assert all(ev(W, pow(z, j, p), p) == 0 for j in interiors)
                # Every pair separately has a locator witness even on the forbidden side.
                for i, j in combinations(range(3), 2):
                    inter = H[i] & H[j]
                    h = loc(sorted(inter), z, p)
                    assert len(h) - 1 == D - e
                    assert all(ev(h, pow(z, x, p), p) == 0 for x in inter)
                    checks += len(inter)
                count += 1
    emit(
        test="actual_prime_boundary_triples",
        genuine_three_message_receivers=count,
        independent_pair_locator_root_checks=checks,
        forbidden_side_square_matrices=9,
    )


def guard_controls():
    cases = []
    for p in PRIMES:
        n, b = 32, 4
        z = root(p, n)
        # Disjoint subcosets are not intervals in the primitive rotation.
        Ps = [loc([i + j * (n // b) for j in range(b)], z, p) for i in range(3)]
        assert all(P[j] == 0 for P in Ps for j in range(1, b))
        assert len(rref(matrix(Ps, 0), p)[1]) == 2
        v = null_vector(matrix(Ps, 0), p)
        assert all(v)
        assert cas([0, 1], [1, 1], 1, p) == [0]
        cases.append(dict(prime=p, coset_block_rank=2, primitive_interval_rank_expected=3))
    emit(test="geometry_and_order_guards", cases=cases)


def universal_triple_controls():
    p, n, D = 17, 8, 3
    z = root(p, n)
    xs = [pow(z, j, p) for j in range(n)]
    rng = random.Random(2866)
    count = tight = collinear = 0
    triples = [[[0], [0, 1], [0, 0, 1]]]
    for _ in range(3):
        triples.append([[rng.randrange(p) for _ in range(D + 1)] for _ in range(3)])
    for fs in triples:
        diffs = [add(fs[i], scale(fs[0], -1, p), p) for i in (1, 2)]
        assert (
            len(rref([[a[j] if j < len(a) else 0 for j in range(D + 1)] for a in diffs], p)[1]) == 2
        )
        vals = [[ev(f, x, p) for x in xs] for f in fs]
        for labels in product(range(3), repeat=n):
            u = [vals[labels[j]][j] for j in range(n)]
            H = [{j for j in range(n) if u[j] == v[j]} for v in vals]
            core = H[0] & H[1] & H[2]
            B = [(H[i] & H[j]) - core for i, j in ((0, 1), (0, 2), (1, 2))]
            M = D - len(core)
            interior = sum(sum((j + 1) % n in block for j in block) for block in B)
            assert interior <= 2 * M - 2
            tight += interior == 2 * M - 2
            count += 1
    fs = [[0], [0, 1, 1], [0, 2, 2]]
    vals = [[ev(f, x, p) for x in xs] for f in fs]
    for labels in product(range(3), repeat=n):
        u = [vals[labels[j]][j] for j in range(n)]
        H = [{j for j in range(n) if u[j] == v[j]} for v in vals]
        core = H[0] & H[1] & H[2]
        assert all(not ((H[i] & H[j]) - core) for i, j in combinations(range(3), 2))
        collinear += 1
    emit(
        test="all_received_label_choices",
        noncollinear_centers=count,
        equality_cases=tight,
        collinear_centers=collinear,
    )


def higher_casoratian_controls():
    rng = random.Random(628)
    p = PRIMES[2]
    z = root(p, 64)
    checks = 0
    for r in range(2, 6):
        for _ in range(10):
            M = 7
            fs = [[rng.randrange(p) for _ in range(M + 1)] for _ in range(r)]
            W = [0]
            for perm in permutations(range(r)):
                term = [1]
                sign = (-1) ** sum(perm[i] > perm[j] for i in range(r) for j in range(i + 1, r))
                for j, i in enumerate(perm):
                    term = mul(term, rot(fs[i], pow(z, j, p), p), p)
                W = add(W, scale(term, sign, p), p)
            a = r * (r - 1) // 2
            assert W != [0] and len(W) - 1 <= r * M - a and all(c == 0 for c in W[:a])
            for x in (0, 1, z, p - 1):
                mat = [[ev(fs[i], pow(z, j, p) * x % p, p) for i in range(r)] for j in range(r)]
                assert ev(W, x, p) == det(mat, p)
            checks += 1
    emit(
        test="higher_casoratians",
        polynomial_determinants=checks,
        independent_evaluation_determinants=4 * checks,
    )


def binary_family_barrier():
    checks = 0
    for n in range(1, 9):
        for a in range(1 << n):
            for b in range(1 << n):
                w = [a.bit_count(), b.bit_count(), (a ^ b).bit_count()]
                union = (a | b).bit_count()
                assert 2 * union == sum(w) and 3 * min(w) <= 2 * union
                checks += 1
    lower = 3 * 2**26 // 2
    for _, t in TARGETS:
        g = t - (2**29 - 1)
        assert lower >= 2 * g + 2 and lower <= 2 * (lower - g) - 2
    emit(
        test="prior_quadratic_family_survives",
        binary_union_checks=checks,
        three_graph_noncommon_lower_bound=lower,
        all_rotation_edge_budgets_automatic=True,
        simultaneous_polynomial_realization_claimed=False,
    )


def production():
    n, D = 2**30, 2**29 - 1
    for label, t in TARGETS:
        g = t - D
        safe = g - 2
        boundary = g - 1
        for e in (safe, boundary):
            b = g + e
            c = D - g - 2 * e
            assert c >= 0 and c + 3 * b < n and b + e < n
            assert c + 2 * b == t and c + b == D - e
            if e == safe:
                assert b == 2 * e + 2 and 3 * (e + 1) == b + e + 1
            else:
                assert b == 2 * e + 1 and 3 * (e + 1) == b + e + 2
        assert D - safe == n - t
        emit(
            test="production",
            field=label,
            agreements=t,
            forbidden_triple_pair_intersection=D - safe,
            compatible_boundary_pair_intersection=D - boundary,
            forbidden_cofactor_degree=safe,
            compatible_cofactor_degree=boundary,
            forbidden_block_degree=2 * g - 2,
            compatible_block_degree=2 * g - 1,
            square_rank_dimension=3 * (g - 1),
            global_safety=False,
        )
    emit(
        test="current_main_comparison",
        combined_dimension_133="already excluded on main",
        new_combined_dimension_exclusion=False,
    )


def main():
    rank_controls()
    boundary_triples()
    guard_controls()
    universal_triple_controls()
    higher_casoratian_controls()
    binary_family_barrier()
    production()
    emit(result="PASS", unrestricted_list_safety_proved=False)


if __name__ == "__main__":
    main()
