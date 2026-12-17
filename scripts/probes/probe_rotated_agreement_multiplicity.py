#!/usr/bin/env python3
"""Exact tests for the multiple-agreement rotation certificate.

Run with python3; python-flint is used only for the
independent medium-size support matrices. No floating point arithmetic.
The production proof is written, not inferred from these finite tests.
"""

from collections import Counter
from itertools import combinations, permutations, product
import json
import random

PRIMES = (
    365375409332725729550921208179070755120141565953,
    730750818665451459101842416358141509841924915201,
    52435875175126190479447740508185965837690552500527637822603658699938581184513,
)
PAIRS = tuple(sum(1 << j for j in t) for t in combinations(range(4), 2))
TRIPLES = tuple(15 ^ (1 << j) for j in range(4))
COUNTS = Counter()


def emit(**kw):
    print(json.dumps(kw, sort_keys=True), flush=True)


def det(a):
    n = len(a)
    ans = 0
    for perm in permutations(range(n)):
        term = (-1) ** sum(perm[i] > perm[j] for i in range(n) for j in range(i + 1, n))
        for i, j in enumerate(perm):
            term *= a[i][j]
        ans += term
    return ans


def trim(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def add(a, b, p):
    ans = [0] * max(len(a), len(b))
    for j, x in enumerate(a):
        ans[j] += x
    for j, x in enumerate(b):
        ans[j] += x
    return trim([x % p for x in ans])


def mul(a, b, p):
    ans = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            ans[i + j] = (ans[i + j] + x * y) % p
    return trim(ans)


def scale(a, c, p):
    return trim([x * c % p for x in a])


def ev(a, x, p):
    y = 0
    for c in reversed(a):
        y = (y * x + c) % p
    return y


def rot(a, z, p):
    return [c * pow(z, j, p) % p for j, c in enumerate(a)]


def determinant_polynomial(rows, p):
    ans = [0]
    for perm in permutations(range(len(rows))):
        term = [
            (-1)
            ** sum(perm[i] > perm[j] for i in range(len(rows)) for j in range(i + 1, len(rows)))
        ]
        for i, j in enumerate(perm):
            term = mul(term, rows[i][j], p)
        ans = add(ans, term, p)
    return ans


def cas(polys, z, p):
    return determinant_polynomial([[rot(f, pow(z, r, p), p) for f in polys] for r in range(3)], p)


def multiplicity(a, x, p):
    assert a != [0]
    count = 0
    a = list(a)
    while len(a) > 1 and ev(a, x, p) == 0:
        q = [0] * (len(a) - 1)
        q[-1] = a[-1]
        for j in range(len(q) - 2, -1, -1):
            q[j] = (a[j + 1] + x * q[j + 1]) % p
        assert (a[0] + x * q[0]) % p == 0
        a = trim(q)
        count += 1
    return count


def root(p, n):
    assert n > 1 and n & (n - 1) == 0 and (p - 1) % n == 0
    for g in range(2, 10000):
        z = pow(g, (p - 1) // n, p)
        if pow(z, n // 2, p) == p - 1:
            assert pow(z, n, p) == 1
            return z
    raise AssertionError("root search exhausted")


def loc(indices, z, p):
    a = [1]
    for j in indices:
        a = mul(a, [-pow(z, j, p) % p, 1], p)
    return a


def deficit(masks):
    answer = 0
    for subset in range(1, 8):
        common = 15
        for r in range(3):
            if subset >> r & 1:
                common &= masks[r]
        answer = max(answer, subset.bit_count() + common.bit_count() - 4)
    return answer


def row_basis(mask):
    # Coordinates are values of messages 1,2,3 minus message 0.
    group = [j for j in range(4) if mask >> j & 1]
    parts = [group] if group else []
    parts += [[j] for j in range(4) if j not in group]
    return [tuple(int(j in part) for j in range(1, 4)) for part in parts if 0 not in part]


def unit_minor(rows, rank):
    if rank == 0:
        return True
    return any(
        abs(det([[rows[i][j] for j in cs] for i in rs])) == 1
        for rs in combinations(range(3), rank)
        for cs in combinations(range(3), rank)
    )


def local_certificates():
    histogram = Counter()
    for masks in product(range(16), repeat=3):
        d = deficit(masks)
        target = 3 - d
        choices = [row_basis(m) + [(0, 0, 0)] for m in masks]
        witness = None
        for rows in product(*choices):
            # Independent upper-rank check by all minors over the integers.
            assert not any(
                det([[rows[i][j] for j in cs] for i in rs])
                for rs in combinations(range(3), target + 1)
                for cs in combinations(range(3), target + 1)
            )
            if witness is None and unit_minor(rows, target):
                witness = rows
        assert witness is not None
        histogram[d] += 1
        COUNTS["local_mask_triples"] += 1
    # Endpoint guard: a repeated triple contributes TWO, a pair contributes ONE.
    assert deficit((7, 7, 7)) == 2
    assert deficit((3, 3, 3)) == 1
    assert deficit((7, 7, 8)) == 1
    assert deficit((7, 11, 13)) == 0
    emit(local_deficit_histogram=dict(histogram))


def actual_polynomial_checks():
    rng = random.Random(28012)
    for p in (17, 97) + PRIMES:
        n = 16 if p == 17 else 32
        z = root(p, n)
        D = n // 2 - 1
        for omitted in range(4):
            for a in (2, D // 2, D - 1):
                A = loc(range(a), z, p)
                # Three distinct messages agree on A; the fourth is independent.
                triple = ([0], A, mul(A, [0, 1], p))
                outsider = [1] + [rng.randrange(p) for _ in range(D)]
                polys = []
                it = iter(triple)
                for j in range(4):
                    polys.append(outsider if j == omitted else next(it))
                difference = [add(polys[j], scale(polys[0], -1, p), p) for j in range(1, 4)]
                for step in (1, 3, n - 1):
                    zz = pow(z, step, p)
                    W = cas(difference, zz, p)
                    assert W != [0]
                    assert W[:3] == [0, 0, 0]
                    assert len(W) - 1 <= 3 * D - 3
                    values = [[ev(f, pow(z, i, p), p) for f in polys] for i in range(n)]
                    masks = []
                    for vals in values:
                        freq = Counter(vals)
                        y = max(freq, key=lambda v: (freq[v], -v))
                        masks.append(sum(1 << j for j, v in enumerate(vals) if v == y))
                    total = 0
                    for i in range(n):
                        x = pow(z, i, p)
                        d = deficit(tuple(masks[(i + r * step) % n] for r in range(3)))
                        assert multiplicity(W, x, p) >= d
                        rows = [
                            [ev(f, x * pow(zz, r, p) % p, p) for f in difference] for r in range(3)
                        ]
                        assert det(rows) % p == ev(W, x, p)
                        total += d
                        COUNTS["actual_site_multiplicities"] += 1
                    assert total <= 3 * D - 6
                    COUNTS["actual_rotated_quartets"] += 1
    # A low-order rotation cannot replace the order>D hypothesis.
    assert cas(([1], [0, 0, 1], [0, 0, 0, 0, 1]), -1 % 97, 97) == [0]
    COUNTS["rotation_order_negative_control"] += 1


def support_word(b, a, n):
    masks = [mask for mask in PAIRS for _ in range(b)]
    masks += [mask for mask in TRIPLES for _ in range(a)]
    assert len(masks) <= n
    return masks + [0] * (n - len(masks))


def rank_support(masks, D, z, p, reverse=False):
    from flint import fmpz_mod_ctx, fmpz_mod_mat

    rows = []
    for i, mask in enumerate(masks):
        labels = [j for j in range(4) if mask >> j & 1]
        if not labels:
            continue
        x = pow(z, i, p)
        powers = [pow(x, j, p) for j in range(D + 1)]
        for j in labels[1:]:
            row = [0] * (3 * (D + 1))
            for label, sign in ((j, 1), (labels[0], -1)):
                if label:
                    for k, v in enumerate(powers):
                        row[(label - 1) * (D + 1) + k] = sign * v % p
            rows.append(row)
    if reverse:
        rows = [list(reversed(row)) for row in reversed(rows)]
    return fmpz_mod_mat(rows, fmpz_mod_ctx(p)).rank(), len(rows)


def proper_triple_witness(masks, D, z, p, omitted):
    from flint import fmpz_mod_ctx, fmpz_mod_mat

    labels = [j for j in range(4) if j != omitted]
    rows = []
    for i, mask in enumerate(masks):
        present = [j for j in range(3) if mask >> labels[j] & 1]
        if not present:
            continue
        powers = [pow(z, i * k, p) for k in range(D + 1)]
        for j in present[1:]:
            row = [0] * (2 * (D + 1))
            for label, sign in ((j, 1), (present[0], -1)):
                if label:
                    for k, v in enumerate(powers):
                        row[(label - 1) * (D + 1) + k] = sign * v % p
            rows.append(row)
    mat, rank = fmpz_mod_mat(rows, fmpz_mod_ctx(p)).rref()
    assert rank < 2 * (D + 1)
    pivots = [next(j for j in range(2 * (D + 1)) if mat[i, j]) for i in range(rank)]
    free = next(j for j in range(2 * (D + 1)) if j not in pivots)
    vector = [0] * (2 * (D + 1))
    vector[free] = 1
    for i, j in enumerate(pivots):
        vector[j] = -int(mat[i, free]) % p
    # Recheck the original equations, independently of rref's reported rank.
    assert all(sum(a * b for a, b in zip(row, vector)) % p == 0 for row in rows)
    polys = ([0], trim(vector[: D + 1]), trim(vector[D + 1 :]))
    assert len(set(tuple(f) for f in polys)) == 3
    for i, mask in enumerate(masks):
        vals = {ev(polys[j], pow(z, i, p), p) for j in range(3) if mask >> labels[j] & 1}
        assert len(vals) <= 1
    COUNTS["proper_triple_receivers"] += 1
    return 2 * (D + 1) - rank


def finite_support_checks():
    # All rotations satisfy the previous triple edge bounds just by cardinality.
    for n in (256, 512):
        D = n // 2 - 1
        b = (n + 16) // 18
        a = 3 * b - 4
        masks = support_word(b, a, n)
        assert 4 * a > D and 6 * (b - 2) + 8 * (a - 2) > 3 * D - 6
        for tri in TRIPLES:
            core = sum((m & tri) == tri for m in masks)
            assert core == a
            pair_masks = tuple(m for m in PAIRS if m & tri == m)
            for step in range(1, n):
                edge = sum(
                    (masks[i] & tri) in pair_masks
                    and (masks[(i + step) % n] & tri) == (masks[i] & tri)
                    for i in range(n)
                )
                assert edge <= 2 * (D - core) - 2
                COUNTS["old_triple_rotation_checks"] += 1
        weighted = sum(deficit(tuple(masks[(i + r) % n] for r in range(3))) for i in range(n))
        assert weighted >= 6 * (b - 2) + 8 * (a - 2)
        for p in PRIMES:
            z = root(p, n)
            rank, nr = rank_support(masks, D, z, p)
            reverse, _ = rank_support(masks, D, z, p, reverse=True)
            assert rank == reverse == 3 * (D + 1)
            COUNTS["actual_prime_full_rank_matrices"] += 2
            for omitted in range(4):
                nullity = proper_triple_witness(masks, D, z, p, omitted)
                assert nullity >= 2 * (D + 1) - (3 * b + 5 * a)
            emit(
                n=n,
                p=p,
                rows=nr,
                columns=3 * (D + 1),
                rank=rank,
                weighted=weighted,
                bound=3 * D - 6,
            )
    # A one-dimensional affine family has no almost-full locus above D.
    p = 97
    z = root(p, 32)
    D = 7
    f = [scale(loc(range(D), z, p), j, p) for j in range(4)]
    almost = sum(max(Counter(ev(g, pow(z, i, p), p) for g in f).values()) >= 3 for i in range(32))
    assert almost == D
    COUNTS["almost_full_strict_boundary"] += 1


def production():
    for b in range(18, 101):
        for h in range(9):
            a = 3 * b - 4
            n = 18 * b - 16 + 2 * h
            D = 9 * b - 9 + h
            assert n == 2 * (D + 1)
            assert 6 * b + 4 * a <= n and 3 * (a + b) > D
            assert 4 * a > D and 2 * b + 3 * a > D
            assert 3 * b + 5 * a <= 2 * D - 2
            assert 6 * (b - 2) + 8 * (a - 2) > 3 * D - 6
            assert 2 * (D + 1) - (3 * b + 5 * a) == 4 + 2 * h
            COUNTS["uniform_parameter_controls"] += 1
    n = 2**30
    D = n // 2 - 1
    b = (n + 16) // 18
    a = 3 * b - 4
    t = 3 * (a + b)
    assert (b, a, t, n - t) == (59652324, 178956968, 715827876, 357913948)
    assert 6 * b + 4 * a == n - 8
    assert b + 2 * a <= D
    assert 3 * (b + a) <= 2 * (D - a) - 2
    assert 4 * a > D
    assert 2 * b + 3 * a > D
    assert 2 * (D + 1) - (3 * b + 5 * a) == 12
    low = 6 * (b - 2) + 8 * (a - 2)
    assert low - (3 * D - 6) == 178956933
    # Independent coefficient-cap calculation using the largest three distinct degrees.
    degree_cap = sum(range(D - 2, D + 1))
    origin_order = sum(range(3))
    assert degree_cap - origin_order == 3 * D - 6
    emit(
        production=dict(
            n=n,
            D=D,
            pair_block=b,
            triple_block=a,
            hits=t,
            errors=n - t,
            weighted_lower=low,
            allowed=degree_cap - origin_order,
            excess=low - (degree_cap - origin_order),
        ),
        scope="forbidden marked quartet; no unrestricted list or MCA cutoff change",
    )


if __name__ == "__main__":
    local_certificates()
    actual_polynomial_checks()
    finite_support_checks()
    production()
    emit(status="PASS", checks=dict(COUNTS))
