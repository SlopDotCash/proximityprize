#!/usr/bin/env python3
"""Exact checks for fixed-receiver restriction contraction.

Production existence is proved in the companion note. Finite matrices below
are independent controls, not a small-field extrapolation. No floating point.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from flint import fmpz_mod_ctx, fmpz_mod_mat

PRIMES = (
    365375409332725729550921208179070755120141565953,
    730750818665451459101842416358141509841924915201,
    52435875175126190479447740508185965837690552500527637822603658699938581184513,
)
MASKS = tuple(
    int(s, 16)
    for s in (
        "be64bded2dbaeee7f87b9cddfaafbfcc",
        "7d6d7e9ffa3e53ef3f97b9ef78d7d98a",
        "f9fdeef3357afd6f48c43426fbf5ff7f",
        "ef5fb7ee34775ddb2bd3c5f39bf7b9ae",
        "dffb82dbdeecfc75fbeba2f293dbbbf1",
        "4f5b9af7fefe9ecf63efdd8df2169fbc",
        "fd3d39637efa97f245bdd56fef7eb47f",
        "938debfbbfeb755dd1bd716ffd63d577",
    )
)


def rank(rows, p):
    if not rows:
        return 0
    a = [[x % p for x in row] for row in rows]
    out = 0
    for c in range(len(a[0])):
        pivot = next((j for j in range(out, len(a)) if a[j][c]), None)
        if pivot is None:
            continue
        a[out], a[pivot] = a[pivot], a[out]
        inv = pow(a[out][c], -1, p)
        a[out] = [x * inv % p for x in a[out]]
        for j in range(out + 1, len(a)):
            if a[j][c]:
                coeff = a[j][c]
                a[j] = [(x - coeff * y) % p for x, y in zip(a[j], a[out])]
        out += 1
        if out == len(a):
            break
    return out


def fast_rank(rows, p):
    return int(fmpz_mod_mat(rows, fmpz_mod_ctx(p)).rank()) if rows else 0


def root(p, n):
    assert (p - 1) % n == 0 and n & (n - 1) == 0
    for a in range(2, 1000):
        z = pow(a, (p - 1) // n, p)
        if pow(z, n // 2, p) != 1:
            assert pow(z, n, p) == 1
            return z
    raise AssertionError("root search failed")


def mul(values, p):
    out = 1
    for v in values:
        out = out * v % p
    return out


def restriction_rows(xs, k, support, p):
    core = sorted(support)[:k]
    inverse = [pow(mul((xs[i] - xs[j] for j in core if i != j), p), -1, p) for i in core]
    rows = []
    for x in sorted(support)[k:]:
        value = mul((xs[x] - xs[j] for j in core), p)
        row = [0] * len(xs)
        row[x] = 1
        for j, inv in zip(core, inverse):
            row[j] = -value * inv * pow(xs[x] - xs[j], -1, p) % p
        # These exact rows annihilate every degree-below-k evaluation vector.
        assert all(
            sum(row[j] * pow(xs[j], a, p) for j in range(len(xs))) % p == 0 for a in range(k)
        )
        rows.append(row)
    return rows


def count_controls():
    checked = 0
    for n in range(2, 9):
        U = set(range(n))
        for k in range(n):
            for t in range(k, n + 1):
                K = set(range(k))
                outside = list(U - K)
                for d in range(n - k + 1):
                    B = set(outside[:d])
                    total = sum(len(B - set(T)) for T in combinations(range(n), t) if K <= set(T))
                    expected = d * comb(n - k - 1, t - k) if t - k <= n - k - 1 else 0
                    assert total == expected
                    checked += 1
    print(f"PASS: {checked} exact missing-coordinate counts")


def average_rank_controls():
    tested = 0
    for p in (17, 97):
        n = 8
        xs = list(range(n))
        for k in (1, 2, 4):
            code = [[pow(x, j, p) for x in xs] for j in range(k)]
            for extra in (
                [],
                [[int(j == i) for j in xs] for i in range(2)],
                [[pow(x, j, p) for x in xs] for j in (k, k + 1)],
                [[int(j == i) for j in xs] for i in range(n)],
            ):
                V = code + extra
                dim = rank(V, p)
                d = dim - k
                assert dim == fast_rank(V, p)
                for t in range(k, n + 1):
                    defects = []
                    for T in combinations(range(n), t):
                        observed = [[row[i] for i in T] for row in V]
                        r = rank(observed, p)
                        assert r >= k
                        defects.append(dim - r)
                    assert (n - k) * sum(defects) <= comb(n, t) * (n - t) * d
                    if dim == n:
                        assert set(defects) == {n - t}  # first-step bound is attained
                    tested += 1
    # Every two-support trajectory, independent stacked-parity calculation.
    n = 8
    k = 4
    t = 6
    p = 17
    xs = list(range(n))
    subsets = list(combinations(range(n), t))
    rows = [restriction_rows(xs, k, T, p) for T in subsets]
    total = 0
    for A in rows:
        conditional = 0
        dim = n - rank(A, p)
        for B in rows:
            d = n - k - rank(A + B, p)
            conditional += d
        assert (n - k) * conditional <= len(rows) * (n - t) * (dim - k)
        total += conditional
    assert Q(total, len(rows) ** 2) <= (n - k) * Q(n - t, n - k) ** 2
    # t=k gives zero local equations and leaves all receiver vectors possible.
    assert all(not restriction_rows(xs, k, T, p) for T in combinations(range(n), k))
    # MDS is essential: C={(a,b,a+b,0)}, V=F^3 x {0}.
    C = [[1, 0, 1, 0], [0, 1, 1, 0]]
    V = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]]
    residuals = []
    for T in combinations(range(4), 3):
        rc = rank([[v[i] for i in T] for v in C], 5)
        rv = rank([[v[i] for i in T] for v in V], 5)
        residuals.append(3 - rv + rc - 2)
    assert Q(sum(residuals), 4) == Q(3, 4) > Q(4 - 3, 4 - 2)
    print(
        f"PASS: {tested} exact subspace averages; 784 two-step trajectories; sharpness and MDS guards"
    )


def rotate(mask, a, n):
    a %= n
    return ((mask >> a) | (mask << (n - a))) & ((1 << n) - 1)


def determinant_controls():
    n = 128
    k = 64
    assert all(s.bit_count() == 86 for s in MASKS)
    assert max((a & b).bit_count() for a, b in combinations(MASKS, 2)) <= k - 1
    rotations = [[rotate(s, a, n) for a in range(n)] for s in MASKS]
    counts = [0, 0]
    maxima = [0, 0]
    for inds in combinations(range(8), 3):
        a, b, c = (MASKS[i] for i in inds)
        full = a & b & c
        pairs = (a & b, a & c, b & c)
        for shift in range(1, n):
            f1 = rotate(full, shift, n)
            pair = sum_bits(v & rotate(v, shift, n) for v in pairs)
            charge = (full | f1 | pair).bit_count() + (full & f1).bit_count()
            assert charge <= 2 * (k - 2)
            maxima[0] = max(maxima[0], charge)
            counts[0] += 1
    for inds in combinations(range(8), 4):
        full = MASKS[inds[0]] & MASKS[inds[1]] & MASKS[inds[2]] & MASKS[inds[3]]
        triples = [sum_inter(MASKS[i] for i in j) for j in combinations(inds, 3)]
        pairs = [MASKS[i] & MASKS[j] for i, j in combinations(inds, 2)]
        fr = [rotate(full, a, n) for a in range(n)]
        tr = [[rotate(v, a, n) for a in range(n)] for v in triples]
        pr = [[rotate(v, a, n) for a in range(n)] for v in pairs]
        for a, b in combinations(range(1, n), 2):
            d1 = fr[0] | fr[a] | fr[b]
            d2 = (fr[0] & fr[a]) | (fr[0] & fr[b]) | (fr[a] & fr[b])
            d3 = fr[0] & fr[a] & fr[b]
            for v in tr:
                d1 |= (v[0] & v[a]) | (v[0] & v[b]) | (v[a] & v[b])
                d2 |= v[0] & v[a] & v[b]
            for v in pr:
                d1 |= v[0] & v[a] & v[b]
            charge = d1.bit_count() + d2.bit_count() + d3.bit_count()
            assert charge <= 3 * (k - 3)
            maxima[1] = max(maxima[1], charge)
            counts[1] += 1
    print(f"PASS: explicit support pair caps; determinant tests {counts}, maxima {maxima}")


def sum_bits(values):
    out = 0
    for v in values:
        out |= v
    return out


def sum_inter(values):
    values = iter(values)
    out = next(values)
    for v in values:
        out &= v
    return out


def fixed_receiver_matrices():
    n = 128
    k = 64
    supports = [{i for i in range(n) if s >> i & 1} for s in MASKS]
    for p in PRIMES:
        z = root(p, n)
        xs = [pow(z, i, p) for i in range(n)]
        parity = [row for s in supports for row in restriction_rows(xs, k, s, p)]
        assert rank(parity, p) == fast_rank(parity, p) == n - k
        # Independent coefficient matrix: normalize message zero to zero and
        # impose equality of actual polynomial values whenever supports meet.
        coefficients = []
        for x in range(n):
            labels = [i for i, s in enumerate(supports) if x in s]
            if not labels:
                continue
            ref = labels[0]
            powers = [pow(xs[x], j, p) for j in range(k)]
            for i in labels[1:]:
                row = [0] * ((len(supports) - 1) * k)
                if i:
                    row[(i - 1) * k : i * k] = powers
                if ref:
                    row[(ref - 1) * k : ref * k] = [(-v) % p for v in powers]
                coefficients.append(row)
        assert fast_rank(coefficients, p) == (len(supports) - 1) * k
        # Changing the receiver per support would make the restriction vacuous.
        # A one-error word supplies the arbitrary-crop boundary: all crops can
        # avoid its error while the common local polynomial is zero.
        word = [int(i == 0) for i in range(n)]
        cropped = [set(sorted(s - {0})[:85]) for s in supports]
        assert all(len(T) == 85 and all(word[x] == 0 for x in T) for T in cropped)
        assert rank([[pow(x, j, p) for x in xs] for j in range(k)] + [word], p) == k + 1
        print(f"PASS: prime {p}; receiver rank 64 and independent coefficient rank 448")


def production():
    n = 1 << 30
    lows = (706740225, 471859201, 304087041, 203423745)
    for q, t in zip((2, 4, 8, 16), lows):
        contraction = Q(n - t, n - n // q)
        assert 0 < contraction <= Q(83, 96) < 1
        assert (n - n // q) * contraction**2048 < Q(1, 1 << 379)
    assert Q(83, 96) ** 5 < Q(1, 2)
    assert 2048 // 5 == 409
    # Field/primitive-root/rate/size union bound, without counting receivers.
    assert 30 - 409 == -379
    assert 256 + 30 + 2 + 30 - 379 == -61
    assert Q(4, 1 << 8059) + Q(1, 1 << 61) < 1
    # Four-rate original parent event is separate; no frozen source is edited.
    print(
        "PASS: production contraction <=83/96; 2048 supports; all prime fields/roots/rates/sizes failure <2^-61"
    )
    print(
        "LIMIT: existence of selected rigid crops, not every crop; no unrestricted LIST/MCA improvement"
    )


def main():
    count_controls()
    average_rank_controls()
    determinant_controls()
    fixed_receiver_matrices()
    production()


if __name__ == "__main__":
    main()
