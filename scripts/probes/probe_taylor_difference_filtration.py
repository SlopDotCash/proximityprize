#!/usr/bin/env python3
"""Exact displacement matrices and sparse Taylor rank checks.

Small checks use independent modular elimination and integer polynomial expansion.
--production replays the frozen cubic profiles using python-flint over 2^61-1.
Small-field examples are diagnostics. Production bounds are checked separately in Lean.
"""

import argparse
from math import comb
from random import Random
from probe_quadratic_taylor_parent import multiply, power, substitute


def coefficients(t, support, lo, hi):
    rows = [(b, e) for e in range(t + 1) for b in range(t - e + 1) if lo <= b + 2 * e < hi]
    return [
        [
            (-1) ** (b - w) * comb(u, e) * comb(u - e, b - w)
            if e <= u and 0 <= b - w <= u - e
            else 0
            for u, v, w in support
        ]
        for b, e in rows
    ]


def kernel(matrix, width, p):
    """Independent reduced elimination; return rank and a complete kernel basis."""
    a = [[x % p for x in row] for row in matrix]
    pivots = []
    for col in range(width):
        found = next((i for i in range(len(pivots), len(a)) if a[i][col]), None)
        if found is None:
            continue
        r = len(pivots)
        a[r], a[found] = a[found], a[r]
        inv = pow(a[r][col], -1, p)
        a[r] = [x * inv % p for x in a[r]]
        for i in range(len(a)):
            if i != r and a[i][col]:
                f = a[i][col]
                a[i] = [(x - f * y) % p for x, y in zip(a[i], a[r])]
        pivots.append(col)
    basis = []
    for col in range(width):
        if col not in pivots:
            x = [0] * width
            x[col] = 1
            for i, j in enumerate(pivots):
                x[j] = -a[i][col] % p
            assert all(sum(y * z for y, z in zip(row, x)) % p == 0 for row in matrix)
            basis.append(x)
    return len(pivots), basis


def difference_coefficients(support, vector, p):
    """Coefficients after u=v+D, indexed by (D exponent, w exponent)."""
    out = {}
    for (u, v, w), c in zip(support, vector):
        if not c:
            continue
        for h in range(u + 1):
            out[h, w] = (out.get((h, w), 0) + c * comb(u, h)) % p
    return {key: value for key, value in out.items() if value}


def small_checks():
    rng = Random(1308)
    # Check the matrix formula against independent dictionary substitution.
    controls = 0
    for t in range(7):
        for u in range(t + 1):
            for v in range(t - u + 1):
                w = t - u - v
                image = substitute({(u, v, w): 1})
                mat = coefficients(t, [(u, v, w)], 0, 2 * t + 1)
                rows = [(b, e) for e in range(t + 1) for b in range(t - e + 1)]
                assert [row[0] for row in mat] == [image.get((t - b - e, b, e), 0) for b, e in rows]
                controls += 1
    tests = vectors = sharp = 0
    for p in (2, 3, 5, 101):
        for t in range(9):
            for e in range(min(t, 4) + 1):
                full = [(t - a - b, a, b) for b in range(e + 1) for a in range(t - b + 1)]
                shapes = [
                    full,
                    [d for d in full if rng.randrange(2)],
                    [d for d in full if d[1] % 3 != 1],
                ]
                for support in shapes:
                    if not support:
                        continue
                    lo = min(a + 2 * b for u, a, b in support)
                    hi = max(a + 2 * b for u, a, b in support)
                    for m in range(2 * t + 3):
                        mat = coefficients(t, support, 0, m)
                        rank, basis = kernel(mat, len(support), p)
                        s = max(m - 2 * e, 0)
                        for x in basis:
                            assert all(h >= s for h, b in difference_coefficients(support, x, p))
                        # Exact low-layer rank splitting, including arbitrary first-jet gaps.
                        cut = max(m - 2 * (hi - lo), 0)
                        retained = [d for d in support if d[2] >= cut]
                        other, _ = kernel(coefficients(t, retained, 0, m), len(retained), p)
                        assert rank == len(support) - len(retained) + other
                        tests += 1
                        vectors += len(basis)
        D = {(1, 0, 0): 1, (0, 1, 0): -1}
        E = dict(D)
        E[0, 0, 1] = 1
        for s in range(10):
            for e in range(7):
                polynomial = multiply(power(D, s), power(E, e))
                image = {d: a % p for d, a in substitute(polynomial).items() if a % p}
                assert min(b + 2 * c for a, b, c in image) == s + 2 * e
                assert max(d[2] for d, a in polynomial.items() if a % p) == e
                expanded = difference_coefficients(list(polynomial), list(polynomial.values()), p)
                assert min(h for h, b in expanded) == s
                assert expanded == {
                    (s + j, e - j): comb(e, j) % p for j in range(e + 1) if comb(e, j) % p
                }
                sharp += 1
    print(
        f"small: {controls} expansion controls; {tests} kernel/rank tests; "
        f"{vectors} kernel vectors; {sharp} sharp parents"
    )


def production():
    from flint import nmod_mat
    from probe_cubic_parent_mca import PROFILES

    prime = 2305843009213693951
    total_blocks = total_vectors = forced = 0
    for profile in PROFILES:
        m, W, fs, cap = (profile[k] for k in ("m", "W", "fs", "cs"))
        rank_sum = vectors = nontrivial = tested = 0
        for t in range(cap[0] + 1):
            for z in range(W + m):
                low, high = max(W - z - t, 0), max(W + m - z - t, 0)
                support = [
                    (t - a - b, a, b)
                    for b, f in enumerate(fs)
                    for a in range(f + 1)
                    if a + b <= t and max(W - z, 0) <= a + 2 * b <= W
                ]
                mat = coefficients(t, support, low, high)
                if not support or not mat:
                    continue
                K, nullity = nmod_mat(mat, prime).nullspace()
                rank_sum += len(support) - nullity
                tested += 1
                e = max(d[2] for d in support)
                s = max(high - 2 * e, 0)
                if s and nullity:
                    data = K.tolist()
                    for j in range(nullity):
                        x = [int(row[j]) for row in data]
                        assert all(h >= s for h, b in difference_coefficients(support, x, prime))
                    nontrivial += nullity
                vectors += nullity
        assert rank_sum == profile["rank"], (profile["rate"], rank_sum, profile["rank"])
        print(
            f"rate 1/{profile['rate']}: rank {rank_sum}; {tested} nonempty blocks; "
            f"{vectors} kernel vectors; {nontrivial} with positive forced difference power"
        )
        total_blocks += tested
        total_vectors += vectors
        forced += nontrivial
    print(
        f"production: {total_blocks} nonempty blocks; {total_vectors} kernel vectors; "
        f"{forced} nontrivial forced-parent checks; no operational cutoff change"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--production", action="store_true")
    args = parser.parse_args()
    small_checks()
    if args.production:
        production()
