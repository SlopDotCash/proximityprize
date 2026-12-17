#!/usr/bin/env python3
"""Exact regression checks for pp26-fiberrank.md; standard library only.

Finite computations are evidence, separate from the general Lean theorems.
No floating point, random sampling, external verifier, or native Lean evaluation.
"""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run the verifier without -O or -OO to keep its checks enabled.")

from itertools import combinations, product
from math import comb, factorial

BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = 154095187621958656428822154526901524485
N, D, A0, AMIN = 2**30, 2**29 - 1, 549453955, 548055722


def rref(rows, p, width=None):
    rows = [list(x) for x in rows]
    width = len(rows[0]) if rows else (width or 0)
    rows = [[x % p for x in row] for row in rows]
    assert all(len(row) == width for row in rows)
    pivots = []
    for col in range(width):
        at = next((j for j in range(len(pivots), len(rows)) if rows[j][col]), None)
        if at is None:
            continue
        row = len(pivots)
        rows[row], rows[at] = rows[at], rows[row]
        inv = pow(rows[row][col], -1, p)
        rows[row] = [(x * inv) % p for x in rows[row]]
        for j in range(len(rows)):
            if j != row and rows[j][col]:
                c = rows[j][col]
                rows[j] = [(x - c * y) % p for x, y in zip(rows[j], rows[row])]
        pivots.append(col)
    return tuple(tuple(row) for row in rows[: len(pivots)]), tuple(pivots)


def rank(rows, p, width=None):
    return len(rref(rows, p, width)[0])


def nullspace(rows, p, width):
    rr, pivots = rref(rows, p, width)
    out = []
    for free in range(width):
        if free in pivots:
            continue
        v = [0] * width
        v[free] = 1
        for row, pivot in zip(rr, pivots):
            v[pivot] = -row[free] % p
        assert all(sum(x * y for x, y in zip(row, v)) % p == 0 for row in rows)
        out.append(v)
    return out


def trim(a, p):
    a = [x % p for x in a]
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)


def add(a, b, p):
    return trim(
        [
            (a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
            for i in range(max(len(a), len(b)))
        ],
        p,
    )


def scale(a, c, p):
    return trim([c * x for x in a], p)


def mul(a, b, p):
    if not a or not b:
        return ()
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return trim(out, p)


def power(a, n, p):
    out = (1,)
    for _ in range(n):
        out = mul(out, a, p)
    return out


def evaluate(a, x, p):
    y = 0
    for c in reversed(a):
        y = (y * x + c) % p
    return y


def lincomb(vs, cs, p):
    out = ()
    for v, c in zip(vs, cs):
        out = add(out, scale(v, c, p), p)
    return out


def poly_rank(vs, p):
    width = max(map(len, vs), default=0)
    return rank([list(v) + [0] * (width - len(v)) for v in vs], p, width)


def remainder(a, b, p):
    assert b
    while a and len(a) >= len(b):
        shift = len(a) - len(b)
        c = a[-1] * pow(b[-1], -1, p) % p
        a = add(a, (0,) * shift + scale(b, -c, p), p)
    return a


def coprime(a, b, p):
    while b:
        a, b = b, remainder(a, b, p)
    return len(a) == 1


def common_zero_census():
    counts = [0, 0, 0]
    for p, n in [(2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (5, 3)]:
        vectors = list(product(range(p), repeat=n))
        spaces = {rref([u, v], p)[0] for u in vectors for v in vectors}
        for basis in spaces:
            counts[0] += 1
            members = [
                tuple(sum(c * row[i] for c, row in zip(cs, basis)) % p for i in range(n))
                for cs in product(range(p), repeat=len(basis))
            ]
            g = n // 2 + 1
            qualified = [
                (v, {i for i, a in enumerate(v) if not a})
                for v in members
                if sum(a == 0 for a in v) >= g
            ]
            common = set(range(n))
            overlaps = set()
            for _, zeros in qualified:
                common &= zeros
                overlaps |= zeros
                for s in combinations(sorted(zeros), g):
                    counts[1] += 1
                    for w, wz in qualified:
                        for t in combinations(sorted(wz), g):
                            assert set(s) & set(t)
                            assert (zeros & wz) & (set(s) | set(t))
                            counts[2] += 1
            assert common & overlaps
    # Strict inequality is essential, even with a nowhere-zero anchor.
    v, w = (0, 0, 1, 1), (1, 1, 0, 0)
    assert rank([v, w, (1, 1, 1, 1)], 3) == 2
    assert sum(x == 0 for x in v) == sum(x == 0 for x in w) == 2
    assert not {i for i in range(4) if v[i] == w[i] == 0}
    # Rank three is insufficient on three sites, even with > half zeros per member.
    eye = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    assert rank(eye, 3) == 3
    assert all(sum(x == 0 for x in v) == 2 for v in eye)
    assert not {i for i in range(3) if all(v[i] == 0 for v in eye)}
    # Killing a locator plane does not necessarily remove its error line.
    errors = [(1, 1, 0), (0, 1, 1)]
    locators = [(0, 0, 0), (0, 0, 0)]
    chosen = 0
    assert all(sum(x != 0 for x in u) == 2 for u in errors)
    assert all(v[chosen] == 0 for v in locators)
    assert errors[0][chosen] != 0 and errors[1][chosen] == 0
    return counts


def chain_and_fibres(vs, a, b, p, points):
    assert a and b and coprime(a, b, p)
    assert poly_rank(vs, p) == len(vs)
    assert poly_rank([a, b], p) == 2
    m, e = len(vs), max(len(v) - 1 for v in vs)
    av, bv = [mul(a, v, p) for v in vs], [mul(b, v, p) for v in vs]
    growth = poly_rank(av + bv, p) - m
    height = max(len(a), len(b)) - 1
    assert growth >= 1
    by_fibre = {}
    for x in points:
        aa, bb = evaluate(a, x, p), evaluate(b, x, p)
        assert aa or bb
        key = aa * pow(bb, -1, p) % p if bb else None
        by_fibre.setdefault(key, []).append(x)
    for points_on_fibre in by_fibre.values():
        assert rank([[evaluate(v, x, p) for x in points_on_fibre] for v in vs], p) <= growth
    checks = 0
    for ell in range(1, min(4, m) + 1):
        height_rows = e + height + 1
        rows = [[0] * (m * (ell + 1)) for _ in range(ell * height_rows)]
        for stage in range(ell):
            for j in range(m):
                for k, val in enumerate(av[j]):
                    rows[stage * height_rows + k][stage * m + j] = val
                for k, val in enumerate(bv[j]):
                    rows[stage * height_rows + k][(stage + 1) * m + j] = -val % p
        ns = nullspace(rows, p, m * (ell + 1))
        assert len(ns) >= m - growth * ell
        for sol in ns:
            chain = [lincomb(vs, sol[m * j : m * (j + 1)], p) for j in range(ell + 1)]
            assert all(chain)
            assert all(mul(a, u, p) == mul(b, v, p) for u, v in zip(chain, chain[1:]))
            assert mul(power(a, ell, p), chain[0], p) == mul(power(b, ell, p), chain[-1], p)
            assert ell * height <= max(len(chain[0]), len(chain[-1])) - 1 <= e
        checks += 1
    return len(by_fibre), checks, growth


def polynomial_checks():
    totals = [0, 0, 0, 0]
    for p in [2, 3, 5, 101, 1009, BLS]:
        points = range(min(p, 17))
        for degs in combinations(range(6), 3):
            vs = [(0,) * d + (1,) for d in degs]
            for raw_a, raw_b in [
                ((0, 0, 1), (1,)),
                ((1, 1, 1), (1, 1)),
                ((1,), (0, 0, 1)),
                ((1, 0, 0, 1), (1, 1)),
            ]:
                a, b = trim(raw_a, p), trim(raw_b, p)
                if not coprime(a, b, p):
                    continue
                fibres, chains, growth = chain_and_fibres(vs, a, b, p, points)
                totals[0] += 1
                totals[1] += fibres
                totals[2] += chains
                totals[3] += growth <= 2
        # Two independent chains in a genuine height-h pencil, in both charts.
        for h in range(2, min(p - 1, 6)):
            a, b = (1,), (-h % p, 1)
            for x in range(h):
                a = mul(a, (-x % p, 1), p)
            seed = (1,)
            for x in range(h // 2 + 1):
                seed = mul(seed, (-x % p, 1), p)
            # If h=2 the proposed seed has degree h and can cause dependence.
            seeds = [(1,), (0, 1)] if len(seed) > h else [(1,), seed]
            ell = 3
            vs = [
                mul(seed, mul(power(a, j, p), power(b, ell - 1 - j, p), p), p)
                for seed in seeds
                for j in range(ell)
            ]
            if poly_rank(vs, p) != len(vs):
                continue
            for aa, bb in [(a, b), (b, a)]:
                fibres, chains, growth = chain_and_fibres(vs, aa, bb, p, points)
                assert growth == 2
                totals[0] += 1
                totals[1] += fibres
                totals[2] += chains
                totals[3] += 1
    return totals


def numerical_checks():
    assert B == BLS // 2**128
    assert AMIN == D + D // 48 + 1
    assert A0 - D == 12583044 and N - A0 == 524287869
    assert A0 // (A0 - D) == 43
    assert AMIN // (AMIN - D) == 48
    assert (AMIN - 1) // (AMIN - 1 - D) == 49
    margins, allowances = [], []
    for r in range(134):
        if not 57 <= r <= 76:
            assert comb(133, r) < B
            continue
        assert comb(133, r) > B
        m = 134 - r
        ell = (m - 1) // 2
        binomial = comb(135, r)
        assert binomial == factorial(135) // (factorial(r) * factorial(135 - r))
        assert binomial < B * (r + 1 - 48)
        margins.append((B * (r + 1 - 48) - binomial, r))
        allowances.append((r + 1 - (binomial // B + 1), r))
        for a in [AMIN, A0, N]:
            g, e = a - D, N - a
            assert a // g <= 48
            assert e < ell * (2 * g)
            assert e < ell * a
        # These two linear expressions are increasing in A, proving the
        # entire interval between the tested endpoints by exact coefficients.
        assert 48 > 0 and 48 * AMIN - 49 * D > 0
        assert 2 * ell + 1 > 0 and (2 * ell + 1) * AMIN - 2 * ell * D - N > 0
    assert min(x for x, _ in allowances) == 48
    # 49 is too large for the uniform certificate: retain this negative control.
    assert comb(135, 66) >= B * (67 - 49)
    return min(margins), min(allowances)


def main():
    spaces, overlaps, pairs = common_zero_census()
    polynomial, fibres, chains, low_growth = polynomial_checks()
    margin, allowance = numerical_checks()
    print(
        f"rank-two census: {spaces} spaces; {overlaps} prescribed overlaps; {pairs} overlap pairs"
    )
    print(
        f"polynomial checks: {polynomial} spaces/pencils; {fibres} fibres; {chains} chain systems"
    )
    print(f"low-growth cases: {low_growth}; characteristics 2,3,5,101,1009,BLS")
    print(f"minimum 48-fibre margin: {margin[0]} at r={margin[1]}")
    print(f"largest uniform allowance: {allowance[0]}; agreement threshold: {AMIN}")
    print(
        "PASS: exact arithmetic; strict-fibre-size, rank-three and 49-fibre negative controls retained"
    )


if __name__ == "__main__":
    main()
