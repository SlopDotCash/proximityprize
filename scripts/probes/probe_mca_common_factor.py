#!/usr/bin/env python3
"""Exact polynomial checks of the common-factor obstruction.

No third-party libraries. Polynomial identities are checked over Z, then
linearization ranks over two finite fields. Large-n certificates use only
integer degree/contact formulas, not arrays of length 2^30.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

if not __debug__:
    raise SystemExit("Run with assertions enabled")
from math import comb

BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513


def trim(f):
    while f and f[-1] == 0:
        f.pop()
    return f


def add(*fs):
    out = [0] * max((len(f) for f in fs), default=0)
    for f in fs:
        for i, x in enumerate(f):
            out[i] += x
    return trim(out)


def scale(c, f):
    return trim([c * x for x in f])


def mul(f, g):
    out = [0] * max(0, len(f) + len(g) - 1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            out[i + j] += x * y
    return trim(out)


def diff(f):
    return trim([i * f[i] for i in range(1, len(f))])


def shift(f, x):
    return trim(
        [
            sum(f[i] * comb(i, j) * x ** (i - j) for i in range(j, len(f)))
            for j in range(len(f))
        ]
    )


def val(f, x):
    return sum(c * x**i for i, c in enumerate(f))


def rank_mod(rows, p):
    basis = {}
    for row in rows:
        row = [x % p for x in row]
        for j, b in sorted(basis.items()):
            if row[j]:
                v = row[j]
                row = [(x - v * y) % p for x, y in zip(row, b)]
        if any(row):
            j = next(j for j, x in enumerate(row) if x)
            inv = pow(row[j], -1, p)
            basis[j] = [x * inv % p for x in row]
    return len(basis)


checks = []
for n in (8, 16, 24):
    V = [1]
    for x in range(1, n + 1):
        V = mul(V, [-x, 1])
    a = add(scale(2, mul(diff(V), diff(V))), scale(-1, mul(V, diff(diff(V)))))
    b = scale(-2, mul(V, diff(V)))
    s = mul(V, V)

    def L(q):
        return add(mul(a, q), mul(b, diff(q)), mul(s, diff(diff(q))))

    assert not L(V) and not L(mul(V, [0, 1]))
    for k in sorted(set((2, n // 4, n // 2))):
        A = 7 * n // 8
        assert k < A <= n
        q = [0] * k + [1]
        c = L(q)
        assert max(len(a), len(b), len(s)) - 1 + k - 1 == 2 * n + k - 1
        assert len(c) - 1 <= 2 * n + k - 2
        assert 2 * n + k - 1 < 3 * A
        for x in range(1, n + 1):
            aa, bb, ss, cc = [shift(f, x) for f in (a, b, s, c)]
            # Twice each V, B, E, Z coefficient after the contact substitution.
            coeffs = [
                scale(2, add(mul(aa, [0, 1]), bb)),
                add(scale(-1, mul(aa, [0, 0, 1])), scale(2, ss)),
                scale(2, mul(aa, [0, 0, 0, 1])),
                scale(2, add(scale(x**k, aa), scale(-1, cc))),
            ]
            assert all(all(t == 0 for t in f[:3]) for f in coeffs)
            assert val(a, x) == 2 * val(diff(V), x) ** 2 != 0
            assert val(b, x) == val(s, x) == 0
        images = [L([0] * j + [1]) for j in range(k + 1)]
        width = max(map(len, images))
        for p in (65537, BLS):
            rank = rank_mod([f + [0] * (width - len(f)) for f in images], p)
            assert rank == k + 1
        checks.append(dict(n=n, k=k, A=A, degree=2 * n + k - 1))

# Twenty K-linearly independent interpolants, all through the same regular
# irreducible factor. This is a degree/contact counterexample, not a new bound.
production = []
n = 2**30
A = 7 * n // 8
M = 20
for den in (2, 4, 8, 16):
    k = n // den
    degree = 2 * n + k - 1
    gap = 3 * A - degree
    r = ((M - 1) * (k - 1) + 1 + gap - 1) // gap
    m = 3 * r
    largest_degree = r * degree + (M - 1) * (k - 1)
    assert largest_degree < m * A < BLS
    v = 2 * r + M + 2
    assert (k - 1) * v < m * A
    production.append(
        dict(
            denominator=den,
            n=n,
            k=k,
            A=A,
            independent_interpolants=M,
            power=r,
            multiplicity=m,
            common_factor_degree=degree,
            largest_weighted_degree=largest_degree,
            root_multiplicity_budget=m * A,
            strict_slack=m * A - largest_degree,
            scalar_total_cap=v,
            index_cap=2 * r,
            top_cap=r,
        )
    )
print(
    f"PASS: {len(checks)} exact integer contact/degree examples; "
    f"{2 * len(checks)} finite-field full-rank checks."
)
for row in production:
    print(
        f"1/{row['denominator']}: M=20, r={row['power']}, m={row['multiplicity']}, "
        f"strict_slack={row['strict_slack']}, A={row['A']}"
    )
