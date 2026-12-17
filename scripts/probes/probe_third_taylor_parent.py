#!/usr/bin/env python3
"""Exact replay of the third-order common-parent bound.

Run with python3 -B scripts/probes/probe_third_taylor_parent.py.
Polynomial arithmetic and matching are implemented here over the integers.
python-flint independently eliminates matrices over QQ and selected prime fields.
Lean proves the field-uniform upper bound; these eliminations are evidence only.
"""

from functools import lru_cache
from math import factorial
from flint import fmpq_mat, nmod_mat

ZERO = (0, 0, 0, 0)
# T = u^2 z + u^2 w - 2uvw - uv^2 + v^3.
CUBIC = {(2, 0, 0, 1): 1, (2, 0, 1, 0): 1, (1, 1, 1, 0): -2, (1, 2, 0, 0): -1, (0, 3, 0, 0): 1}
DIFFERENCE = {(1, 0, 0, 0): 1, (0, 1, 0, 0): -1}
VARIABLES = (
    {(1, 0, 0, 0): 1, (0, 1, 0, 0): -1, (0, 0, 1, 0): 1, (0, 0, 0, 1): -1},
    {(1, 0, 0, 0): 1},
    {(0, 1, 0, 0): 1},
    {(0, 0, 1, 0): 1},
)


def multiply(p, q):
    out = {}
    for a, x in p.items():
        for b, y in q.items():
            e = tuple(i + j for i, j in zip(a, b))
            out[e] = out.get(e, 0) + x * y
    return {e: c for e, c in out.items() if c}


def power(p, k):
    out = {ZERO: 1}
    for _ in range(k):
        out = multiply(out, p)
    return out


def weight(e):
    return sum(i * x for i, x in enumerate(e))


@lru_cache(None)
def exponents(t):
    return tuple(
        (t - i - j - k, i, j, k)
        for k in range(t + 1)
        for j in range(t - k + 1)
        for i in range(t - k - j + 1)
    )


def substitute(p):
    out = {}
    for e, c in p.items():
        term = {ZERO: c}
        for variable, k in zip(VARIABLES, e):
            term = multiply(term, power(variable, k))
        for f, a in term.items():
            out[f] = out.get(f, 0) + a
    return {e: c for e, c in out.items() if c}


@lru_cache(None)
def column(e):
    """Independent multinomial formula, not repeated polynomial substitution."""
    a, b, c, d = e
    return {
        (r[0] + b, r[1] + c, r[2] + d, r[3]): factorial(a)
        // (factorial(r[0]) * factorial(r[1]) * factorial(r[2]) * factorial(r[3]))
        * (-1) ** (r[1] + r[3])
        for r in exponents(a)
    }


def band(t, lo, w, cap):
    return tuple(e for e in exponents(t) if lo <= weight(e) <= w and e[2] + e[3] <= cap)


def below(t, c):
    return sum(weight(e) < c for e in exponents(t))


def parent_data(t, lo, w, cap, k, c, h=0):
    degree = 3 * k + h
    assert degree <= t and degree <= w and k <= cap
    source = band(t, lo, w, cap)
    residual = band(t - degree, max(0, lo - 2 * k), w - degree, cap - k)
    p = multiply(power(CUBIC, k), power(DIFFERENCE, h))
    assert all(sum(e) == degree and 2 * k <= weight(e) <= degree and e[2] + e[3] <= k for e in p)
    image = substitute(p)
    assert image and min(map(weight, image)) == degree
    # Actual expanded supports, including cancellation, independently check the envelope.
    source_set = set(source)
    assert all(set(multiply(p, {e: 1})) <= source_set for e in residual)
    r = below(t - degree, max(0, c - degree))
    return source, residual, r, len(source) - len(residual) + r


def matrix(t, source, c):
    rows = tuple(e for e in exponents(t) if weight(e) < c)
    return rows, [[column(e).get(r, 0) for e in source] for r in rows]


def full_matching(a):
    """Produce and independently validate a distinct nonzero row per column."""
    edges = [[r for r, row in enumerate(a) if row[c]] for c in range(len(a[0]))]
    owner = {}

    def augment(c, seen):
        for r in edges[c]:
            if r in seen:
                continue
            seen.add(r)
            if r not in owner or augment(owner[r], seen):
                owner[r] = c
                return True
        return False

    assert all(augment(c, set()) for c in range(len(edges)))
    witness = {c: r for r, c in owner.items()}
    assert set(witness) == set(range(len(edges)))
    assert len(set(witness.values())) == len(edges)
    assert all(a[r][c] != 0 for c, r in witness.items())
    return len(witness)


def boundaries():
    cases = 0
    for t in range(7):
        for w in range(8):
            for cap in range(3):
                for k in range(min(t // 3, w // 3, cap) + 1):
                    for lo in {0, w, w + 1}:
                        for c in {0, 1, 3 * k, 3 * k + 1}:
                            source, _, _, bound = parent_data(t, lo, w, cap, k, c)
                            _, a = matrix(t, source, c)
                            actual = fmpq_mat(a).rank() if source and a else 0
                            assert actual <= bound
                            cases += 1
    # Each natural-subtraction guard is separately necessary for this residual rule.
    for t, w, cap in [(2, 3, 1), (3, 2, 1), (3, 3, 0)]:
        residual = band(max(0, t - 3), 0, max(0, w - 3), max(0, cap - 1))
        assert ZERO in residual
        assert not set(CUBIC) <= set(band(t, 0, w, cap))
    for t in range(5):
        for e in exponents(t):
            assert substitute({e: 1}) == column(e)
    # The difference factor leaves the joint high-jet cap unchanged.
    for t in range(8):
        for h in range(1, 4):
            for k in range(3):
                if 3 * k + h > t:
                    continue
                for lo in (0, t, t + 1):
                    for c in (0, t, t + 2):
                        source, _, _, bound = parent_data(t, lo, t + 1, k + 1, k, c, h)
                        _, a = matrix(t, source, c)
                        assert (fmpq_mat(a).rank() if source and a else 0) <= bound
                        cases += 1
    return cases


def main():
    count = boundaries()
    source, residual, r, bound = parent_data(16, 10, 18, 5, 2, 16)
    rows, a = matrix(16, source, 16)
    assert (len(source), len(residual), r, bound, len(rows)) == (168, 61, 53, 160, 174)
    assert full_matching(a) == 168
    mixed_source, mixed_residual, mixed_rows, mixed_bound = parent_data(16, 10, 18, 5, 2, 16, 1)
    assert mixed_source == source
    assert (len(mixed_residual), mixed_rows, mixed_bound) == (51, 41, 158)
    # Forward and reversed row/column elimination are exact and independent of the bound.
    rank = fmpq_mat(a).rank()
    assert rank == fmpq_mat([row[::-1] for row in a[::-1]]).rank() == 156
    primes = (2, 3, 5, 7, 101, 2**61 - 1)
    for p in primes:
        assert nmod_mat(a, p).rank() == 156
    # The containing unrestricted band still has rank 173 over QQ.
    unrestricted = tuple(e for e in exponents(16) if 10 <= weight(e) <= 18)
    assert fmpq_mat(matrix(16, unrestricted, 16)[1]).rank() == 173
    print(f"PASS: {count} boundary certificates; independent multinomial/substitution agreement")
    print("PASS: 168 columns, 174 rows, matching 168; universal cubic bound 160, mixed bound 158")
    print(f"PASS: exact QQ rank 156 (both orders); ranks 156 at primes {primes}")
    print("Unrestricted QQ rank 173; no endpoint or field-uniform equality claimed.")


if __name__ == "__main__":
    main()
