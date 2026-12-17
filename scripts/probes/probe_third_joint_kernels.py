#!/usr/bin/env python3
"""Integral kernels for third-order Taylor bands with a joint high-jet cap.

No floating point, numerical rank tolerance, or small-prime extrapolation.
The general upper-bound proof is in third-joint-kernel-basis.md; Lean checks
rank <= 156 for the principal block and the integral certificate interface.
Run: python3 -B scripts/probes/probe_third_joint_kernels.py
"""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import factorial
from pathlib import Path
import re

from flint import fmpq_mat, fmpz_mat, nmod_mat

ZERO = (0, 0, 0, 0)
PARENTS = {
    "d": {(1, 0, 0, 0): 1, (0, 1, 0, 0): -1},
    "e": {(1, 0, 0, 0): 1, (0, 1, 0, 0): -1, (0, 0, 1, 0): 1},
    "f": {(1, 0, 0, 0): -1, (0, 1, 0, 0): 1, (0, 0, 1, 0): -1, (0, 0, 0, 1): 1},
    "P": {(1, 1, 0, 0): 1, (1, 0, 1, 0): 1, (0, 2, 0, 0): -1},
    "Q": {(1, 0, 0, 1): 1, (1, 1, 0, 0): -1, (0, 1, 1, 0): -1, (0, 2, 0, 0): 1},
    "R": {(0, 1, 1, 0): 1, (0, 1, 0, 1): 1, (1, 0, 1, 0): -1, (1, 0, 0, 1): -1, (0, 0, 2, 0): -1},
    "T": {(2, 0, 0, 1): 1, (2, 0, 1, 0): 1, (1, 1, 1, 0): -2, (1, 2, 0, 0): -1, (0, 3, 0, 0): 1},
}
VARIABLES = (
    {(1, 0, 0, 0): 1, (0, 1, 0, 0): -1, (0, 0, 1, 0): 1, (0, 0, 0, 1): -1},
    {(1, 0, 0, 0): 1},
    {(0, 1, 0, 0): 1},
    {(0, 0, 1, 0): 1},
)


def weight(e):
    return e[1] + 2 * e[2] + 3 * e[3]


def key(e):
    return weight(e), e[2], e[3]


def multiply(p, q):
    out = Counter()
    for a, x in p.items():
        for b, y in q.items():
            out[tuple(i + j for i, j in zip(a, b))] += x * y
    return {e: c for e, c in out.items() if c}


def power(p, k):
    out = {ZERO: 1}
    for _ in range(k):
        out = multiply(out, p)
    return out


def substitute(p):
    out = Counter()
    for e, c in p.items():
        term = {ZERO: c}
        for variable, k in zip(VARIABLES, e):
            term = multiply(term, power(variable, k))
        out.update(term)
    return {e: c for e, c in out.items() if c}


@lru_cache(None)
def exponents(t):
    return tuple(
        (t - i - j - k, i, j, k)
        for k in range(t + 1)
        for j in range(t - k + 1)
        for i in range(t - k - j + 1)
    )


def band(t, lo, w, cap):
    return tuple(e for e in exponents(t) if lo <= weight(e) <= w and e[2] + e[3] <= cap)


# Each rule replaces its initial monomial; budgets record maximum increases.
RULES = []
for name, polynomial in PARENTS.items():
    lead = min(polynomial, key=key)
    assert abs(polynomial[lead]) == 1
    out = substitute(polynomial)
    order = min(map(weight, out))
    RULES.append(
        (
            name,
            lead,
            max(map(weight, polynomial)) - weight(lead),
            max(e[2] + e[3] for e in polynomial) - lead[2] - lead[3],
            order - lead[2] - 2 * lead[3],
        )
    )
assert [rule[2:] for rule in RULES] == [
    (1, 0, 1),
    (2, 1, 2),
    (3, 1, 3),
    (1, 1, 2),
    (2, 1, 3),
    (2, 1, 3),
    (1, 1, 3),
]


@lru_cache(None)
def gain(e, slack, spare):
    """Exact finite maximization over products of the seven stated replacements."""
    best = (0, ())
    for name, lead, cost, extra, improvement in RULES:
        if cost <= slack and extra <= spare and all(a >= b for a, b in zip(e, lead)):
            residual = tuple(a - b for a, b in zip(e, lead))
            value, chain = gain(residual, slack - cost, spare - extra)
            if value + improvement > best[0]:
                best = value + improvement, (name,) + chain
    return best


def kernel(e, chain):
    out, residue = {ZERO: 1}, list(e)
    for name in chain:
        lead = min(PARENTS[name], key=key)
        residue = [a - b for a, b in zip(residue, lead)]
        assert min(residue) >= 0
        out = multiply(out, PARENTS[name])
    return multiply(out, {tuple(residue): 1})


def certificate(t, lo, w, cap, c, expand=False):
    source = band(t, lo, w, cap)
    result = []
    for e in source:
        g, chain = gain(e, w - weight(e), cap - e[2] - e[3])
        order = e[2] + 2 * e[3] + g
        if order < c:
            continue
        polynomial = kernel(e, chain)
        assert set(polynomial) <= set(source)
        assert min(polynomial, key=key) == e and abs(polynomial[e]) == 1
        if expand:
            image = substitute(polynomial)
            assert min(map(weight, image)) == order
        result.append((e, polynomial))
    # The ordered pivot minor must be triangular with unit diagonal over Z.
    ordered = sorted(result, key=lambda pair: key(pair[0]))
    for i, (e, _) in enumerate(ordered):
        assert abs(ordered[i][1][e]) == 1
        assert all(polynomial.get(e, 0) == 0 for _, polynomial in ordered[i + 1 :])
    return source, result


@lru_cache(None)
def column(e):
    """Independent multinomial construction of the original Taylor matrix."""
    a, b, c, d = e
    return {
        (r[0] + b, r[1] + c, r[2] + d, r[3]): factorial(a)
        // (factorial(r[0]) * factorial(r[1]) * factorial(r[2]) * factorial(r[3]))
        * (-1) ** (r[1] + r[3])
        for r in exponents(a)
    }


def matrix(t, source, cutoff):
    rows = [e for e in exponents(t) if weight(e) < cutoff]
    return [[column(e).get(r, 0) for e in source] for r in rows]


def rank(a):
    return fmpq_mat(a).rank() if a and a[0] else 0


def common_parent_bound(t, lo, w, cap, c):
    source = len(band(t, lo, w, cap))
    best = min(source, sum(weight(e) < c for e in exponents(t)))
    for k in range(min(t // 3, w // 3, cap) + 1):
        for h in range(min(t - 3 * k, w - 3 * k) + 1):
            d = 3 * k + h
            residual = len(band(t - d, max(0, lo - 2 * k), w - d, cap - k))
            output = sum(weight(e) < max(0, c - d) for e in exponents(t - d))
            best = min(best, source - residual + output)
    return best


def parse_lean():
    path = (
        Path(__file__).resolve().parents[2]
        / "ArkLib/Research/ProximityGap/Frontier/ThirdJointKernelBlock.lean"
    )
    text = path.read_text()
    tables = text.split("def data : Fin 12 → Data := ![", 1)[1].split("\n]\n", 1)[0]
    data = []
    for chunk in tables.split("  [\n")[1:]:
        pairs = re.findall(r"\(\((\d+),(\d+),(\d+),(\d+)\), (-?\d+)\)", chunk)
        data.append({tuple(map(int, p[:4])): int(p[4]) for p in pairs})
    assert len(data) == 12
    pivots = text.split("def pivot : Fin 12 → Key := ![", 1)[1].split("]", 1)[0]
    pivots = [tuple(map(int, p)) for p in re.findall(r"\((\d+),(\d+),(\d+),(\d+)\)", pivots)]
    inverse = text.split("def inverse : Fin 12 → Fin 12 → ℤ := ![", 1)[1].split(
        "\ndef normalized", 1
    )[0]
    inverse = [[int(x) for x in row.split(",")] for row in re.findall(r"!\[([^\]]+)\]", inverse)]
    return data, pivots, inverse


def main():
    count = 0
    for t in range(7):
        for w in range(2 * t + 2):
            for cap in range(min(t, 3) + 1):
                for lo, c in product(sorted({0, w // 2, w, w + 1}), sorted({0, t, t + 2})):
                    source, kernels = certificate(t, lo, w, cap, c)
                    a = matrix(t, source, c)
                    assert rank(a) <= len(source) - len(kernels)
                    # Direct substitution is independent of the multinomial matrix.
                    for e in source:
                        assert substitute({e: 1}) == column(e)
                    count += 1
    print("small exact rank/support cases:", count)
    profile = (16, 10, 18, 5, 16)
    source, kernels = certificate(*profile, expand=True)
    assert (len(source), len(kernels)) == (168, 12)
    a = matrix(profile[0], source, profile[-1])
    assert rank(a) == rank([row[::-1] for row in a[::-1]]) == 156
    for prime in [2, 3, 5, 7, 101, 2305843009213693951]:
        assert nmod_mat(a, prime).rank() == 156
    smith = fmpz_mat(a).snf()
    invariants = [int(smith[i, i]) for i in range(min(smith.nrows(), smith.ncols())) if smith[i, i]]
    assert invariants == [1] * 156
    print("principal block: 168 columns, 12 integral kernels, rank upper bound 156; QQ rank 156")
    print("integer Smith form: 156 unit invariant factors (computational evidence)")
    tables, pivots, inverse = parse_lean()
    assert pivots == [e for e, _ in kernels]
    minor = [[q.get(e, 0) for _, q in kernels] for e, _ in kernels]
    assert abs(int(fmpz_mat(minor).det())) == 1
    ident = fmpz_mat(minor) * fmpz_mat(inverse)
    assert all(ident[i, j] == (i == j) for i in range(12) for j in range(12))
    for j, table in enumerate(tables):
        normalized = Counter()
        for i, (_, polynomial) in enumerate(kernels):
            normalized.update({e: inverse[i][j] * c for e, c in polynomial.items()})
        normalized = {e: c for e, c in normalized.items() if c}
        assert table == normalized
        assert set(table) <= set(source)
        assert all(table.get(pivots[i], 0) == (i == j) for i in range(12))
        assert all(weight(e) >= 16 for e in substitute(table))
    print("every Lean integral table, inverse entry and selected coefficient replayed")
    for profile in [
        (10, 6, 12, 3, 10),
        (9, 6, 11, 3, 9),
        (18, 12, 20, 6, 18),
        (20, 12, 22, 6, 20),
        (22, 14, 24, 7, 22),
    ]:
        source, kernels = certificate(*profile, expand=True)
        bound = len(source) - len(kernels)
        actual = rank(matrix(profile[0], source, profile[-1]))
        old = common_parent_bound(*profile)
        assert actual <= bound
        print("profile", profile, "columns", len(source), "parent", old, "new", bound, "QQ", actual)
    # Omitting the spare joint-cap budget would incorrectly allow f here.
    source, kernels = certificate(1, 0, 3, 0, 2, expand=True)
    assert len(source) == 2 and not kernels and rank(matrix(1, source, 2)) == 2
    assert not set(PARENTS["f"]) <= set(source)
    print("cap-boundary regression: (1,0,3,0;2) has rank 2, not the invalid bound 1")
    for h, k in product(range(5), range(4)):
        d = 3 * k + h
        profile = (16 + d, 10 + 2 * k, 18 + d, 5 + k, 16 + d)
        source = set(band(*profile[:4]))
        parent = multiply(power(PARENTS["T"], k), power(PARENTS["d"], h))
        for q in tables:
            assert set(multiply(parent, q)) <= source
        assert common_parent_bound(*profile) == len(source) - 10
    print("20 shifted-family support and common-parent comparison checks")
    print("PASS: no production MCA or LIST cutoff asserted")


if __name__ == "__main__":
    main()
