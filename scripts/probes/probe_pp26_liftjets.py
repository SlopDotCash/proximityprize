#!/usr/bin/env python3
"""Exact regression for weighted jet contact and sparse truncation ranks.

No packages, floats, probabilistic rank tests, or external data are used.
A polynomial is a dict from exponent tuples to integer coefficients.  Lifted
polynomials put T first, followed by s output variables.  All rank checks use
Fraction elimination or modular elimination at explicitly listed primes.
"""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run the verifier without -O or -OO to keep its checks enabled.")

from fractions import Fraction
from itertools import product
import json

BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513


def clean(p, modulus=0):
    return {
        e: c % modulus if modulus else c for e, c in p.items() if (c % modulus if modulus else c)
    }


def add(a, b, scale=1):
    c = dict(a)
    for e, v in b.items():
        c[e] = c.get(e, 0) + scale * v
    return clean(c)


def mul(a, b):
    c = {}
    for e, x in a.items():
        for f, y in b.items():
            g = tuple(i + j for i, j in zip(e, f))
            c[g] = c.get(g, 0) + x * y
    return clean(c)


def power(a, n, variables):
    out = {(0,) * variables: 1}
    for _ in range(n):
        out = mul(out, a)
    return out


def var(n, i):
    return {tuple(int(j == i) for j in range(n)): 1}


def shift_t(p, amount):
    return {(e[0] + amount,) + e[1:]: c for e, c in p.items()}


def monomials(slots, weight):
    if slots == 0:
        return [()] if weight == 0 else []
    out = []
    for last in range(weight // slots + 1):
        out.extend(e + (last,) for e in monomials(slots - 1, weight - slots * last))
    return out


def higher_terms(s, perturbed):
    n = s + 1
    result = []
    for i in range(s):
        h = var(n, i + 1)
        if perturbed:
            # Unrelated output weights and positive T powers are deliberate.
            h = add(h, {(0,) * n: i + 2})
            h = add(h, mul(var(n, 0), var(n, (i + 1) % s + 1)), -2)
            h = add(h, power(var(n, (i + 2) % s + 1), 2, n), 3)
        result.append(h)
    return result


def lifted_column(e, higher):
    s = len(e)
    n = s + 1
    out = {(0,) * n: 1}
    for i, count in enumerate(e):
        low = {(0,) * n: 1} if i == 0 else var(n, i)
        letter = shift_t(add(shift_t(higher[i], 1), low, -1), i)
        out = mul(out, power(letter, count, n))
    return out


def translated_column(e):
    s = len(e)
    out = {(0,) * s: 1}
    for i, count in enumerate(e):
        low = {(0,) * s: 1} if i == 0 else var(s, i - 1)
        out = mul(out, power(add(var(s, i), low, -1), count, s))
    return out


def output_weight(e):
    return sum((i + 1) * v for i, v in enumerate(e))


def record_weight(p):
    return {(output_weight(e),) + e: c for e, c in p.items()}


def rank(columns, modulus=0):
    """Sparse exact Gaussian elimination, with an actual pivot in every step."""
    pivots = {}
    for column in columns:
        c = clean(column, modulus)
        if not modulus:
            c = {e: Fraction(v) for e, v in c.items()}
        while c:
            e = min(c)
            if e not in pivots:
                inv = pow(c[e], -1, modulus) if modulus else 1 / c[e]
                pivots[e] = clean({f: inv * v for f, v in c.items()}, modulus)
                break
            c = clean(add(c, pivots[e], -c[e]), modulus)
    return len(pivots)


def check_combination(exponents, columns, coefficients, w, modulus):
    c = [x % modulus if modulus else x for x in coefficients]
    active = [(e, x) for e, x in zip(exponents, c) if x]
    out = {}
    for column, x in zip(columns, c):
        out = add(out, column, x)
    out = clean(out, modulus)
    if not active:
        assert out == {}
        return
    r = max(sum(e) for e, _ in active)
    assert out and min(e[0] for e in out) == w - r
    for e, x in active:
        if sum(e) == r:
            key = (w - r,) + e[1:] + (0,)
            expected = x * (-1) ** r
            if modulus:
                expected %= modulus
            assert out.get(key, 0) == expected, (e, modulus, out.get(key), expected)
    for m in range(w + 2):
        vanishes = not any(e[0] < m for e in out)
        invisible = all(w - sum(e) >= m for e, _ in active)
        assert vanishes == invisible


def main():
    counts = dict(
        recording_identities=0,
        monomial_leading_identities=0,
        combination_checks=0,
        rank_checks=0,
        negative_controls=0,
    )
    rings = (0, 2, 3, 4, 8, 9, 12, 101, BLS)
    primes = (0, 2, 3, 5, 101, BLS)
    # Full standard expansions and arbitrary sparse subfamilies, all cutoffs.
    for s in range(1, 6):
        for w in range(13):
            es = monomials(s, w)
            standard = [lifted_column(e, higher_terms(s, False)) for e in es]
            for e, column in zip(es, standard):
                assert column == record_weight(translated_column(e))
                counts["recording_identities"] += 1
            for perturbed in (False, True):
                # Higher perturbations grow full supports; keep this stress grid focused.
                if perturbed and (w > 7 or s > 4):
                    continue
                columns = (
                    [lifted_column(e, higher_terms(s, True)) for e in es] if perturbed else standard
                )
                for e, column in zip(es, columns):
                    b = w - sum(e)
                    assert min(f[0] for f in column) == b
                    assert {f: x for f, x in column.items() if f[0] == b} == {
                        (b,) + e[1:] + (0,): (-1) ** sum(e)
                    }
                    counts["monomial_leading_identities"] += 1
                if len(es) <= 5:
                    vectors = list(product((-1, 0, 1), repeat=len(es)))
                else:
                    vectors = [
                        tuple(((j + 2) * (i + 3) + i * i) % 7 - 3 for i in range(len(es)))
                        for j in range(9)
                    ]
                for coefficients in vectors:
                    for modulus in rings:
                        check_combination(es, columns, coefficients, w, modulus)
                        counts["combination_checks"] += 1
                if w <= 8 and s <= 4:
                    for indices in (list(range(len(es))), list(range(0, len(es), 2))):
                        for m in range(w + 2):
                            selected = [
                                {e: x for e, x in columns[j].items() if e[0] < m} for j in indices
                            ]
                            expected = sum(w - sum(es[j]) < m for j in indices)
                            for prime in primes:
                                assert rank(selected, prime) == expected, (s, w, m, prime)
                                counts["rank_checks"] += 1
    # Without a common input weight H1 and 1 have identical constant columns up to sign.
    columns = [lifted_column((1,), higher_terms(1, False)), {(0, 0): 1}]
    assert rank([{e: x for e, x in c.items() if e[0] < 1} for c in columns]) == 1
    assert add(*columns) == {(1, 1): 1}  # H1 + 1 loses the predicted degree-zero term.
    counts["negative_controls"] += 1
    # Distinct lower letters matter: aliasing them can annihilate a same-weight difference.
    alias = {(0, 1): -1, (1, 0): 1}
    assert rank([alias, alias]) == 1
    assert add(alias, alias, -1) == {}
    counts["negative_controls"] += 1
    print(
        json.dumps(
            dict(
                status="PASS",
                arithmetic="integers, Fractions, modular integers",
                slots=[1, 5],
                max_weight=12,
                perturbation_max_weight=7,
                coefficient_moduli=list(rings),
                rank_fields=list(primes),
                counts=counts,
            ),
            sort_keys=True,
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
