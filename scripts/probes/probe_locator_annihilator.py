#!/usr/bin/env python3
"""Separate label ideals from list multiplicities on two smooth grids (#4780)."""

import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb, prod

from probe_fixed_word import FIELDS, basis, grid, interpolate, pivots, system


def ratio(a, b, p):
    nonzero = next((i for i, c in enumerate(b) if c % p), None)
    if nonzero is None:
        return None
    z = -a[nonzero] * pow(b[nonzero], -1, p) % p
    return z if all((c + z * d) % p == 0 for c, d in zip(a, b)) else None


def label_ideal(x, u, v, k, A, p):
    """LCM from complementary locator checks. A zero v-check contributes the unit ideal."""
    n = len(x)
    den = [pow(prod(t - s for s in x if s != t), -1, p) for t in x]
    synd = [[den[i] * pow(t, j, p) % p for i, t in enumerate(x)] for j in range(A - k)]
    result = Counter()
    for complement in combinations(range(n), n - A):
        locator = [prod(t - x[i] for i in complement) % p for t in x]

        def check(w):
            return [sum(a * b * c for a, b, c in zip(r, locator, w)) % p for r in synd]

        z = ratio(check(u), check(v), p)
        if z is not None:
            result[z] += 1
    return result


def direct(x, u, v, k, A, p):
    """Independent support interpolation. Cache repeated anchors and retain actual pairs."""
    result = Counter()
    pairs, locators, anchors = [], [], {}
    for sites in combinations(range(len(x)), A):
        head = sites[:k]
        if head not in anchors:
            anchors[head] = tuple(interpolate(x, w, head, p) for w in (u, v))
        c, d = anchors[head]
        z = ratio([u[i] - c[i] for i in sites[k:]], [v[i] - d[i] for i in sites[k:]], p)
        if z is None:
            continue
        if z not in result:
            pair = [z] + [(s + z * t) % p for s, t in zip(c, d)]
            assert all(pair[i + 1] == (u[i] + z * v[i]) % p for i in sites)
            pairs.append(pair)
            locators.append(
                [prod(t - x[i] for i in range(len(x)) if i not in sites) % p for t in x]
            )
        result[z] += 1
    if not pairs:
        return result, (0, 0, 0)
    r = len(basis([[(a - b) % p for a, b in zip(pair, pairs[0])] for pair in pairs], p))
    s = len(basis(locators, p)) - 1
    cap = comb(r + s, r)
    assert len(result) <= cap
    return result, (r, s, cap)


def specializations(x, u, v, k, A, p, samples):
    """Membership at fixed z in the actual module, using the proved degree cutoff."""
    e = len(x) - A
    messages = [[pow(t, j, p) for t in x] for j in range(k)]
    locators = [[pow(t, j, p) for t in x] for j in range(e + 1)]
    den = [pow(prod(t - s for s in x if s != t), -1, p) for t in x]
    checks = [
        [
            sum(a * pow(t, j, p) * b * c for a, t, b, c in zip(den, x, v, locator)) % p
            for locator in locators
        ]
        for j in range(A - k)
    ]
    # These tests use A=k+1. The kernel of the one check is a locator hyperplane.
    assert len(checks) == 1
    b = checks[0]
    assert any(b)
    found = set()
    for z in samples:
        y = [(c + z * d) % p for c, d in zip(u, v)]
        full = system(messages, locators, y, p)
        # Add the constant row only at degree zero. Compare with the original rank.
        rowset = []
        for a in range(e + 2):
            if a == 0:
                rowset.append({(0, (), j): v0 for j, v0 in enumerate(b)})
                continue
            for h in combinations_with_replacement(range(k), a - 1):
                for site, t in enumerate(x):
                    row = {
                        (a, tuple(sorted(h + (i,))), j): pow(t, i + j, p)
                        for i in range(k)
                        for j in range(e + 1)
                    }
                    row.update(
                        {(a - 1, h, j): -y[site] * pow(t, j, p) for j in range(e + 1)}
                    )
                    rowset.append(row)
        dim = full(0, e + 1)
        restricted = (e + 1) * comb(k + e + 1, k) - len(pivots(rowset, p))
        assert restricted <= dim <= restricted + 1
        if dim > restricted:
            found.add(z)
    return found


def cubic(x, p):
    """Complete the two prescribed outside decoders of sixteen-cubic-double-extra.md."""
    owners = (None, 0, 1, 1, 2, 0, 0, 0, 2, 1, 1, 1, 2, 0, 0, 0)
    c, d = x[2], x[9]

    def A(t):
        return (t - x[7]) * (t - x[1]) % p

    def B(t):
        return (t - x[15]) * (t - x[6]) % p

    D, s, h = (c - d) * A(c) * A(d) % p, B(c) * A(d) % p, B(d) * A(c) % p

    def at(i, t):
        return (
            (0, 0),
            (
                A(t) * (s * (t - d) - h * (t - c)),
                A(t) * (c * s * (t - d) - d * h * (t - c)),
            ),
            (D * B(t), D * t * B(t)),
        )[i or 0]

    u, v = (list(w) for w in zip(*(at(i, t) for i, t in zip(owners, x))))

    def equation(sites):
        a, b = (interpolate(x, w, sites[:4], p) for w in (u, v))
        i = sites[4]
        r, q = (v[i] - b[i]) % p, (a[i] - u[i]) % p
        assert all((r * (u[j] - a[j]) + q * (v[j] - b[j])) % p == 0 for j in sites)
        return r, q, (r * a[0] + q * b[0]) % p

    a, b, c0 = equation([2, 3, 11, 12, 13, 14, 15])
    d, e, f = equation([5, 6, 9, 10, 11, 12, 13])
    inv = pow(a * e - b * d, -1, p)
    u[0], v[0] = (c0 * e - b * f) * inv % p, (a * f - c0 * d) * inv % p
    # Choose the omitted direction outside every interpolable eight-set.
    for r in range(31):
        w = [(b + r * a) % p for a, b in zip(u, v)]
        if all(
            sum(a == b for a, b in zip(w, interpolate(x, w, s, p))) < 8
            for s in combinations(range(16), 4)
        ):
            return [a % p for a in u], w
    raise AssertionError("no admissible omitted direction")


def verify(x, u, v, k, A, p):
    labels = label_ideal(x, u, v, k, A, p)
    truth, baseline = direct(x, u, v, k, A, p)
    assert labels == truth
    poly = [1]
    for z in sorted(labels):
        poly = [(b - z * a) % p for a, b in zip(poly + [0], [0] + poly)]
    assert poly[-1] == 1 and all(
        sum(c * pow(z, j, p) for j, c in enumerate(poly)) % p == 0 for z in labels
    )
    print(
        len(x),
        k,
        A,
        p,
        "degree",
        len(poly) - 1,
        "multiplicities",
        sorted(Counter(labels.values()).items()),
        "r,s,cap",
        baseline,
        flush=True,
    )
    return labels


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    for p in (17, *FIELDS):
        x = grid(8, p)
        u, v = [t * t % p for t in x], [t**3 % p for t in x]
        labels = verify(x, u, v, 2, 3, p)
        assert Counter(labels.values()) == ({3: 8, 4: 8} if p == 17 else {1: 32, 3: 8})
        assert set(labels) == {
            -pow(sum(triple), -1, p) % p
            for triple in combinations(x, 3)
            if sum(triple) % p
        }
        sample = set(range(p)) if p <= 97 else set(labels) | {0, 1, 2}
        assert specializations(x, u, v, 2, 3, p, sample) == set(labels)
        for n in (8, 16):
            x = grid(n, p)
            v = [0] * (n // 2) + [1] * (n // 2)
            assert set(verify(x, [0] * n, v, 2, n // 2, p)) == {0}
            assert not verify(x, v, [0] * n, 2, n // 2, p)
        if p in FIELDS[1:]:
            x = grid(16, p)
            u, v = cubic(x, p)
            assert len(verify(x, u, v, 4, 8, p)) == 29


if __name__ == "__main__":
    main()
