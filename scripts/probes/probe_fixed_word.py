#!/usr/bin/env python3
"""Exact finite-field checks for the fixed-word prolongation filtration (#4779).

Run without arguments. No floating-point pivots, factorials, or external packages.
"""

import argparse
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb, prod

P1 = 2**30 * (2**128 + 192) + 1
P2 = 2**30 * (2**129 + 13) + 1
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
FIELDS = (97, 65537, P1, P2, BLS)


def grid(n, p):
    """The tested lengths are powers of two."""
    assert n > 1 and n & (n - 1) == 0 and (p - 1) % n == 0
    w = next(
        pow(b, (p - 1) // n, p) for b in range(2, 300) if pow(b, (p - 1) // 2, p) != 1
    )
    roots = [pow(w, j, p) for j in range(n)]
    assert len(set(roots)) == n and pow(w, n, p) == 1
    return roots


def interpolate(x, y, sites, p):
    den = {
        i: y[i] * pow(prod(x[i] - x[j] for j in sites if j != i), -1, p) % p
        for i in sites
    }
    return [
        sum(den[i] * prod(t - x[j] for j in sites if j != i) for i in sites) % p
        for t in x
    ]


def pivots(rows, p):
    result = {}
    for row in rows:
        r = {i: v % p for i, v in row.items() if v % p}
        while r:
            j = max(r)
            c = r[j]
            if j not in result:
                inv = pow(c, -1, p)
                result[j] = {i: v * inv % p for i, v in r.items()}
                break
            for i, v in result[j].items():
                w = (r.get(i, 0) - c * v) % p
                if w:
                    r[i] = w
                else:
                    r.pop(i, None)
    return result


def basis(rows, p):
    n = len(rows[0])
    return [
        [r.get(i, 0) for i in range(n)]
        for r in pivots((dict(enumerate(v)) for v in rows), p).values()
    ]


def system(u, v, y, p):
    """Orbit coordinates, evaluation rows, arbitrary bases and centre."""
    r, m = len(u), len(v)

    def rows(a, multi):
        for w in combinations_with_replacement(range(r), a - 1):
            for x, value in enumerate(y):
                row = {
                    (a, tuple(sorted((*w, i))), j): f[x] * g[x]
                    for i, f in enumerate(u)
                    for j, g in enumerate(v)
                    if f[x] and g[x]
                }
                if multi:
                    row.update({(a - 1, w, j): -value * g[x] for j, g in enumerate(v)})
                yield row

    @cache
    def null(a, t):
        cols = m * sum(comb(r + i - 1, i) for i in range(a, t + 1))
        return cols - len(
            pivots((row for i in range(max(a, 1), t + 1) for row in rows(i, i > a)), p)
        )

    return null


def span_check(x, y, k, marked, p, translated):
    words = [interpolate(x, y, sorted(s)[:k], p) for s in marked]
    assert len(set(map(tuple, words))) == len(marked)
    assert all(all(w[i] == y[i] for i in s) for w, s in zip(words, marked))
    v = basis(
        [
            [prod(a - x[i] for i in range(len(x)) if i not in s) % p for a in x]
            for s in marked
        ],
        p,
    )
    sub = words[0] if translated else [0] * len(x)
    u = basis([[(a - b) % p for a, b in zip(w, sub)] for w in words], p)
    return u, v, [(a - b) % p for a, b in zip(y, sub)]


def cyclic(n, k, p):
    """An independent implementation with coefficient rows in F[X]/(X^n-1)."""
    e = n - k - 1

    def block(a, lower):
        for w in combinations_with_replacement(range(k), a - 1):
            rows = [{} for _ in range(n)]
            for j in range(e):
                for d in (0, e) if j == 0 else (j,):
                    for i in range(k):
                        rows[d + i][a, tuple(sorted((*w, i))), j] = 1
                    if lower:
                        for h, s in ((k, 1), (-1, -1)):
                            row = rows[(d + h) % n]
                            key = (a - 1, w, j)
                            row[key] = row.get(key, 0) - s
            yield from rows

    @cache
    def null(a, t):
        cols = e * sum(comb(k + i - 1, i) for i in range(a, t + 1))
        return cols - len(
            pivots((row for i in range(max(a, 1), t + 1) for row in block(i, i > a)), p)
        )

    return null


def projection(null, m, depth):
    return [null(a, a + depth) - null(a + 1, a + depth) for a in range(m)]


def product_test(n, k, p, expected):
    x = grid(n, p)
    y = [(t**k - pow(t, -1, p)) % p for t in x]
    marked = [s for s in combinations(range(n), k + 1) if sum(s) % n == 0]
    e = n - k - 1
    u, v, _ = span_check(x, y, k, marked, p, True)
    assert len(u) == k and len(v) == e and len(marked) == comb(n, k + 1) // n
    # Interpolate every k-subset independently of the product rule. This
    # detects extra supports and also checks that no hit was omitted.
    if n == 8:
        actual = set()
        for sites in combinations(range(n), k):
            f = interpolate(x, y, sites, p)
            support = tuple(i for i in range(n) if f[i] == y[i])
            if len(support) >= k + 1:
                actual.add(support)
        assert actual == set(marked)
    null = cyclic(n, k, p)
    for depth, total in enumerate(expected):
        ds = projection(null, e, depth)
        assert sum(ds) == total, (n, k, p, depth, ds)
        if k == 2:
            assert ds == [e] + [
                max(0, e - 1 - a - min(2 * depth, 2 * a - 1)) for a in range(1, e)
            ]
    if n == 8:
        for translate in (False, True):
            us, vs, ys = span_check(x, y, k, marked, p, translate)
            for factor in (1, 3):
                # Simultaneously rescale the centre and message space. Also change both bases.
                us[0] = [(factor * b + a) % p for a, b in zip(us[0], us[1])]
                vs[0] = [(b - a) % p for a, b in zip(vs[0], vs[1])]
                test = system(us, vs, [factor * t % p for t in ys], p)
                for b in range(3):
                    assert projection(test, e, b) == projection(null, e, b)
    if n <= 16:
        assert null(0, e) == len(marked)
        if k == 4:
            assert null(0, e - 1) == {8: 10, 16: 328}[n]
        if k == 2:
            assert null(0, e - 1) == len(marked)
    print("product", n, k, p, expected, "actual", len(marked), flush=True)


def extra_hits():
    """One zero message on eight hits has multiplicity 15 at A=4 and k=2."""
    p = 97
    x = grid(8, p)
    y = [0] * 8
    u = [[1] * 8, x]
    v = [[pow(t, j, p) for t in x] for j in range(5)]
    full = system(u, v, y, p)
    assert [full(0, t) for t in range(7)] == [5, 9, 12, 14, 15, 15, 15]
    assert full(0, 5) == comb(2 + (8 - 4), 2)
    # Every four-mark choice for the same message gives a single direction.
    for misses in combinations(range(8), 4):
        locator = [prod(t - x[i] for i in misses) % p for t in x]
        assert system(u, [locator], y, p)(0, 1) == 1
    print("extra hits: full length 15, compressed length 1 for all 70 markings")


def septics(p):
    x = grid(16, p)
    z = x[1]
    coeffs = [
        -z,
        z**2 + 2 * z**4,
        -2 * z + z**3,
        -(z**4),
        -(z**5),
        2 + z**6,
        2 * z**5 + z**7,
        1,
    ]
    y = [sum(c * pow(t, 15 - j, p) for j, c in enumerate(coeffs)) % p for t in x]
    errors = (
        63,
        2016,
        3596,
        5418,
        9001,
        9382,
        14896,
        17061,
        33187,
        43176,
        45202,
        49864,
        57442,
    )
    sets = [{j for j in range(16) if not (mask >> j) & 1} for mask in errors]
    assert len(sets[2]) == 11
    sets[2].remove(0)
    u, v, y = span_check(x, y, 8, sets, p, True)
    null = system(u, v, y, p)
    result = [null(2, t) - null(3, t) for t in (2, 3)]
    assert result == [68, 64]
    print("septics", p, len(u), len(v), result, flush=True)


def packed():
    """Two independent coordinates on a four-cycle, including a bad projection."""
    p = 97
    x = list(range(8))
    marked = [(0, 1, 2), (2, 3, 4), (4, 5, 6), (6, 7, 0)]
    centres, messages = [], []
    for degree in (2, 3):
        # Set the four corner values, then complete each secant on its midpoint.
        vals = [pow(t, degree, p) for t in x]
        fs = [interpolate(x, vals, (a, b), p) for a, _, b in marked]
        for f, (_, i, _) in zip(fs, marked):
            vals[i] = f[i]
        centres.append(vals)
        messages.append(fs)
    marked = [tuple(sorted(s)) for s in marked]
    y = list(zip(*centres))
    pairs = [list(zip(*fs)) for fs in zip(*messages)]
    assert len(basis(centres, p)) == 2
    assert [tuple(i for i in x if w[i] == y[i]) for w in pairs] == marked

    # The only bad parameters for these hits are roots of a nonzero linear discrepancy.
    bad = {
        (a - c) * pow(d - b, -1, p) % p
        for pair in pairs
        for (a, b), (c, d) in zip(pair, y)
        if d != b
    }
    assert bad and len(bad) <= 20
    for t in range(p):

        def pack(values):
            return [(a + t * b) % p for a, b in values]

        centre = pack(y)
        words = [pack(w) for w in pairs]
        hits = [tuple(i for i in x if w[i] == centre[i]) for w in words]
        assert (hits == marked) == (t not in bad)
        if t in bad:
            continue
        u, v, ys = span_check(x, centre, 2, marked, p, True)
        assert len(u) == 2 and len(v) == 4
        seq = system(u, v, ys, p)
        assert seq(0, len(v)) >= len(words)
        for depth in range(3):
            assert sum(projection(seq, len(v), depth)) >= len(words)
    print("width two: good, spurious projections", p - len(bad), len(bad))


def shortening():
    # Two messages, y=0,1 on disjoint pairs. Translate by the zero message.
    p = 97
    x, y = list(range(4)), [0, 0, 1, 1]
    u, v, _ = span_check(x, y, 1, [(0, 1), (2, 3)], p, True)
    assert len(u) == 1 and len(v) == 2
    assert system(u, v, y, p)(0, 2) == 2
    # At a fresh point 5 both locator values are nonzero. The locator cut has no lift.
    w = [
        ((5 - 0) * (5 - 1) * (t - 2) * (t - 3) - (5 - 2) * (5 - 3) * (t - 0) * (t - 1))
        % p
        for t in x
    ]
    assert system(u, [w], y, p)(0, 1) == 0
    # The message cut is zero-dimensional. Its only solution is the first locator.
    assert len(v) - len(basis([[a * b % p for a, b in zip(y, g)] for g in v], p)) == 1
    print("shortened parent and children", 2, 1, 0)


def interior():
    # Two independent cuts in the interior of the rectangle.
    p = 97
    x = [0, 1, pow(2, -1, p), 2, 3, 4]
    y = [0, 0, x[2], 0, 3, -3 % p]
    marked = [(0, 1, 3), (0, 2, 4), (1, 2, 5)]
    assert [
        s
        for s in combinations(range(6), 3)
        if interpolate(x, y, s[:2], p)[s[2]] == y[s[2]]
    ] == marked
    u, v, ys = span_check(x, y, 2, marked, p, True)
    assert (len(u), len(v), ys) == (2, 3, y)

    def locator(s, t):
        return prod(t - x[i] for i in range(6) if i not in s) % p

    for a in (5, 6):
        uc = [[(t - a) % p for t in x]]
        vc = [
            [
                (
                    locator(marked[0], a) * locator(s, t)
                    - locator(s, a) * locator(marked[0], t)
                )
                % p
                for t in x
            ]
            for s in marked[1:]
        ]
        assert len(basis(vc, p)) == 2
        assert system(uc, v, y, p)(0, 3) == 1
        assert system(u, vc, y, p)(0, 2) == 0
    assert system(u, v, y, p)(0, 3) == 3
    print("interior parent and children", 3, 1, 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--full", action="store_true", help="include dense 16-site degree-11 test"
    )
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    interior()
    for p in FIELDS:
        for k in (2, 4):
            product_test(8, k, p, [11, 7, 7])
    packed()
    extra_hits()
    shortening()
    for p in (97, 65537):
        septics(p)
    product_test(16, 2, 65537, [79, 59, 45, 37, 35, 35])
    product_test(32, 2, 65537, [407, 355, 309, 269, 235, 207, 185, 169, 159, 155])
    if args.full:
        product_test(16, 4, 65537, [781, 512, 390])


if __name__ == "__main__":
    main()
