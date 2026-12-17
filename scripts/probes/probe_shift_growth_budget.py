#!/usr/bin/env python3
"""Verify shifted-operator population bounds and small mixed tensor controls.

The geometric estimates use integer binomials and exact fractions. For the
stronger coefficient estimate an unbounded knapsack recurrence retains every
weight up to the cut. See shift-growth-budget.md for the mathematical argument.
"""

import argparse
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod

BUDGET = 154095187621958656428822154526901524485
TARGETS = {
    3: (7, 13, 159),
    4: (10, 18, 167),
    5: (12, 21, 175),
    6: (14, 24, 182),
    7: (16, 27, 190),
}


def excess(r, t):
    s = 134 - r
    return next(
        k for k in range(1, 100) if comb(134 + 2 * t + k, s) > BUDGET * comb(s + t, t)
    )


def weights(u, t, k):
    """Start each weight at two, then saturate one at a time."""
    rest = max(0, k - u)
    vals = [2] * u
    for j in range(u):
        d = min(t - 1, rest)
        vals[j] += d
        rest -= d
    assert rest == 0 and sum(vals) == u + max(k, u)
    return tuple(vals)


def geometric(b, m, wts):
    assert b > 0 and m >= 0
    x = Fraction(m, b + m)
    return comb(b + m, b) * prod(1 / (1 - x**k) for k in wts)


@cache
def coefficients(wts, bound):
    values = [1] + [0] * bound
    for v in wts:
        for j in range(v, bound + 1):
            values[j] += values[j - v]
    return tuple(values)


def exact(b, m, wts):
    return sum(c * comb(b + m - j, b) for j, c in enumerate(coefficients(wts, m)))


def check_production():
    for t, (kg, wg, qg) in TARGETS.items():
        rows = []
        charges = 0
        for r in range(55, 80):
            s = 134 - r
            k = excess(r, t)
            assert k >= kg and comb(133 + 2 * t + k, s) <= BUDGET * comb(s + t, t)
            target = max(wg, qg - 134 - t - k)
            m = s + target - 1 + t
            for u in range(1, 11):
                if u != 10 and k > u * t:
                    continue
                wts = weights(u, t, k if u < 10 else u)
                b = r - u
                cap = geometric(b, m, wts)
                direct = exact(b, m, wts)
                assert direct <= cap
                if (t, r, u) == (4, 70, 3):
                    assert wts == (5, 5, 5) and cap > BUDGET * comb(b + t, t)
                    cap = sum(comb(j + 2, 2) * comb(152 - 5 * j, 67) for j in range(18))
                    assert direct == cap
                assert cap <= BUDGET * comb(b + t, t)
                charges += 1

            def allowed(w):
                for u in range((k + t - 1) // t, 11):
                    wts = weights(u, t, k if u < 10 else u)
                    b = r - u
                    if exact(b, s + w + t, wts) > BUDGET * comb(b + t, t):
                        return True
                return False

            first = next(w for w in range(target - 1, 100) if allowed(w))
            assert first >= target
            rows.append((k, first, 134 + t + k + first))
        minima = tuple(map(min, zip(*rows)))
        assert minima == (kg, wg, qg)
        print(
            "surplus",
            t + 1,
            "splits",
            len(rows),
            "cleared checks",
            charges,
            "coefficient minima",
            minima,
        )
        if t == 3:
            assert [55 + i for i, (_, _, q) in enumerate(rows) if q == 159] == [
                64,
                67,
                68,
                69,
                70,
                71,
            ]


def rank(columns, p):
    pivots = {}
    for col in columns:
        col = {a: x % p for a, x in col.items() if x % p}
        while col:
            i = min(col)
            if i not in pivots:
                unit = pow(col[i], -1, p)
                pivots[i] = {j: x * unit % p for j, x in col.items()}
                break
            mul = col[i]
            for j, x in pivots[i].items():
                z = (col.get(j, 0) - x * mul) % p
                if z:
                    col[j] = z
                else:
                    col.pop(j, None)
    return len(pivots)


def all_spaces(n, p):
    """All reduced row echelon bases of dimension at least two."""
    for r in range(2, n + 1):
        for piv in combinations(range(n), r):
            free = [
                (i, j)
                for i, x in enumerate(piv)
                for j in range(x + 1, n)
                if j not in piv
            ]
            for vals in product(range(p), repeat=len(free)):
                rows = [{x: 1} for x in piv]
                for (i, j), v in zip(free, vals):
                    if v:
                        rows[i][j] = v
                yield rows


def profile(rows, p):
    """Recover all syzygy degrees from actual ranks of shifted products."""
    r = len(rows)
    d = max(max(row) for row in rows)
    degrees = []
    last = r
    for j in range(1, d + 1):
        size = rank(
            (
                {i + shift: c for i, c in row.items()}
                for shift in range(j + 1)
                for row in rows
            ),
            p,
        )
        inc = size - last
        last = size
        assert 1 <= inc <= r - len(degrees)
        degrees += [j] * (r - len(degrees) - inc)
    assert len(degrees) == r - 1
    return degrees


def mixed_rank(rows, p, a, b, m):
    """Impose one diagonal using orbit sums over distinct permutations."""
    r = len(rows)

    def entries():
        for left in combinations_with_replacement(range(r), a):
            for right in combinations_with_replacement(range(m + 1), b):
                data = {}
                for i in set(left):
                    k = left.index(i)
                    l0 = left[:k] + left[k + 1 :]
                    for j in set(right):
                        h = right.index(j)
                        r0 = right[:h] + right[h + 1 :]
                        for power, c in rows[i].items():
                            data[l0, r0, power + j] = c
                yield data

    return comb(r + a - 1, a) * comb(m + b, b) - rank(entries(), p)


def upper(deg, a, b, m):
    total = 0
    for terms in combinations_with_replacement(deg, a):
        j = sum(terms)
        if j <= m:
            total += comb(b + m - j, b)
    return total


def controls():
    # Orbit sums do not multiply by factorials. Include a=p as a check.
    spaces = checks = strict = positive = 0
    for p, n in [(2, 4), (3, 4), (2, 5)]:
        for rows in all_spaces(n, p):
            degrees = profile(rows, p)
            spaces += 1
            for b in range(1, degrees.count(1) + 2):
                rem = degrees[b - 1 :]
                for a, m in [(1, 2), (2, 2), (2, 3), (3, 3)]:
                    if a == 3 and b > 2:
                        continue
                    actual = mixed_rank(rows, p, a, b, m)
                    bound = upper(rem, a, b, m)
                    assert 0 <= actual <= bound, (
                        p,
                        rows,
                        degrees,
                        a,
                        b,
                        m,
                        actual,
                        bound,
                    )
                    if b == 1:
                        assert actual == bound
                    strict += actual < bound
                    positive += actual > 0
                    checks += 1
    assert positive > 0 and strict > 0
    print(
        "subspaces",
        spaces,
        "mixed tensor checks",
        checks,
        "positive",
        positive,
        "strict",
        strict,
    )

    # Compare both coefficient counts with brute enumeration of the charges.
    for t in range(2, 5):
        for u in range(1, 5):
            for k in range(u, u * t + 1):
                wts = weights(u, t, k)
                p = geometric(3, 9, wts)
                assert exact(3, 9, wts) == sum(upper(wts, a, 3, 9) for a in range(5))
                for tup in combinations_with_replacement(range(2, t + 2), u):
                    if sum(tup) >= k + u:
                        assert exact(3, 9, tup) <= geometric(3, 9, tup) <= p


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    check_production()
    controls()


if __name__ == "__main__":
    main()
