#!/usr/bin/env python3
"""Exact dual-support budgets and small linear-algebra controls.

Replays pp26-dual-support.md, equations (3)-(17). No external checker or
numerical solver. All population estimates are integer upper bounds.
"""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
from math import comb, factorial
from random import Random

B = 52435875175126190479447740508185965837690552500527637822603658699938581184513 // 2**128
COUNTS = Counter()


def check(condition, *context):
    if not condition:
        raise ArithmeticError(context)


def tri(x):
    return x * (x + 1) // 2


def mu(u):
    # Equation (7), using cubic growth alone.
    return max(0, (11 - u) // 3)


@cache
def loss(s, u, j):
    result = 0
    for x in range(1, min(s - mu(j + 1), u) + 1):
        v = min(x, s - mu(j + 2) - x)
        value = tri(x)
        if v > 0:
            t, a = divmod(s - x, v)
            value += t * tri(v) + tri(a)
        result = max(result, value)
    return result


@cache
def products(r, k, a, j):
    if j == 0:
        free = comb(r + 2, 2) - r * (a + 1) // 2
    else:
        free = comb(r + j + 2, j + 2) - comb(r + k + j + 1, j + 1) * a // (j + 2)
    check(free > 0, r, k, a, j, free)
    return free


@cache
def pad(r, w, j):
    return comb(134 + w, r) // comb(r + j + 1, r)


@cache
def common(r, k, a, w, j, z):
    return comb(135 + w - z, r) // products(r, k, a, j)


def flat_price(r, k, a, w, ell, b, j, base_loss):
    """One probability measure gives a maximum over f, not a sum."""
    s = 133 - r
    c = s + w
    h, t = min(ell, j + 1), ell + b
    zmin = ell - h + mu(w - ell + h)
    p = b - int(b * (h + 1) < t)
    result = 0
    for f in range(h + 1, t - zmin + 1):
        z = t - f
        extra = max(0, loss(s, c - j - 1 - z, j) - base_loss)
        level = common(r, k, a, w, j, z)
        numerator = p * comb(z + h - 1, h - 1) * level * extra
        result = max(result, numerator // (f - h))
        COUNTS["flat prices"] += 1
    return result


@cache
def baseline(r, k, w, cutoff):
    s = 133 - r
    base_loss = loss(s, cutoff - 1, 3)
    free = comb(s + 2, 2) - base_loss
    correction = loss(s, cutoff - 1, 4) - base_loss
    check(free > 0 and correction >= 0, r, k, w, cutoff)
    return base_loss, free, comb(137 + k, s) + correction * pad(r, w, 4)


def bound(r, k, a, w, ell, b, cutoff, start):
    """Equations (13)-(17), with all floors taken after multiplication."""
    base_loss, free, base = baseline(r, k, w, cutoff)
    zeros = common(r, k, a, w, 0, ell + b)
    excess = 0
    for j in reversed(range(start, 5)):
        price = flat_price(r, k, a, w, ell, b, j, base_loss)
        single = min(price, free * common(r, k, a, w, j, 0))
        excess = min(free * pad(r, w, j), excess + single)
    return min((base + excess) // free + zeros, base // free + pad(r, w, start))


def cell(r, k, w, lo, a):
    s = 133 - r
    c = s + w
    fixed = comb(135 - lo, s) // (s + 1)
    H = (c - 2) // 2
    check(2 * (c - H - 1) <= c + 1)
    _, free, base = baseline(r, k, w, H)
    result = (base // free, -1, -1)
    for ell in range(w - 5, w):
        first = w - ell - 1
        for b in range(max(1, mu(w - ell)), s - H + 1):
            t = ell + b
            other = max(2, t - 2)
            check(t + c - other - 1 <= c + 1 and other <= H)
            left = bound(r, k, a, w, ell, b, H, first)
            right = bound(r, k, a, w, ell, b, other, 0)
            result = max(result, (min(left, right), ell, b))
            COUNTS["anchor cases"] += 1
    COUNTS["parameter cells"] += 1
    return (result[0] + fixed + pad(r, w, 5), r, k, w, lo, a, *result[1:])


def production():
    check(B == 154095187621958656428822154526901524485)
    check(2 * 6291522 == 12583044 and 524287869 // 6291522 == 83)
    for s in range(61, 73):
        check(comb(141, s) <= B * comb(s + 2, 2))
        check(comb(136, s) <= B * (s + 1))
    expected = {
        3: 108982728866675380672102408485111675691,
        4: 153932084304176653318056895611505913233,
    }
    for k in (3, 4):
        worst = (0,)
        for r in range(61, 73) if k == 3 else range(65, 69):
            intervals = [(2, 2), (3, 6), (7, 12), (13, r // 2)]
            check(
                [x for lo, hi in intervals for x in range(lo, hi + 1)] == list(range(2, 1 + r // 2))
            )
            ceiling = max(cell(r, k, w, lo, hi) for lo, hi in intervals for w in range(9, r - 49))
            check(ceiling[0] < B, ceiling)
            print("cap,r,k,w,a-min,a-max,ell,b", ceiling)
            worst = max(worst, ceiling)
        check(worst[0] == expected[k], worst)
        print("k", k, "maximum", worst[0], "reserve", B - worst[0])
    print("production checks", dict(COUNTS))


def reduce_rows(rows, p):
    pivots = {}
    for row in rows:
        v = [x % p for x in row]
        for i in sorted(pivots):
            if v[i]:
                v = [(x - v[i] * y) % p for x, y in zip(v, pivots[i])]
        col = next((i for i, x in enumerate(v) if x), None)
        if col is None:
            continue
        scale = pow(v[col], -1, p)
        v = [x * scale % p for x in v]
        for i, z in pivots.items():
            pivots[i] = [(x - z[col] * y) % p for x, y in zip(z, v)]
        pivots[col] = v
    return pivots


def rank(rows, p):
    return len(reduce_rows(rows, p))


def kernel(rows, n, p):
    pivots = reduce_rows(rows, p)
    out = []
    for j in range(n):
        if j not in pivots:
            v = [0] * n
            v[j] = 1
            for i, row in pivots.items():
                v[i] = -row[j] % p
            out.append(v)
    return out


def all_subsets(n):
    for j in range(n + 1):
        for S in combinations(range(n), j):
            yield frozenset(S)


def flat_controls():
    # Enumerate every outcome of (12) in each control, including parallel
    # columns and nonuniform cardinalities among the rank-h flats.
    rng = Random(227733)
    tests = outcomes = varied = proper = 0
    for p in (7, 101):
        for n, ell in ((5, 2), (6, 3), (7, 4)):
            for trial in range(4):
                while True:
                    cols = [[rng.randrange(p) for _ in range(ell)] for _ in range(n)]
                    if not trial:
                        cols[0] = cols[1][:]
                    if (
                        all(any(col) for col in cols)
                        and rank(cols, p) == ell
                        and all(rank(cols[:i] + cols[i + 1 :], p) == ell for i in range(n))
                    ):
                        break
                indices = frozenset(range(n))
                ranks = {S: rank((cols[i] for i in S), p) for S in all_subsets(n)}
                closures = {
                    S: frozenset(i for i in indices if ranks[S | {i}] == ranks[S]) for S in ranks
                }
                for h in range(1, ell + 1):
                    flats = [F for F in ranks if ranks[F] == h and closures[F] == F]
                    varied += int(len({len(F) for F in flats}) > 1)
                    dependencies = []
                    for F in flats:
                        small = [
                            [col[j] if i in F else 0 for i, col in enumerate(cols)]
                            for j in range(ell)
                        ]
                        small.extend([int(a == i) for a in indices] for i in indices - F)
                        local = kernel(small, n, p)
                        check(len(local) == len(F) - h)
                        check(all(sum(x != 0 for x in v) <= h + 1 for v in local))
                        dependencies.extend(local)
                    info = tuple(reduce_rows(dependencies, p))
                    bound = n - ell - int((n - ell) * (h + 1) < n)
                    check(len(info) <= bound)
                    proper += int(bound < n - ell)
                    if not info:
                        continue
                    hits = Counter()
                    for first in info:
                        for order in permutations(indices - {first}):
                            selected = frozenset({first})
                            for i in order:
                                if len(selected) == h:
                                    break
                                if ranks[selected | {i}] > len(selected):
                                    selected = selected | {i}
                            hits[closures[selected]] += 1
                    total = len(info) * factorial(n - 1)
                    check(sum(hits.values()) == total)
                    for F in flats:
                        z = n - len(F)
                        check(
                            hits[F] * bound * comb(z + h - 1, h - 1) >= (len(F) - h) * total,
                            p,
                            n,
                            h,
                            F,
                            hits[F],
                        )
                    tests += 1
                    outcomes += total
    check(varied > 0 and proper > 0)
    print(
        "flat distributions",
        tests,
        "outcomes",
        outcomes,
        "unequal flat sizes",
        varied,
        "strict information bounds",
        proper,
    )


def product_rank(vectors, m, p):
    r = rank(vectors, p)
    rows = []
    monomials = list(combinations_with_replacement(range(m), r))
    for basis in combinations(range(len(vectors)), r):
        if rank((vectors[i] for i in basis), p) < r:
            continue
        terms = {(): 1}
        for i in basis:
            step = Counter()
            for key, coeff in terms.items():
                for j in range(m):
                    step[tuple(sorted((*key, j)))] += coeff * pow(i + 1, j, p)
            terms = {key: coeff % p for key, coeff in step.items()}
        rows.append([terms.get(key, 0) for key in monomials])
    return rank(rows, p)


def product_controls():
    rng = Random(138223)
    tests = deficient = iterations = 0
    p = 101
    for m in range(2, 7):
        for r in (1, 2, 3):
            # Start at the minimum length (every m-1 deletion is deficient),
            # then introduce extra sites and a loop. Include exact contractions.
            n = r + m - 2
            seed = [[pow(x, j, p) for j in range(r)] for x in range(1, n + 1)]
            for count in range(3):
                rows = seed + [[rng.randrange(p) for _ in range(r)] for _ in range(count)]
                if count == 1:
                    rows.append([0] * r)
                current = len(rows)
                for contracted in (False, True):
                    if contracted:
                        anchor = rows[0]
                        rows = [[(x - row[0] * y) % p for x, y in zip(row, anchor)] for row in rows]
                    dim = rank(rows, p)
                    lost = 0
                    for size in (m - 2, m - 1):
                        for removed in combinations(range(current), size):
                            drop = dim - rank(
                                (v for i, v in enumerate(rows) if i not in removed), p
                            )
                            check(0 <= drop <= int(size == m - 1))
                            lost += drop
                            iterations += 1
                    actual = product_rank(rows, m, p)
                    check(actual >= comb(dim + m - 1, m - 1) - lost, m, r, actual, lost)
                    deficient += int(lost > 0)
                    tests += 1
    check(deficient > 0)
    print("product ranks", tests, "with deficient sets", deficient, "deletions", iterations)


def list_controls():
    # The zero message has three true errors, plus two locator roots off
    # the quotient grid. Its error-site evaluation rank is s-1.
    for p in (101, 1009, 65537):
        a = (1, 2, 3)
        lines = [(0, 0)] + [(x + y, -x * y) for x, y in combinations(a, 2)]
        zeros = [-v * pow(u, -1, p) % p for u, v in lines[1:]]
        grid = [*a, *zeros, 0, 7]
        check(len(set([*grid, 8, 9])) == 10)
        word = [x * x if x in a else 0 for x in grid]
        errors, locators = [], []
        for i, (u, v) in enumerate(lines):
            E = [h for h, x in enumerate(grid) if (word[h] - u * x - v) % p]
            roots = [grid[h] for h in E] + ([] if i else [8, 9])
            check(len(roots) == 5)
            Q = []
            for x in grid:
                z = 1
                for root in roots:
                    z = z * (x - root) % p
                Q.append(z)
            errors.append(E)
            locators.append(Q)
        check(rank(locators, p) == 4)
        s = 3
        for i, (u, v) in enumerate(lines):
            E = errors[i]
            matrix = [[Q[h] for Q in locators] for h in E]
            b = rank(matrix, p)
            check(b == (s if i else s - 1))
            weights = []
            for h in E:
                x = grid[h]
                z = 1
                for y in grid:
                    if y != x:
                        z = z * (x - y) % p
                weights.append((word[h] - u * x - v) * pow(z, -1, p) % p)
            check(all(weights))
            for Q in locators:
                check(sum(w * Q[h] for w, h in zip(weights, E)) % p == 0)
            # Add a fresh direct summand as in the quadratic error bound.
            aug = [row + [0] * (s - b) for row in matrix]
            if b < s:
                aug += [[0] * len(lines) + [1] for _ in range(3)]
            check(rank(aug, p) == s)
            losses = 0
            for removed in combinations(range(len(aug)), 2):
                drop = s - rank((row for j, row in enumerate(aug) if j not in removed), p)
                check(drop in (0, 1) and (not drop or max(removed) < len(E)))
                losses += drop
            check(product_rank(aug, 3, p) >= comb(s + 2, 2) - losses)
        print("actual list and synthetic rank lift at p", p, "labels", len(lines))


if __name__ == "__main__":
    production()
    flat_controls()
    product_controls()
    list_controls()
    print("PASS: exact comparisons and finite controls. The general application is written.")
