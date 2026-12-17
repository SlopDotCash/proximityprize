"""Exact finite-height first-jet ranks; standalone, Python standard library only.

See docs/research/proximity-gap/finite-jet-heights.md.
No external implementation is imported or executed.
"""

import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def rank(matrix, prime=None):
    if not matrix:
        return 0
    a = [[x % prime if prime else Fraction(x) for x in row] for row in matrix]
    r = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        inv = pow(a[r][j], -1, prime) if prime else 1 / a[r][j]
        a[r] = [(v * inv) % prime if prime else v * inv for v in a[r]]
        for i in range(r + 1, len(a)):
            v = a[i][j]
            if v:
                a[i] = [
                    (x - v * y) % prime if prime else x - v * y
                    for x, y in zip(a[i], a[r])
                ]
        r += 1
        if r == len(a):
            break
    return r


def interval_rank(heights, m):
    """Sum min(active intervals, surviving Taylor rows) in each (degree, offset)."""
    groups = defaultdict(int)
    for (i, j), h in heights.items():
        require(min(i, j, h, m) >= 0, "negative parameter")
        for offset in range(i, min(i + h, m)):
            groups[i + j, offset] += 1
    return sum(min(count, m - offset) for (_, offset), count in groups.items())


def actual_rank(heights, m, prime=None):
    """Expand t^a H^i Y^j under H=tY-t^2V, then Gaussian eliminate."""
    columns = []
    for (i, j), h in sorted(heights.items()):
        for a in range(h):
            column = {}
            for r in range(i + 1):
                power = a + i + r
                if power < m:
                    column[power, i + j - r, r] = (-1) ** r * comb(i, r)
            columns.append(column)
    keys = sorted(set().union(*(set(c) for c in columns))) if columns else []
    return rank([[c.get(key, 0) for c in columns] for key in keys], prime)


def capped_basis_rank(heights, m, cap):
    return sum(min(h, max(0, m - i - min(i, cap - j))) for (i, j), h in heights.items())


def compatible(heights, cap):
    if any(h and j > cap for (i, j), h in heights.items()):
        return False
    for (i, j), h in heights.items():
        if h:
            for r in range(1, min(i, cap - j) + 1):
                if heights.get((i - r, j + r), 0) < h + r:
                    return False
    return True


def verify():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    checked = 0
    # Exhaust every assignment of heights 0,1,2 to the complete degree-two triangle.
    support = [(i, j) for i in range(3) for j in range(3 - i)]
    for hs in product(range(3), repeat=len(support)):
        h = dict(zip(support, hs))
        for m in range(1, 6):
            predicted = interval_rank(h, m)
            for p in (None, 5, 101):
                require(actual_rank(h, m, p) == predicted, ("rank mismatch", h, m, p))
            checked += 1
    # Arbitrary holes and larger heights, deterministic without a random generator.
    for seed in range(200):
        h = {
            (i, j): (seed * 17 + i * 13 + j * 7 + i * j) % 5
            for i in range(7)
            for j in range(4)
            if (seed + i + 2 * j) % 4
        }
        m = 1 + seed % 10
        require(actual_rank(h, m, 101) == interval_rank(h, m), ("larger rank", seed))
        checked += 1
    weighted = 0
    for D, L, cap, m in product(range(2, 6), range(1, 22), range(4), range(1, 9)):
        h = {
            (i, j): max(0, L - D * i - (D - 1) * j)
            for i in range(L // D + 1)
            for j in range(cap + 1)
        }
        require(compatible(h, cap), ("weighted flag", D, L, cap))
        require(
            interval_rank(h, m) == capped_basis_rank(h, m, cap),
            ("nested rank", D, L, cap, m),
        )
        weighted += 1
    for D, L, cap, m in ((2, 10, 3, 7), (3, 13, 2, 8), (2, 9, 1, 6), (4, 17, 3, 8)):
        h = {
            (i, j): max(0, L - D * i - (D - 1) * j)
            for i in range(L // D + 1)
            for j in range(cap + 1)
        }
        for prime in (2, 3):
            require(
                actual_rank(h, m, prime) == capped_basis_rank(h, m, cap),
                "characteristic-free compatible flag",
            )
    # Missing promoted columns make a naive finite-height substitution invalid.
    bad = {(2, 0): 1, (1, 1): 0}
    require(not compatible(bad, 1), "counterexample must violate the flag")
    require(
        (interval_rank(bad, 3), actual_rank(bad, 3), capped_basis_rank(bad, 3, 1))
        == (1, 1, 0),
        "missing-column counterexample",
    )
    good = {(2, 0): 1, (1, 1): 2}
    require(compatible(good, 1), "compatible repair")
    require(
        (interval_rank(good, 3), actual_rank(good, 3), capped_basis_rank(good, 3, 1))
        == (2, 2, 2),
        "repaired flag rank",
    )
    # Characteristic > the largest ordinate exponent is essential for arbitrary supports.
    small = {(0, 2): 4, (2, 0): 2}
    require(
        interval_rank(small, 4) == 5 and actual_rank(small, 4) == 5,
        "characteristic-zero control",
    )
    require(actual_rank(small, 4, 2) == 4, "small-characteristic obstruction")
    finite = {(i, j): max(0, 4 - 2 * i - j) for i in range(3) for j in range(2)}
    full = sum(max(0, 3 - i - min(i, 1 - j)) for (i, j), h in finite.items() if h)
    require(
        full == 9 and interval_rank(finite, 3) == actual_rank(finite, 3) == 8,
        "strict compatible finite-height saving",
    )
    # Hertner's published worked local count, recomputed without external code.
    K, T, m, cap = 2**17, 2**18 - 77070, 14, 3
    h = {
        (i, j): max(0, m * T - (K - 1) * i - (K - 2) * j)
        for j in range(cap + 1)
        for i in range((m * T) // (K - 1) + 1)
    }
    require(interval_rank(h, m) == 350, "worked first-order baseline")
    print("PASS arbitrary-height rank instances:", checked)
    print("PASS compatible weighted flags:", weighted)
    print(
        "PASS strict finite-height saving 9 to 8; two counterexamples; GU1 baseline 350"
    )


if __name__ == "__main__":
    verify()
