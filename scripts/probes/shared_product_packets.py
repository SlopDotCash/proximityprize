"""Exact bounds and a quadratic finite control for shared-product-packets.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product, zip_longest
from math import isqrt

if __package__:
    from . import list_pair_tails as tails
else:
    import list_pair_tails as tails

N, B = tails.base.N, tails.base.B
DEGREES = {2: 573050682, 4: 149456430, 8: 39748217, 16: 9937054}
# Lower bound on mean multiplier degree outside identity, then translation caps.
EXCEPTIONS = {4: (43553780, 4, 4), 8: (12781679, 9, 11), 16: (3491740, 17, 24)}


def degree_test(q, A, D):
    """Compare nJ to (2(A-D)+sqrt(2)D)^2 without rounding sqrt(2)."""
    radical = 32 * (A - D) ** 2 * D**2
    root = isqrt(radical)
    assert D < A < N and root**2 < radical < (root + 1) ** 2
    limit = (4 * (A - D) ** 2 + 2 * D**2 + root) // N
    assert limit == DEGREES[q]
    print(q, A, "degree limit", limit)
    if q == 2:
        assert D <= limit
        m = 15
        slope = F(222, 11)
        assert slope > 14
        for k in range(m + 1):
            assert k * (k - 1) >= slope * k - 112
            assert 2 * k * (k - 1) >= 28 * k - 112
        margin = m * (2 * slope * (A - D) + 28 * D) - 112 * N - m * (m - 1) * D
        assert margin > 0
        print("15 distinct-member representations excluded by", margin)


def translations(q, A, D):
    _, _, threshold, d, _, _ = tails.CASES[q]
    lower, constant_cap, cap = EXCEPTIONS[q]
    z = F(A, N)
    delta = F("0.58578644")
    assert (2 - delta) ** 2 < 2 and 0 < delta < 1
    assert (2 - delta * (1 + z)) ** 2 >= 2 * delta * z * (2 - delta * z)
    credit = N * (2 * z - delta * z * z) ** 2
    remaining = B + 1 - N // A
    needed = credit - 4 * A * F(threshold) - F(2 * A, remaining)
    assert 0 < lower < D and 2 * lower - F(lower**2, D) < needed
    h = lower * F(remaining, B + 1) ** 2 - F(2 * D, B + 1)
    universe = D - N * z * z + F(A - D, B + 1)
    overlap = (F(1, 2) + 2 * F(1, 7)) * d
    assert 0 < overlap < h < universe and h * h > universe * overlap
    assert universe // h == constant_cap
    assert universe * (h - overlap) // (h * h - universe * overlap) == cap
    print("threshold", threshold, "constant cap", constant_cap, "degree", d, "cap", cap)


def allocations():
    """Exhaust disjoint group sizes, in units of one ordered pair."""

    def share(t, u):
        return t * t - max(0, t - u) ** 2

    examples = 0
    sharp = []
    for size in range(1, 21):
        for t in range(size + 1):
            for u in range(size - t + 1):
                left = share(t, u)
                assert 0 <= left <= t * t
                assert left + share(u, t) == 2 * t * u <= F(size**2, 2)
                for v in range(size - t - u + 1):
                    # Prefix and suffix in each atom of the shared square.
                    suffix_start = t * t - share(t, v)
                    overlap = max(0, left - suffix_start)
                    assert 7 * overlap <= size**2
                    if 7 * overlap == size**2:
                        sharp.append((size, t, u, v, overlap))
                    examples += 1
    assert sharp == [(7, 3, 2, 2, 7), (14, 6, 4, 4, 28)]
    print("group triples and sharp cases", examples, sharp)


def finite():
    """All nonconstant polynomials of degree at most two over F5, anchors ±sqrt(2)."""
    p = 5
    assert all((x * x - 2) % p for x in range(p))

    def trim(coeffs):
        row = [a % p for a in coeffs]
        while row and not row[-1]:
            row.pop()
        return tuple(row)

    def add(a, b):
        return trim(x + y for x, y in zip_longest(a, b, fillvalue=0))

    def mul(a, b):
        row = [0] * (len(a) + len(b))
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                row[i + j] += x * y
        return trim(row)

    def divide(a, b):
        assert b
        q = ()
        while len(a) >= len(b):
            term = (0,) * (len(a) - len(b)) + (a[-1] * pow(b[-1], -1, p) % p,)
            q = add(q, term)
            a = add(a, mul(term, tuple(-x for x in b)))
        return q, a

    def jet(a, x):
        value = slope = 0
        for c in reversed(a):
            slope, value = (slope * x + value) % p, (value * x + c) % p
        return value, slope

    words = [trim(w) for w in product(range(p), repeat=3) if any(w[1:])]
    groups = defaultdict(list)
    values = doubles = overlaps = 0
    for f, g in combinations_with_replacement(words, 2):
        a, b = add(f, g), add(mul(f, g), (2,))
        if not a:
            continue
        u, v = a, b
        while v:
            u, v = v, divide(u, v)[1]
        h = mul(u, (b[-1] * pow(u[-1], -1, p),))
        num, r = divide(a, h)
        den, s = divide(b, h)
        assert not r and not s and den[-1] == 1
        groups[num, den].append((f, g, h))
        for x in range(p):
            marks = {jet(f, x)[0], jet(g, x)[0]}
            for y in marks:
                h0, h1 = jet(h, x)
                c0, c1 = jet(add(den, mul((-y,), num)), x)
                assert c0 and (h0 * c0 + y * y - 2) % p == 0
                values += 1
                if len(marks) == 1:
                    assert (h1 * c0 + h0 * c1) % p == 0
                    doubles += 1
    for (num, den), rows in groups.items():
        for (f, g, h), (u, v, k) in combinations(rows, 2):
            diff = add(h, tuple(-x for x in k))
            assert diff
            common = 0
            for x in range(p):
                left = jet(f, x)[0], jet(g, x)[0]
                right = jet(u, x)[0], jet(v, x)[0]
                if set(left) & set(right):
                    assert sorted(left) == sorted(right)
                    common += 2 if left[0] == left[1] else 1
            assert common <= len(diff) - 1 <= min(3 - len(num), 5 - len(den))
            overlaps += 1
    maximum = max(map(len, groups.values()))
    assert (values, doubles, overlaps, maximum) == (64560, 7440, 540, 4)
    print(
        "F5 values, derivatives, overlaps, maximum", values, doubles, overlaps, maximum
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    assert N == 2**30 and B == 154095187621958656428822154526901524485
    assert {q for q, *_ in tails.base.ROWS} == DEGREES.keys()
    for rate, errors, *_ in tails.base.ROWS:
        degree_test(rate, N - errors, N // rate - 1)
        if rate != 2:
            translations(rate, N - errors, N // rate - 1)
    allocations()
    finite()
