"""Conditional charges for one equation, plus small Euler and coefficient checks."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

import json
from fractions import Fraction
from math import ceil, comb, factorial, prod

if __package__:
    from .repeated_derivatives import BLS, N
else:
    from repeated_derivatives import BLS, N

D = N // 2 - 1
A = N - 524287967 + 1
B0 = Fraction(D * N, A)
R = Fraction(N - D, A - D)


def uniform(d, u, harmonic):
    """Use the exact harmonic tail or an upper bound on it."""
    return B0**u / factorial(u - 1) * (d * harmonic + u * R / B0)


def late(d, r, length):
    assert 1 <= length <= D - r
    return d * B0**r / prod(range(length, length + r))


def check_products():
    """Multiply the bidegrees modulo U^2, independently of the closed forms."""

    def direct(d, weights, u):
        # Pair = coefficients of V^j and U V^(j-1) after j factors.
        a, b = 1, 0
        for w in weights:
            a, b = a * w, b * w + a * d
        for _ in range(u):
            a, b = a * B0, b * B0 + a * R
        return b / factorial(len(weights) + u - 1)

    d = 17
    for degree in range(2, 13):
        assert direct(d, range(degree + 1), 0) == d
        for u in range(1, degree + 1):
            weights = range(u, degree + 1)
            harmonic = sum(Fraction(1, i) for i in weights)
            assert direct(d, weights, u) == uniform(d, u, harmonic)
            for length in range(1, degree - u + 1):
                weights = [*range(length), *range(length + u, degree + 1)]
                assert direct(d, weights, u) == late(d, u, length)


def charges():
    assert N == 2**30 and A == 549453858 and 1 <= D < A <= N
    # H_D <= 1 + log D < 22 using exp(7/10) > 2.
    assert sum(Fraction(7, 10) ** i / factorial(i) for i in range(5)) > 2
    assert D < 2**29 and 1 + 29 * Fraction(7, 10) < 22
    small = []
    for d, u in ((1000000, 3), (32, 4), (128, 4)):
        bound = uniform(d, u, 22)
        assert (bound <= BLS) == (d != 128)
        small.append({"d": d, "u": u, "ceiling": ceil(bound), "fits": bound <= BLS})
    # The 27 blocks [2^j, 2^(j+1)) for j=2,...,28 each contribute > 1/2.
    assert D == 2**29 - 1 and uniform(128, 4, Fraction(27, 2)) > BLS

    prefixes = []
    for percent in (26, 27, 28, 30):
        length = (percent * D + 99) // 100
        bound = late(1000, 41, length)
        assert (bound <= BLS) == (percent >= 28)
        prefixes.append(
            {
                "percent": percent,
                "length": length,
                "ceiling": ceil(bound),
                "fits": bound <= BLS,
            }
        )
    return {
        "agreements": A,
        "degree": D,
        "minimum_budget": BLS,
        "uniform": small,
        "order_41_degree_1000": prefixes,
    }


# Ascending coefficient lists over the integers, with [] for the zero polynomial.
def trim(p):
    while p and not p[-1]:
        p.pop()
    return p


def add(*terms):
    result = [0] * max(map(len, terms))
    for term in terms:
        for i, x in enumerate(term):
            result[i] += x
    return trim(result)


def multiply(p, q):
    if not p or not q:
        return []
    result = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            result[i + j] += x * y
    return trim(result)


def scale(c, p):
    return trim([c * x for x in p])


def derivative(p):
    return [i * p[i] for i in range(1, len(p))]


def hasse(p, a, j):
    return sum(p[i] * comb(i, j) * a ** (i - j) for i in range(j, len(p)))


def euler_example(degree, hits, r):
    """Build the operator after clearing each successive denominator."""
    assert 2 <= r <= degree and hits - degree >= r
    P = [1]
    for a in range(1, hits + 1):
        P = multiply(P, [-a, 1])
    XP = [0] + P
    row = [[1]]
    for j in range(r):
        # Apply the next Euler factor to the current numerator / P^(j+1).
        factor = add(scale(-j - 1, [0] + derivative(P)), scale(hits - degree + j, P))
        old = row + [[]]
        row = []
        for i, slot in enumerate(old):
            change = derivative(slot)
            if i:
                change = add(change, scale(i, old[i - 1]))
            row.append(add(multiply(XP, change), multiply(factor, slot)))

    delta = r * hits + degree
    assert max(len(u) - 1 + degree - i for i, u in enumerate(row)) == delta
    quadratic = [1]
    for _ in range(r - 1):
        quadratic = multiply(quadratic, P)
    assert len(quadratic) - 1 + 2 * degree <= delta - r
    assert row[-1] == scale(
        factorial(r), multiply([0] * r + [1], multiply(quadratic, P))
    )
    for a in range(1, hits + 1):
        assert hasse(row[0], a, 0) != 0 and hasse(row[-1], a, r) != 0
        assert all(hasse(slot, a, 0) == 0 for slot in row[1:])
        assert all(hasse(quadratic, a, j) == 0 for j in range(r - 1))
        for i, slot in enumerate(row):
            forward = add(multiply([-a, 1], slot), row[i + 1] if i < r else [])
            assert all(hasse(forward, a, j) == 0 for j in range(r + 1))
    missing = []
    for m in range(degree + 1):
        value = add(
            *(scale(comb(m, i), [0] * (m - i) + row[i]) for i in range(min(m, r) + 1))
        )
        assert len(value) - 1 <= delta - r
        lead = hasse(value, 0, r * hits + m)
        assert lead == prod(m - degree + j for j in range(r))
        if lead == 0:
            missing.append(m)
    assert missing == list(range(degree - r + 1, degree + 1))
    assert delta + hits - degree + r - (r + 1) * hits == len(missing)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_products()
    for r in range(2, 7):
        euler_example(8, 15, r)
    print(json.dumps(charges(), sort_keys=True))


if __name__ == "__main__":
    main()
