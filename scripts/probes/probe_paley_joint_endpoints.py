"""Check the five-site normalization and the joint Legendre trace calculation."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

import itertools
from fractions import Fraction
from math import comb, isqrt


def legendre_data(p):
    chi = [0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)
           for a in range(p)]
    return {x: -sum(chi[t * (t - 1) * (t - x) % p] for t in range(p))
            for x in range(2, p)}


def chebyshev_even(trace, p, order):
    """Return p^j U_{2j}(trace/(2 sqrt p)) at j=order."""
    a, b = 1, trace
    for _ in range(2 * order):
        a, b = b, trace * b - p * a
    return a


def expansion(s):
    numerators = [comb(2*s, s-j) - (comb(2*s, s-j-1) if j < s else 0)
                  for j in range(s+1)]
    assert min(numerators) >= 0
    assert sum((2*j+1) * b for j, b in enumerate(numerators)) == 4**s
    return numerators


def check_prime(p):
    tr = legendre_data(p)
    checks = 0
    values = {t: [chebyshev_even(a, p, j) for j in range(5)] for t, a in tr.items()}
    for s in range(1, 5):
        coeffs = expansion(s)
        for t, a in tr.items():
            assert sum(c * values[t][j] * p**(s-j)
                       for j, c in enumerate(coeffs)) == a**(2*s)
    for x in tr:
        labels = []
        for y in tr:
            if y == x:
                continue
            row = (y, y * pow(x, -1, p) % p,
                   (y-1) * pow(x-1, -1, p) % p,
                   x * (y-1) * pow((x-1)*y, -1, p) % p)
            # Normalize each of the four triples of pins to infinity, zero, one.
            def bracket(a, b):
                if a is None:
                    return 1
                return -1 if b is None else a-b

            for (a, b, c), t in zip(itertools.combinations([None, 0, 1, x], 3), row):
                z = bracket(y, b) * bracket(c, a)
                den = bracket(y, a) * bracket(c, b)
                assert z * pow(den, -1, p) % p == t
                assert tr[t]**2 == tr[1-t+p]**2 == tr[pow(t, -1, p)]**2
            labels.append(row)
        assert len(labels) == p-3
        for js in itertools.product(range(3), repeat=4):
            if not any(js):
                continue
            total = sum(values[a][js[0]] * values[b][js[1]] *
                        values[c][js[2]] * values[d][js[3]] for a, b, c, d in labels)
            rank = 1
            for j in js:
                rank *= 2*j+1
            assert abs(total) <= isqrt(4 * p**(2*sum(js)+1) * rank**2)
            checks += 1
    return checks


if __name__ == "__main__":
    # Equate the exponents of the two error terms with zero.
    assert Fraction(23, 30) / Fraction(38, 15) == Fraction(23, 76)
    assert Fraction(3, 2) / Fraction(14, 3) == Fraction(9, 28)
    assert Fraction(2, 3) / Fraction(14, 3) == Fraction(1, 7)
    print(sum(check_prime(p) for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 43, 71, 101)),
          "nonconstant joint trace checks passed")
