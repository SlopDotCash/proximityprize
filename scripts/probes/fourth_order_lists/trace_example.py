"""Check the genuine (23,11,2) trace example by exact sparse arithmetic."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("Enable assertions to check the counterexample")
t = F(23, 3)


def choose(a, i):
    return prod(a - j for j in range(i)) / F(factorial(i))


def monomial(i, c=1):
    return {tuple(i): F(c)}


one = monomial([0] * 5)


def add(*terms):
    v = defaultdict(F)
    for u in terms:
        for e, a in u.items():
            v[e] += a
    return {e: x for e, x in v.items() if x}


def mul(*args):
    out = one
    for u in args:
        out = add(
            *(
                monomial([i + j for i, j in zip(e, f, strict=True)], a * b)
                for e, a in out.items()
                for f, b in u.items()
            )
        )
    return out


def slot(e, i):
    return {(*a[:4], 0): x for a, x in e.items() if a[4] == i}


def L(i):
    result = []
    for j in range(1, i + 1):
        for terms in product(range(1, i + 1), repeat=j):
            if sum(terms) == i:
                result.append(
                    monomial(
                        [i - j] + [terms.count(r) for r in range(1, 5)], choose(t, j)
                    )
                )
    return add(*result)


p, q = L(3), L(4)
H = add(mul(monomial((12, 0, 0, 0, 0)), p, q, q), monomial([0] * 5, -1))
assert (
    max(map(sum, H)) == 23 and max(sum(i * r for i, r in enumerate(e)) for e in H) == 11
)
assert max(a[-1] for a in H) == 2
c, b, a = (slot(H, j) for j in range(3))
T = add(mul(b, b), mul(monomial([0] * 5, -4), a, c))
assert T == mul(monomial([18, 0, 0, 0, 0], 4 * t * t), p)
print("L3", p, "L4", q, "number of terms", len(H))
for j in (2, 3, 4):
    coeff = choose(F(-1, 12), j) * 6**j + F(1, 2) * choose(F(-1, 12), j - 1) * 6 ** (
        j - 1
    )
    seq = [coeff * (-6) ** i * comb(i + j - 1, j - 1) for i in range(64)]
    for i in range(j, len(seq)):
        assert sum(comb(j, r) * 6**r * seq[i - r] for r in range(j + 1)) == 0
    print("I", j, "coefficient", coeff, "recurrence order", j)
