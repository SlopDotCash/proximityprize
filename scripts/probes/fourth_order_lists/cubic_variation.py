"""Check the forward displacements termwise in cubic-variation.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import product
from math import comb, prod


def wt(alpha):
    return sum(i * a for i, a in enumerate(alpha))


def check(r, expected):
    # The coefficient of each base monomial Y^(alpha-beta) in [V^r].
    count = 0
    top = set()
    for a in product(range(13), range(9), range(5), range(3), range(3)):
        if sum(a) > 12 or wt(a) > 8:
            continue
        for b in product(*(range(x + 1) for x in a)):
            if sum(b) != r:
                continue
            count += 1
            p = wt(b)
            l = r - b[0]
            c = prod(comb(i, j) for i, j in zip(a, b, strict=True))
            # delta Y_0=T, delta Y_i=z^(i-1)(1+Tz).
            # The keys in q record (z degree,T degree).
            q = {(p - l + j, b[0] + j): c * comb(l, j) for j in range(l + 1)}
            assert all(0 <= i <= 8 and j >= 0 for i, j in q)
            assert {j: v for (i, j), v in q.items() if i == 8} == (
                {r: c} if p == 8 else {}
            )
            if p == 8:
                top.add(b)
                assert all(a[j] == b[j] for j in range(1, 5))
                assert c == comb(a[0], b[0])
            # T^8 q(-1/T) = T^(8+r) [Y0-shift of Hasse order r].
            at = Counter()
            for (i, j), v in q.items():
                at[8 + j - i] += (-1) ** i * v
            assert {j: v for j, v in at.items() if v} == ({8 + r: c} if l == 0 else {})
    print("order", r, "summands", count, "top", sorted(top))
    assert count == expected
    return top


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert check(2, 2032) == {(0, 0, 0, 0, 2)}
    assert check(3, 2342) == {
        (1, 0, 0, 0, 2),
        (0, 1, 0, 1, 1),
        (0, 0, 2, 0, 1),
        (0, 0, 1, 2, 0),
    }
