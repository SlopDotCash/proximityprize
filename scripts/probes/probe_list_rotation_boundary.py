"""Exact checks for the rotation-boundary theorem at eighth rate."""

from itertools import combinations
from math import comb
from random import Random

from probe_list_octet_moments import B, P, check, roots


def numerical():
    r = 2**21
    improved = 16794788232242491803203531620447
    check(B // improved == 9175178)
    medium = 2 * sum(comb(64, j) * sum(comb(128, i) for i in range(18-2*j))
                     for j in range(9))
    large = sum(comb(128, i) for i in range(18))
    check(medium == 4603035740954477637282 and medium < 2**72)
    check(large < 2**70)
    total = 2**19*improved + 2**29 * 2**72
    check(1000*total < 58*B)
    one_sum = 2*sum(comb(256, i) for i in range(18))
    alternative = 2*sum(comb(128, j)*sum(comb(128, i) for i in range(18-j))
                        for j in range(18))
    check(one_sum == alternative < 2**88)
    check((2**20 * 2**88 + 2**29 * 2**70) * 400000 < B)
    print("One-sum count on 256 labels:", one_sum)
    print("Upper count over the inverse pairs:", total)
    print("Minimum sponsor budget:", B)

    # The common-reference example. One interval-free estimate works
    # for all rotations. It suffices to use 1024 in the exponential.
    check(comb(62, 8) == 3381098545)
    check(25 * 100 < 81 * 32)
    check(40 * 13**8 < 9 * 16**8)
    check((16+32*r) * (16*r+1) * 9**1024 < 10**1024 and r >= 1024)
    print("The common-reference example has", comb(62, 8), "messages")

    # Cells on the 512 orbits in the explicit example. The first eight
    # entries represent a reserved octet and the next 64 a chosen union.
    counts = [r//2+8]*8 + [r-1]*64 + [0]*440
    check(sum(counts) == 68*r)
    check(max(counts) < r and sum(sorted(counts)[-68:]) == 66*r-32)
    check(sum(0 < a < r for a in counts) == 72 <= 2*r-64-504)
    check(60*r + 64 < 64*r and comb(63, 8) + 1 < P)
    print("Example:", comb(63, 8), "messages with", sum(counts),
          "hits each and", 68*r-sum(sorted(counts)[-68:]), "best-selector omissions")


def boundaries():
    # Compare the multiplicity sum with the boundary norm for every pair,
    # including non-disjoint pairs, in two independently rotated cycles.
    n = 10
    cases = 0
    for size in (4, 5):
        masks = [tuple(int(i in s) for i in range(n)) for s in combinations(range(n), size)]
        for f, g in combinations(masks, 2):
            u, v = f[2:]+f[:2], g[2:]+g[:2]
            orders = sum(min(c+b, a+d) for a, b, c, d in zip(f, g, u, v))
            change = sum(abs((c-a)-(d-b)) for a, b, c, d in zip(f, g, u, v))
            check(2*orders == 4*size-change)
            cases += 1
    print("Boundary identities:", cases)


def quotient():
    # Work directly on the labels of the BLS scalar field. Outside the
    # exceptional sites every message difference from the word factors
    # into the common Q and the chosen locator. Test the latter at all labels.
    labels = roots(512)
    rng = Random(680021)
    for _ in range(64):
        chosen = set(rng.sample(range(1, 64), 8))
        # The eight elements of a block have one common eighth power.
        a = [pow(labels[i], 8, P) for i in chosen]
        for index, y in enumerate(labels):
            value = 1
            for root in a:
                value = value * (pow(y, 8, P)-root) % P
            check((value == 0) == (index % 64 in chosen))
    print("64 quotient locators tested against every one of 512 labels")


if __name__ == "__main__":
    numerical()
    boundaries()
    quotient()
