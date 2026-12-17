"""Exact arithmetic for the four-moment count on 512 labels.

Uses no numerical approximations in the bounds. The exhaustive smaller
experiment indexes the two possible halves of a 32-label instance separately.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import Random

P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = P // 2**128


def check(ok):
    if not ok:
        raise AssertionError("octet inequality failed")


def numerical():
    check(244**32 < 2**254 < P)
    check(244 // (244 - 2 * 68) == 2 and 244 // (244 - 2 * 120) == 61)
    check(4 * 60 < 244)
    check(max(b * (68 - 10*b) for b in range(5)) <= 120)
    check(2 * (68 - 4*2) <= 120)

    # F_j by direct enumeration of all subsets of a single octet.
    q, z = F(81, 100), F(1, 5)
    block = Counter()
    for mask in range(256):
        diff = (mask & 15).bit_count() - (mask >> 4).bit_count()
        block[diff] += z**mask.bit_count()
    for j in range(-4, 5):
        check(block[j] == sum(comb(4, i)*comb(4, i-j)*z**(2*i-j)
                              for i in range(5) if 0 <= i-j <= 4))
        check(block[j] <= F(17, 10) * q**(2*j*j))
    check(2 * (q**4 + q**9 + q**16) < F(5, 4))
    check(2 * (q**9 + q**16) < F(37, 100))
    records = sum(comb(64, i) * 6 * F(5, 4)**(i-1) for i in range(1, 5))
    records += sum(comb(64, i) * 4 * F(37, 100)**(i-1) for i in range(5, 11))
    check(records < 160000000)
    check(1 + 61 * (q**61 + 160000000 * q**121) < F(11, 10))
    single = 2 * F(11, 10) * z**-34 * F(17, 10)**32 * (1 + z**4)**64
    check(sum(comb(64, j)*z**(4*j) for j in range(65)) == (1 + z**4)**64)
    check(single < 2**105 and single * 2**22 < F(915, 1000) * B)
    print("Floor of the one-tuple upper bound:", int(single))
    print("Floor with 2^22 target tuples:", int(single * 2**22))
    small_side = 4 * sum(comb(256, i) for i in range(7))
    improved = int(single)//2 + small_side
    check(improved == 16794788232242491803203531620447)
    check(improved * 2**23 < F(915, 1000) * B)
    check(comb(63, 8) == 3872894697)
    print("Improved bound per tuple:", improved)
    print("Improved bound for 2^23 tuples:", improved * 2**23)
    print("Minimum budget:", B)


def roots(n):
    for a in range(2, 100):
        z = pow(a, (P-1)//n, P)
        if pow(z, n//2, P) == P-1:
            return [pow(z, i, P) for i in range(n)]
    raise AssertionError("root not found")


def moments(table, subset):
    return tuple(sum(table[j][i] for i in subset) % P for j in range(4))


def decompose(n, subset):
    full = {i for i in range(n//8)
            if all(x in subset for x in range(i, n, n//8))}
    core = {i for i in subset if i % (n//8) not in full}
    signed = [0]*(n//8)
    for i in core:
        signed[i % (n//8)] += (-1)**(i//(n//8))
    return core, full, tuple(signed)


def exercise():
    for n in (32, 512):
        labels = roots(n)
        table = [[pow(x, j, P) for x in labels] for j in range(1, 5)]
        if n == 32:
            for parity in range(2):
                seen = {}
                half = range(parity, n, 2)
                for size in range(17):
                    for part in combinations(half, size):
                        core, _, _ = decompose(n, set(part))
                        v = moments(table, part)
                        check(moments(table, core) == v)
                        check(seen.setdefault(v, core) == core)
                print("32 labels, parity", parity, "distinct cores", len(seen))
            continue

        rng = Random(51268)
        for rep in range(512):
            forced = rng.sample(range(64), rep % 9)
            sites = {i for b in forced for i in range(b, n, 64)}
            sites.update(rng.sample(sorted(set(range(n))-sites), 68-len(sites)))
            core, full, signed = decompose(n, sites)
            check(len(core) + 8*len(full) == 68)
            check(sum(map(abs, signed)) <= 68 and max(map(abs, signed)) <= 4)
            v = moments(table, sites)
            check(v == moments(table, core))
            check(v[-1] == sum(t*table[-1][i] for i, t in enumerate(signed)) % P)
            coefficients = [1]
            for i in sites:
                x = labels[i]
                coefficients = [(a-x*b) % P for a, b in
                                zip(coefficients+[0], [0]+coefficients)][:5]
            for j in range(1, 5):
                check((j*coefficients[j] +
                       sum(coefficients[j-r]*v[r-1] for r in range(1, j+1))) % P == 0)
        print("512 labels, 512 sampled decompositions and all four Newton identities passed")


if __name__ == "__main__":
    numerical()
    exercise()
