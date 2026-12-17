#!/usr/bin/env python3
"""Exact controls for list-cyclic-inverse.md. No external dependencies."""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations


def check(test):
    if not test:
        raise ArithmeticError("cyclic inverse check failed")


@lru_cache(None)
def branching(m):
    check(m > 1 and m % 2 == 1)
    b = 2
    while b % m not in (1, m - 1):
        b *= 2
    return b if b % m == 1 else -b


def signature(n, q, m, selection):
    """Retain the partial q-fibres, paths on the full ones and signed phase."""
    size = n // q
    full = set()
    partial = []
    for j in range(1, size):
        slots = tuple(i in selection for i in range(j, n, size))
        if all(slots):
            full.add(j)
        elif any(slots):
            partial.append((j, slots))
    step = branching(m)
    phase = 0
    paths = []
    for j in range(1, size):
        v, at = 0, j
        while at:
            v += at in full
            at = (at * step) % size
        if j % step:
            paths.append(v)
        elif step < 0:
            phase += j * v
    return len(selection), tuple(partial), tuple(paths), phase % size


def locator(points, modulus):
    a = [1]
    for x in points:
        a = [(b - x * c) % modulus for b, c in zip([0] + a, a + [0])]
    return a


def cyclic(a, length, modulus):
    return tuple(sum(a[i::length]) % modulus for i in range(length))


def classes(n):
    # Kronecker substitution. The coefficient l1-norm of every full
    # locator is at most 2^n, hence a difference cannot wrap at this base.
    base = 1 << (n + 3)
    modulus = base ** (n // 2) + 1
    roots = [pow(base, j, modulus) for j in range(n)]
    count = nontrivial = 0
    for t in range(n):
        by_value, by_signature = {}, {}
        for subset in combinations(range(1, n), t):
            a = locator((roots[j] for j in subset), modulus)
            selection = set(subset)
            for length in range(3, n):
                q = length & -length
                m = length // q
                if m == 1 or any(j % (n // q) == 0 for j in subset):
                    continue
                value = length, cyclic(a, length, modulus)
                sig = length, signature(n, q, m, selection)
                # Both directions, including the automatic value at zero.
                nontrivial += value in by_value
                check(by_value.setdefault(value, (sig, a[0])) == (sig, a[0]))
                check(by_signature.setdefault(sig, value) == value)
                count += 1
    print(f"N={n}: {count} locator/period pairs, {nontrivial} repeats beyond the first")
    return count, nontrivial


def punctured():
    n, m = 32, 7
    base = 1 << (n + 3)
    modulus = base ** (n // 2) + 1
    samples = []
    for signs in ((1, 7), (3, 5)):
        t = {j for j in range(1, n) if j % 8 and (j // (j & -j)) % 8 in signs}
        check(len(t) == 14)
        samples.append(locator((pow(base, j, modulus) for j in t), modulus))
    a, b = samples
    check(a[0] == b[0])
    remainder = cyclic([x - y for x, y in zip(a, b)], m, modulus)
    check(len(set(remainder)) == 1 and remainder[0] != 0)
    print("N=32, m=7: two size-14 locators agree at 0 and primitive roots only")


def modular(n, p, g, m):
    check(pow(g, n, p) == 1 and pow(g, n // 2, p) != 1)
    for t in range(m + 1, n):
        seen = {}
        for subset in combinations(range(1, n), t):
            a = locator((pow(g, j, p) for j in subset), p)
            label = a[0], cyclic(a, m, p)
            other = seen.setdefault(label, subset)
            if other != subset and signature(n, 1, m, other) != signature(n, 1, m, subset):
                print(f"F_{p}, N={n}, g={g}, m={m}: {other} and {subset}, {label}")
                return other, subset
    return None


def quintic():
    p, n, g = 97, 32, 28
    left = (1, 2, 7, 11, 17, 20, 22)
    right = tuple(n-j for j in left[::-1])
    check(pow(g, n//2, p) == p-1)
    check(signature(n,1,5,left)[1:3] != signature(n,1,5,right)[1:3])
    for s in (left, right):
        a = locator((pow(g,j,p) for j in s), p)
        check(a[0] == 1 and cyclic(a,5,p) == (51,85,51,62,62))
    print("F_97: different path counts with the same quintic and constant remainders")


if __name__ == "__main__":
    quintic()
    for size in (4, 8, 16):
        classes(size)
    punctured()
    for order in (3, 5, 7):
        if modular(16, 17, 3, order) is None:
            print(f"No example at N=16, p=17 and m={order}")
