"""Exact finite checks for the dilation-closure argument. Run Python 3.11+ with -B."""

from itertools import combinations, product
from math import isqrt


def project(n):
    # Opposite pairs in a length 2n cyclic sign sequence, divided by two.
    # At order 36 the resulting vector has support 9 and negative count 3.
    assert n == 18
    mask = (1 << n) - 1

    def rot(v, j):
        return (v >> j) | ((v << (n - j)) & mask)

    checked = survivors = supports = 0
    for sites in combinations(range(n), 9):
        supports += 1
        b = sum(1 << i for i in sites)
        overlaps = [b & rot(b, j) for j in range(1, n)]
        if any(v.bit_count() % 2 for v in overlaps):
            continue
        for minus in combinations(sites, 3):
            checked += 1
            z = sum(1 << i for i in minus)
            if all(
                v.bit_count() == 2 * (v & (z ^ rot(z, j))).bit_count()
                for j, v in enumerate(overlaps, 1)
            ):
                survivors += 1
    assert supports == 48620 and survivors == 0
    return supports, checked, survivors


def shifts(k, eta):
    ans = 0
    for v in product((-1, 1), repeat=k):
        if all(
            sum(v[i] * v[(i + j) % k] * eta ** ((i + j) // k) for i in range(k)) == 0
            for j in range(1, k)
        ):
            ans += 1
    return ans


def mul(A, B, p):
    return {a * b % p for a in A for b in B}


def group(p, a):
    H = {1}
    x = a
    while x not in H:
        H.add(x)
        x = x * a % p
    return frozenset(H)


def closure(p, H):
    F = range(1, p)
    count = proper = 0
    for n in range(1, p):
        for sites in combinations(F, n):
            Y = set(sites)
            D = {d for d in H if mul([d], Y, p) & Y}
            Z = mul(D, Y, p)
            if len(Z) >= 2 * len(Y):
                continue
            count += 1
            proper += 1 < len(D) < len(H)
            assert 1 in D and mul(D, D, p) == D
            images = {frozenset(mul([t], Z, p)) for t in H}
            assert len(images) * len(D) == len(H)
            assert len(set().union(*images)) == len(images) * len(Z)
            assert len({frozenset(mul(H, [x], p)) for x in Y}) * len(D) == len(Z)
    return count, proper


def moments(p, H):
    squares = {x * x % p for x in range(1, p)}
    h = len(H)
    rows = [
        [0 if x == y else (1 if (x - y) % p in squares else -1) for x in H]
        for y in range(p)
    ]
    gram = [sum(a * b for a, b in zip(r, s)) for r in rows for s in rows]
    for j, pairings in ((2, 3), (3, 15)):
        total = sum(z ** (2 * j) for z in gram)
        c = 2 * j - 2
        rest = total - pairings * p * p * h**j - (c * c * p + 1) * h ** (2 * j)
        assert rest <= 0 or rest**2 <= 4 * c * c * p * h ** (4 * j)
    # Fourth moment of one arbitrary signed response for all small signs.
    samples = 0
    if h <= 9:
        for v in product((-1, 1), repeat=h):
            S = sum(sum(a * b for a, b in zip(r, v)) ** 4 for r in rows)
            rest = S - 3 * p * h * h - h**4
            assert rest <= 0 or rest**2 <= 4 * p * h**8
            samples += 1
    return samples


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    print("order 36: supports, signs after parity, survivors", project(18))
    small = {(k, e): shifts(k, e) for k in range(1, 13) for e in (1, -1)}
    assert {k for k in small if small[k]} == {(1, -1), (1, 1), (2, -1), (4, 1)}
    print("nonempty small shift tests", {k: v for k, v in small.items() if v})
    n = m = C = J = 0
    for p in range(3, 104, 2):
        if any(p % d == 0 for d in range(2, isqrt(p) + 1)):
            continue
        for H in {group(p, a) for a in range(1, p)}:
            if p <= 13:
                c, j = closure(p, H)
                C += c
                J += j
            n += 1
            m += moments(p, H)
    print("closures, with proper nontrivial subgroup", C, J)
    print("pair moments, signed fourth moments", 2 * n, m)
