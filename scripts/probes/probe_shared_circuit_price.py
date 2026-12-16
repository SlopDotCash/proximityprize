#!/usr/bin/env python3
"""Check shared-circuit counts, product classes and both length-128 prime examples."""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser, ArgumentTypeError
from itertools import combinations, product
from math import comb, gcd, isqrt, prod

D = 1 << 128
EARLY = (10819780320207331603745287061929999, 175865058349821587478617952204192862)
LATE = (362721682846507024174649526421147778, 23582666872052266206656578733667004799)
FIELDS = (
    (227, (11, 1567), 3, 164513378917352591946417012792190657140158783211921674142478353602468636),
    (233, (3, 11, 271), 7, 86717565654816881129941906585815126262331842258954516539842856103836826031),
)


def cap(n, k, t):
    """Weighted upper bound for the number of bad challenges at t hits."""
    assert 0 < k < t <= n
    e = n - t
    base = comb(n, k + 1)
    weight = comb(t, k + 1) + e * comb(t - 1, k)
    assert weight == (e + 1) * comb(t - 1, k) + comb(t - 1, k + 1)
    return (e + 1) * base // weight


def packing(n, t, k):
    """Recursive upper bound for lists by counting one site at a time."""
    bound = 1
    for i in reversed(range(k)):
        bound = bound * (n - i) // (t - i)
    return bound


def product_class(n, m):
    """Verify the dyadic order filter by a direct count of subset sums modulo n."""
    assert n > 0 and n & (n - 1) == 0 and 0 < m < n
    a = gcd(n, m)
    count, rem = divmod(sum(max(1, d // 2) * comb(n // d, m // d)
                            for d in range(1, a + 1) if a % d == 0), n)
    assert not rem
    ways = [[0] * n for _ in range(m + 1)]
    ways[0][0] = 1
    for site in range(n):
        for r in range(min(m, site + 1), 0, -1):
            for s, v in enumerate(ways[r - 1]):
                ways[r][(site + s) % n] += v
    assert sum(ways[m]) == comb(n, m)
    assert max(ways[m]) == ways[m][a // 2] == count
    return count


def tiny_check():
    """Every pair of received words on F5 at k=2, modulo affine codewords.

    Subtracting two interpolants makes both rows zero at 0 and 1. On a triple
    the second divided difference detects exactly the failure of affinity.
    Two rows can interpolate jointly precisely when all these tests vanish
    on the support for both rows.
    """
    p, n, k = 5, 5, 2
    sites = range(n)
    triples = tuple(combinations(sites, 3))
    supports = {t: [tuple(triples.index(c) for c in combinations(s, 3))
                    for s in combinations(sites, t)] for t in range(3, 6)}

    def checks(y):
        return tuple(((y[b] - y[a]) * (c - a) - (y[c] - y[a]) * (b - a)) % p
                     for a, b, c in triples)

    rows = [checks((0, 0) + y) for y in product(sites, repeat=n - k)]
    peak = [0] * 6
    for u, v in product(rows, repeat=2):
        for t, sets in supports.items():
            hits = {}
            for s in sets:
                j = next((j for j in s if v[j]), None)
                if j is None:
                    continue
                z = -u[j] * pow(v[j], -1, p) % p
                if all((u[i] + z * v[i]) % p == 0 for i in s):
                    hits.setdefault(z, s)
            e = n - t
            totals = [0] * len(triples)
            for s in hits.values():
                assert sum(bool(v[i]) for i in s) >= comb(t - 1, k)
                for i in s:
                    totals[i] += e + 1 if v[i] else 1
            assert max(totals) <= e + 1
            assert len(hits) <= cap(n, k, t)
            peak[t] = max(peak[t], len(hits))
    assert peak[3:] == [5, 2, 1]
    print("F5, k=2,", len(rows) ** 2, "normalised pairs, maxima", peak[3:])


def rounded_cap(n, k):
    """Use the integer number of witnesses through a k-set when t=k+3."""
    t, w = k + 3, n - k
    assert w >= 3
    r, s = w // 3, w - 2
    a, b, c = 3 * r - s, s - r, 2 * r * s
    assert min(a, b) >= 0 and c > 0
    if any((a + b * j) * (1 + (n - t) // j) > c for j in (1, 2, 3)):
        return cap(n, k, t)
    cost = a * comb(t, k) + b * (k + 1) * comb(t - 1, k)
    if (a + b) * comb(t + 1, k) < cost:
        return cap(n, k, t)
    return min(cap(n, k, t), c * comb(n, k) // cost)


def rejected_rate():
    """Two actual F7 witnesses violating an unguarded local cost inequality."""
    u, v = (0, 0, 0, 0, 0, 6, 6), (0, 0, 0, 1, 1, 1, 1)
    p, n, k = 7, 7, 2
    full = [{i for i in range(n) if (u[i] + z * v[i]) % p == 0} for z in (0, 1)]
    assert full == [{0, 1, 2, 3, 4}, {0, 1, 2, 5, 6}]
    assert all(sum(v[i] != 0 for i in S) == 2 for S in full)
    a, b, c = 0, 2, 6
    assert len(full) * (a + 2 * b) > c
    assert rounded_cap(n, k) == cap(n, k, k + 3)
    print("F7 control rejected invalid local weights at two private hits.")


def check_charges():
    """Complete witnesses at k=2 on ten sites. Include every affine section.

    Choose an initial block on a joint line. Each plane is represented by a full
    agreement set. Separate deduplication is done at each threshold.
    """
    import random
    p, n, k = 11, 10, 2
    sites = range(n)
    pairs = list(combinations(sites, 2))
    t, e = k + 3, n - k - 3
    rng = random.Random(12867)
    r, s = (n - k) // 3, e + 1
    a, b, c = 3 * r - s, s - r, 2 * r * s
    assert all((a + b * j) * (1 + e // j) <= c for j in (1, 2, 3))
    total = 0
    witnessed = [0] * 4
    large = 0
    for _ in range(512):
        u, v = ([rng.randrange(p) for _ in sites] for _ in range(2))
        for i in range(rng.randrange(2, n)):
            u[i] = v[i] = 0
        hits = {}
        for i, j in pairs:
            inv = pow(j - i, -1, p)

            def delta(y, x):
                return (y[x] - y[i] - (x - i) * (y[j] - y[i]) * inv) % p

            for z in range(p):
                S = {x for x in sites if (delta(u, x) + z * delta(v, x)) % p == 0}
                if len(S) < t or not any(delta(v, x) for x in S):
                    continue
                hits.setdefault(z, set()).add(tuple(sorted(S)))
        for choice in product(*hits.values()):
            total += 1
            charges = {z: 0 for z in hits}
            for i, j in pairs:
                using = [(z, S) for z, S in zip(hits, choice, strict=True) if i in S and j in S]
                if not using:
                    continue
                extension = []
                for z, S in using:
                    private = {x for x in S if ((v[x] - v[i]) * (j - i) -
                               (v[j] - v[i]) * (x - i)) % p}
                    assert private
                    extension.append(private)
                    if len(S) == t:
                        d = len(private)
                        witnessed[d] += 1
                        assert len(using) <= 1 + e // d
                        assert (a + b * d) * len(using) <= c
                    else:
                        large += 1
                    assert (a + b) * len(using) <= c
                    charges[z] += c // len(using)
                assert sum(map(len, extension)) == len(set.union(*extension))
            for z, S in zip(hits, choice, strict=True):
                minimum = (a * comb(t, k) + b * (k + 1) * comb(t - 1, k)
                           if len(S) == t else (a + b) * comb(len(S), k))
                assert charges[z] >= minimum
    assert all(witnessed[1:]) and large
    print("F11, k=2,", total, "witness choices, private sizes", witnessed[1:], "larger", large)


def windows(n, k):
    a = product_class(n, k + 2)
    first, second = rounded_cap(n, k), cap(n, k, k + 2)
    circuits = comb(n, k + 1)
    assert first < a <= second < circuits
    assert D * first > n + k * comb(a, 2)
    # In the second interval B < N < D. It suffices to separate B+1 circuits.
    assert D > circuits
    assert first < circuits // comb(k + 2, k)
    assert second < circuits // (k + 1)
    return (first, a - 1), (second, circuits - 1)


def lookup(budget):
    """Common length-128 list and MCA classifications. None means every radius is safe."""
    if EARLY[0] <= budget <= EARLY[1]:
        return (63, 97, 113, 121), (62, None, None, None)
    if LATE[0] <= budget <= LATE[1]:
        return (64, 97, 113, 121), (63, None, None, None)
    return None


def check_fields():
    n, k = 128, 64
    assert EARLY == (rounded_cap(n, k), (comb(n, 66) - 1) // n)
    assert LATE == (cap(n, k, 66), comb(n, 65) - 1)
    assert packing(n, 62, 60) <= EARLY[0] and n * EARLY[1] < comb(n, 65)
    assert k * comb(EARLY[1] + 1, 2) < D * EARLY[0] - n
    assert packing(n, 63, 62) <= LATE[0] and LATE[1] < comb(n, k)
    for j in (8, 16, 32):
        assert max(comb(n, j), comb(n, j + 1)) <= EARLY[0]
    for i, ((b, primes, g, root), (lo, hi)) in enumerate(zip(FIELDS, (EARLY, LATE), strict=True)):
        q = prod(primes) * 2**b + 1
        assert all(all(r % j for j in range(2, isqrt(r) + 1)) for r in primes)
        assert pow(g, q - 1, q) == 1
        assert all(gcd(pow(g, (q - 1) // r, q) - 1, q) == 1 for r in (2, *primes))
        assert pow(g, (q - 1) // n, q) == root
        assert pow(root, n // 2, q) == q - 1 and pow(root, n, q) == 1
        budget = q // D
        assert lo <= budget <= hi and q < 2**256
        if i == 0:
            assert budget < cap(n, k, 67)
        assert budget < comb(n, k + 1) // comb(k + 2 - i, k)
        assert lookup(lo - 1) is None and lookup(hi + 1) is None
        expected = ((63 + i, 97, 113, 121), (62 + i, None, None, None))
        assert lookup(lo) == lookup(hi) == lookup(budget) == expected
        print(q.bit_length(), "bits, field", q, "budget", budget)
        show_budget(budget)


def show_budget(budget):
    ans = lookup(budget)
    if ans is None:
        print("Outside the two length-128 intervals of this test.")
        return
    print("Length 128, first failing error counts at rates 1/2, 1/4, 1/8, 1/16")
    print("List", *ans[0])
    print("MCA ", *("all-safe" if e is None else e for e in ans[1]))


def _plain_int(value):
    """Parse only a plain signed decimal integer spelling."""
    digits = value[1:] if value.startswith("-") else value
    if not digits or not digits.isascii() or not digits.isdigit():
        raise ArgumentTypeError(f"invalid plain integer value: {value!r}")
    return int(value)


def main():
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--budget", type=_plain_int, help="look up a length-128 result at 128-bit tolerance")
    args = parser.parse_args()
    if args.budget is not None:
        if args.budget < 0:
            parser.error("the budget must be nonnegative")
        show_budget(args.budget)
        return
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    tiny_check()
    rejected_rate()
    check_charges()
    print("n k, inclusive budget intervals for first failures at n-k-2 and n-k-1")
    for n in (16, 32, 64, 128):
        for divisor in (2, 4, 8, 16):
            k = n // divisor
            if k >= 2:
                print(n, k, *windows(n, k))
    check_fields()
    print("All shared-circuit, product-class and prime checks passed.")


if __name__ == "__main__":
    main()
