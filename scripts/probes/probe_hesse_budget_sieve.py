#!/usr/bin/env python3
"""Exclude Hesse projections in budgets 1128 through 1412 on smooth order-32 cosets.

See hesse-budget-sieve.md for why the cycle reduction is exhaustive.
All comparisons are exact. --all-pairs omits the Galois symmetry reduction.
"""

import argparse
from itertools import combinations_with_replacement as cwr, permutations
from collections import Counter


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def shift(v, s):
    """Multiply by z^s in the current negacyclic ring."""
    d = len(v)
    return tuple((-1 if ((j - s) // d) % 2 else 1) * v[(j - s) % d] for j in range(d))


def mul(v, w):
    d = len(v)
    out = [0] * (2 * d)
    for i, x in enumerate(v):
        if x:
            for j, y in enumerate(w):
                out[i + j] += x * y
    return tuple(t - u for t, u in zip(out, out[d:]))


def realnorm(v):
    """Norm down three consecutive quadratic extensions, ending at Q(i)."""
    check(all(v[j] == -v[16 - j] for j in range(1, 16)), "real")
    for d in (8, 4, 2):
        ev = v[0::2]
        od = v[1::2]
        v = tuple(a - b for a, b in zip(mul(ev, ev), shift(mul(od, od), 1)))
    check(v[1] == 0 and 0 < v[0] <= 192**8, "final norm")
    return v[0]


def make(t):
    """Product of the three differences 1-z^j in Z[z]/(z^16+1)."""
    v = (1,) + (0,) * 15
    for i in t:
        v = tuple(a - b for a, b in zip(v, shift(v, i)))
    return v


def normlist(all_pairs):
    groups = [[] for s in range(32)]
    for t in cwr(range(1, 32), 3):
        groups[sum(t) % 32].append(t)
    seen = set()
    ns = Counter()
    pairs = 0
    for s, g in enumerate(groups):
        for r, t in cwr(g, 2):
            pairs += 1
            if (r, t) in seen:
                continue
            for k in (1,) if all_pairs else range(1, 32, 2):
                a, b = sorted(tuple(sorted(x * k % 32 for x in h)) for h in (r, t))
                seen.add((a, b))
            A = make(r)
            B = make(t)
            v = tuple(a - b + c for a, b, c in zip(mul(A, A), mul(A, B), mul(B, B)))
            ns[realnorm(shift(v, -s))] += 1
    check(pairs == len(seen) == 467856, "pair count")
    check(sum(ns.values()) == (pairs if all_pairs else 30760), "orbit count")
    check(len(ns) == 10919 and max(ns) == 2**48, "norm inventory")
    print(
        "multiset pairs",
        pairs,
        "orbits",
        sum(ns.values()),
        "norms",
        len(ns),
        "max",
        max(ns),
        flush=True,
    )
    return ns


def getprimes(ns):
    primes = set()
    for n in ns:
        d = 2
        while d * d <= n:
            if n % d == 0:
                primes.add(d)
                while n % d == 0:
                    n //= d
            d = 3 if d == 2 else d + 2
        if n != 1:
            primes.add(n)
    check(
        len(primes) == 3492 and max(primes) == 12698062260097,
        "trial-division inventory",
    )
    print("distinct primes", len(primes), "maximum", max(primes))
    return primes


def roots32(p):
    # p=1 or -1 modulo 32. In the latter case take the Cayley
    # transform of a norm-one subgroup into the ordinary prime field.
    if p % 32 == 1:
        for k in range(2, p):
            z = pow(k, (p - 1) // 32, p)
            if pow(z, 16, p) != 1:
                return [pow(z, i, p) for i in range(32)]
    check(p % 32 == 31, "root case")

    def prod(a, b):
        x, y = a
        u, v = b
        return ((x * u - y * v) % p, (x * v + y * u) % p)

    def power(a, k):
        t = (1, 0)
        while k:
            if k & 1:
                t = prod(t, a)
            a = prod(a, a)
            k >>= 1
        return t

    def unit(t):
        d = pow(1 + t * t, -1, p)
        return ((1 - t * t) * d % p, 2 * t * d % p)

    for t in range(1, p):
        z = power(unit(t), (p + 1) // 32)
        if power(z, 16) != (1, 0):
            break
    check(power(z, 16) == (p - 1, 0), "norm-one root")
    for t in range(1, p):
        m = unit(t)
        if power(m, 32) != (1, 0):
            break
    pts = [prod(m, power(z, i)) for i in range(32)]
    check(all((x * x + y * y) % p == 1 and x != p - 1 for x, y in pts), "Cayley domain")
    return [y * pow(1 + x, -1, p) % p for x, y in pts]


def parameters(p):
    check(p % 3 == 1, "sixth roots")
    for k in range(2, p):
        s = (-pow(k, (p - 1) // 3, p)) % p
        if (s * s - s + 1) % p == 0:
            check(s != (1 - s) % p, "two sixth roots")
            return s, (1 - s) % p
    raise ArithmeticError("no sixth roots")


def census(p):
    """Both sixth roots and all ordered images of P6, P3, P1, P4 after fixing P0."""
    roots = roots32(p)
    a = roots[0]
    check(len(set(roots)) == 32, "distinct roots")
    vals = set(roots)
    inv = {(x - y) % p: pow((x - y) % p, -1, p) for x in roots for y in roots if x != y}
    totals = []
    for s in parameters(p):
        counts = [0] * 5
        for c, d in permutations(roots[1:], 2):
            g = (d - c) * inv[(a - d) % p] % p
            g7 = s * g % p
            u7 = g7 + 1
            v7 = g7 * a + c
            rest = [b for b in roots[1:] if b != c and b != d]
            for b, e in permutations(rest, 2):
                counts[0] += 1
                h = (e - c) * inv[(b - e) % p] % p
                den = (u7 + h) % p
                if not den:
                    continue
                f = (v7 + h * b) * pow(den, -1, p) % p
                if f not in vals or f in (a, b, c, d, e):
                    continue
                counts[1] += 1
                used = {a, b, c, d, e, f}
                for level, (left, r, t) in enumerate(
                    (
                        (g, (1 - s) * h, 1),
                        (s * g, (1 - s) * h, 0),
                        (s * g, (1 - s) * h, 1),
                    ),
                    2,
                ):
                    D = (left + r + t) % p
                    if not D:
                        break
                    x = (left * a + r * b + t * c) * pow(D, -1, p) % p
                    if x not in vals or x in used:
                        break
                    used.add(x)
                    counts[level] += 1
        check(counts[0] == 755160, "frame count")
        totals.append(counts)
    print(p, totals, flush=True)
    return totals


def quadratic_census(p):
    check(p % 32 == 17, "quadratic root case")
    for g in range(2, p):
        w = pow(g, (p - 1) // 16, p)
        if pow(w, 8, p) == p - 1:
            break
    check(pow(w, (p - 1) // 2, p) == p - 1, "non-square")

    # F_p[V]/(V^2-w), where V has order 32.
    def mul(a, b):
        return ((a[0] * b[0] + a[1] * b[1] * w) % p, (a[1] * b[0] + a[0] * b[1]) % p)

    def inv(a):
        d = pow((a[0] ** 2 - w * a[1] ** 2) % p, -1, p)
        return (d * a[0] % p, -d * a[1] % p)

    def scale(r, a):
        return (r * a[0] % p, r * a[1] % p)

    def sub(a, b):
        return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)

    def add(a, b):
        return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)

    one = (1, 0)
    zero = (0, 0)
    roots = [one]
    for _ in range(31):
        roots.append(mul(roots[-1], (0, 1)))
    R = set(roots)
    check(len(R) == 32 and mul(roots[-1], (0, 1)) == one, "root order")
    quot = {(x, y): inv(sub(x, y)) for x, y in permutations(roots, 2)}
    totals = []
    for s in parameters(p):
        counts = [0] * 5
        for c, d in permutations(roots[1:], 2):
            g = mul(sub(d, c), quot[one, d])
            sg = scale(s, g)
            d7 = add(one, sg)
            n7 = add(c, sg)
            rest = [b for b in roots[1:] if b != c and b != d]
            for b, e in permutations(rest, 2):
                counts[0] += 1
                h = mul(sub(e, c), quot[b, e])
                den = add(d7, h)
                if den == zero:
                    continue
                f = mul(add(n7, mul(h, b)), inv(den))
                if f not in R or f in (one, b, c, d, e):
                    continue
                counts[1] += 1
                used = {one, b, c, d, e, f}
                th = scale(1 - s, h)
                for level, (left, t) in enumerate(((g, one), (sg, zero), (sg, one)), 2):
                    D = add(left, add(th, t))
                    if D == zero:
                        break
                    x = mul(add(left, add(mul(th, b), mul(t, c))), inv(D))
                    if x not in R or x in used:
                        break
                    used.add(x)
                    counts[level] += 1
        check(counts[0] == 755160, "frame count")
        totals.append(counts)
    print(p, totals, flush=True)
    return totals


def candidates(ps):
    B = 1 << 128
    for p in sorted(ps):
        q = p
        while q < 1413 * B:
            if q % 32 == 1 and 1128 * B <= q and (p == 3 or q % 3 == 1):
                yield p, q // B
            q *= p


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--all-pairs",
        action="store_true",
        help="Evaluate every pair of step multisets, without using odd powers.",
    )
    args = parser.parse_args()
    # A known projection over F_97 tests the step signs, the norm,
    # and every level of the frame completion.
    lookup = {pow(5, 3 * i, 97): i for i in range(32)}
    seq = [lookup[x] for x in (1, 8, 63, 28, 77, 20, 1)]
    u = tuple((seq[j] - seq[j + 1]) % 32 for j in (0, 2, 4))
    v = tuple((seq[j + 1] - seq[j]) % 32 for j in (1, 3, 5))
    check((sum(u) - sum(v)) % 32 == 0, "closed cycle")
    A = make(u)
    B = make(v)
    val = tuple(a - b + c for a, b, c in zip(mul(A, A), mul(A, B), mul(B, B)))
    check(realnorm(shift(val, -sum(u))) == 6396675088, "control norm")
    check(
        census(97) == [[755160, 213342, 59388, 15492, 2808]] * 2,
        "positive projection control",
    )
    cases = list(candidates(getprimes(normlist(args.all_pairs))))
    check(
        len(cases) == 38 and sum(p % 32 == 17 for p, _ in cases) == 1,
        "remaining fields",
    )
    check(
        [(p, b) for p, b in cases if b >= 1399] == [(162079, 1399)], "endpoint fields"
    )
    print("remaining fields", len(cases), flush=True)
    accepted = 0
    for p, b in cases:
        counts = quadratic_census(p) if p % 32 == 17 else census(p)
        check(all(row[2:] == [0, 0, 0] for row in counts), "surviving projection")
        if p == 162079:
            check(counts == [[755160, 300, 0, 0, 0]] * 2, "endpoint control")
        accepted += sum(row[1] for row in counts)
    print(
        "PASS frames",
        2 * 755160 * len(cases),
        "six distinct images",
        accepted,
        "seven distinct images",
        0,
        "budgets 1128..1412",
    )


if __name__ == "__main__":
    main()
