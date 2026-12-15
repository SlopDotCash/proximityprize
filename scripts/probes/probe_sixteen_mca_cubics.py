#!/usr/bin/env python3
"""Check five disjoint cubic fibers on mu_16 in every odd characteristic."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd

PHI = (1,) + (0,)*7 + (1,)


def check(condition, data):
    if not condition:
        raise ArithmeticError(data)


def multiply(v, w):
    """Negacyclic multiplication, modulo Z^n+1."""
    n = len(v)
    result = [0]*n
    for i, x in enumerate(v):
        if x:
            for j, y in enumerate(w):
                result[(i+j) % n] += x*y if i+j < n else -x*y
    return tuple(result)


def subtract(v, w):
    return tuple(x-y for x, y in zip(v, w, strict=True))


def powers(*indices):
    out = [0]*8
    for j in indices:
        out[j % 8] += 1 if j % 16 < 8 else -1
    return tuple(out)


def point(s):
    """Elementary symmetric coordinates, omitting two common minus signs."""
    a, b, c = s
    return powers(a, b, c), powers(a+b, a+c, b+c), powers(a+b+c)


def norm(v):
    while len(v) > 1:
        a, b = v[::2], v[1::2]
        square = multiply(b, b)
        v = subtract(multiply(a, a), (-square[-1],) + square[:-1])
    return abs(v[0])


def canonical(s):
    return min(tuple(sorted((i-j)*b % 16 for i in s)) for j in s for b in range(1, 16, 2))


@lru_cache(None)
def odd_factors(n):
    ans = []
    for candidate in range(3, n+1, 2):
        if candidate*candidate > n:
            break
        if n % candidate == 0:
            ans.append(candidate)
            while n % candidate == 0:
                n //= candidate
    if n > 1:
        ans.append(n)
    return tuple(ans)


def trim(f, p):
    out = [x % p for x in f]
    while out and not out[-1]:
        out.pop()
    return out


def common(f, g, p):
    f, g = trim(f, p), trim(g, p)
    while g:
        inv = pow(g[-1], -1, p)
        while len(f) >= len(g):
            a = f[-1]*inv % p
            offset = len(f)-len(g)
            for i, x in enumerate(g):
                f[offset+i] = (f[offset+i]-a*x) % p
            while f and not f[-1]:
                f.pop()
        f, g = g, f
    return f


def compatible(polys, p):
    """Each entry is a third triple with its three necessary minor polynomials."""
    roots = []
    for s, minors in polys:
        g = PHI
        for f in minors:
            g = common(g, f, p)
        if len(g) > 1:
            roots.append((s, g))
    for (a, x), (b, y), (c, z) in combinations(roots, 3):
        if len(set(a+b+c)) == 9 and len(common(common(x, y, p), z, p)) > 1:
            return a, b, c
    return None


def check_pencil(p, root, fibers):
    """Direct moment verification in F_p[Z]/(Z^2+17Z+1) for 31, in F_17 for 17."""
    zero, one = (0, 0), (1, 0)

    def add(x, y):
        return ((x[0]+y[0]) % p, (x[1]+y[1]) % p)

    def neg(x):
        return (-x[0] % p, -x[1] % p)

    def mul(x, y):
        a, b = x
        c, d = y
        return ((a*c-b*d) % p, (a*d+b*c-17*b*d) % p)

    def power(x, n):
        z = one
        while n:
            if n % 2:
                z = mul(z, x)
            x, n = mul(x, x), n//2
        return z

    def inv(x):
        z = power(x, p*p-2)
        check(mul(x, z) == one, (p, x))
        return z

    def total(xs):
        s = zero
        for x in xs:
            s = add(s, x)
        return s

    def vanisher(s):
        f = [one]
        for i in s:
            r = neg(sites[i])
            f = [add(mul(r, x), y) for x, y in zip(f+[zero], [zero]+f, strict=True)]
        return f

    def value(f, x):
        return total(mul(c, power(x, j)) for j, c in enumerate(f))

    if p == 31:
        check(all((x*x+17*x+1) % p for x in range(p)), "reducible quadratic")
    sites = [power(root, j) for j in range(16)]
    check(len(set(sites)) == 16 and power(root, 16) == one, "wrong root order")
    check(len({j for s in fibers for j in s}) == 15, "overlap")
    forms = [vanisher(s) for s in fibers]
    a, b = forms[:2]

    def moments(s, f, other):
        coeffs = {}
        df = [mul((i, 0), u) for i, u in enumerate(f)][1:]
        for i in s:
            x = sites[i]
            coeffs[x] = inv(mul(value(df, x), power(value(other, x), 2)))
        return [total(mul(weight, power(x, j)) for x, weight in coeffs.items())
                for j in range(8)]

    u = moments(fibers[0], a, b)
    v = moments(fibers[1], b, a)
    pivot = next(j for j in range(3) if a[j] != b[j])
    labels = set()
    for f in forms:
        z = mul(add(f[pivot], neg(a[pivot])), inv(add(b[pivot], neg(a[pivot]))))
        labels.add(z)
        pencil = lambda x, y: add(x, mul(z, add(y, neg(x))))
        check([pencil(x, y) for x, y in zip(a, b, strict=True)] == f, "pencil")
        for r in range(5):
            def contraction(row):
                return total(mul(f[j], row[r+j]) for j in range(4))
            check(pencil(contraction(u), contraction(v)) == zero, "failed hit")
        check(any(total(mul(f[j], add(v[r+j], neg(u[r+j]))) for j in range(4))
                  != zero for r in range(5)), "joint explanation")
    check(len(labels) == 5, "repeated label")
    print(f"p={p} five affine hits verified, labels as constant and linear terms", sorted(labels))


def main():
    triples = list(combinations(range(16), 3))
    anchors = sorted({canonical(s) for s in triples})
    check(len(anchors) == 9, anchors)
    forms = {s: point(s) for s in triples}
    counts = Counter()
    primes = set()
    exceptions = {}
    for s in anchors:
        others = [t for t in triples if set(s).isdisjoint(t)]
        rows = {t: tuple(subtract(a, b) for a, b in zip(forms[t], forms[s], strict=True))
                for t in others}
        choices = defaultdict(list)
        for t, u in combinations(others, 2):
            if not set(t).isdisjoint(u):
                continue
            v, w = rows[t], rows[u]
            minors = []
            g = 0
            for i, j in ((0, 2), (1, 2), (0, 1)):
                f = subtract(multiply(v[i], w[j]), multiply(v[j], w[i]))
                minors.append(f)
                g = gcd(g, norm(f))
                if g == 1:
                    break
            if g:
                g //= g & -g
                primes.update(odd_factors(g))
            counts[g] += 1
            if g != 1:
                choices[t].append((u, g, minors))
                choices[u].append((t, g, minors))
        for t, candidates in choices.items():
            # If three further disjoint fibers exist at least one minor is nonzero
            # in characteristic zero, so some finite norm contributes the prime.
            check(sum(g == 0 for _, g, _ in candidates) < 3, (s, t))
            for p in {p for _, g, _ in candidates if g for p in odd_factors(g)}:
                if p in exceptions:
                    continue
                eligible = [(u, minors) for u, g, minors in candidates if g % p == 0]
                if len(eligible) >= 3:
                    hit = compatible(eligible, p)
                    if hit:
                        exceptions[p] = (s, t) + hit
    check(sum(counts.values()) == 9*286*120//2, counts)
    print("Anchors", len(anchors), "disjoint pairs", sum(counts.values()),
          "zero norms", counts[0], "odd prime candidates", len(primes))
    print("Characteristics with five full fibers", exceptions)
    check(set(exceptions) == {17, 31} and counts[0] == 4 and len(primes) == 44, exceptions)
    check_pencil(17, (14, 0), ((0, 1, 3), (9, 13, 14), (2, 6, 12), (5, 7, 8), (10, 11, 15)))
    check_pencil(31, (0, 1), ((0, 1, 2), (10, 13, 14), (3, 7, 12), (4, 5, 8), (6, 11, 15)))
    for p in exceptions:
        q = p
        while q < 2**130:
            q *= p
        check(q >= 5*2**128 or q % 16 != 1, (p, q))
    print("No five full fibers at budget four")
    prime = 1113*2**120+1
    check(1113 < 2**120 and pow(19, (prime-1)//2, prime) == prime-1, "Proth witness")
    root = pow(19, (prime-1)//16, prime)
    check(pow(root, 8, prime) == prime-1 and prime//2**128 == 4, "prime example")
    print("Proth example", prime, "order-16 root", root)


if __name__ == "__main__":
    main()
