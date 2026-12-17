#!/usr/bin/env python3
"""Exact moving cofactor and exchange controls. See moving-locator.md."""

import argparse
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations
from math import comb

if __package__:
    from . import new_quotient as cubic
    from .named_cubic import P
else:
    import new_quotient as cubic
    from named_cubic import P


def check(ok):
    if not ok:
        raise ArithmeticError("moving locator check failed")


def mul(a, b, p):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return tuple(x % p for x in out)


def divmod_poly(a, b, p):
    a = list(a)
    q = [0] * max(0, len(a) - len(b) + 1)
    inv = pow(b[-1], -1, p)
    while len(a) >= len(b):
        q[len(a) - len(b)] = c = a[-1] * inv % p
        for i, x in enumerate(reversed(b), 1):
            a[-i] = (a[-i] - c * x) % p
        while a and not a[-1]:
            a.pop()
    while q and not q[-1]:
        q.pop()
    return tuple(q), tuple(a)


def gcd(a, b, p):
    while b:
        a, b = b, divmod_poly(a, b, p)[1]
    return a


def histogram(p):
    z = cubic.root(p, 16)
    locs = {sum(1 << x for x in t): cubic.locator(t, z, p)
            for t in combinations(range(16), 4)}
    counts = Counter()
    inv = {}
    for i, a in locs.items():
        for j, b in locs.items():
            if i >= j or i & j or a[3] == b[3]:
                continue
            u = a[3] - b[3]
            if u not in inv:
                inv[u] = pow(u, -1, p)
            counts[tuple((a[k] - b[k]) * inv[u] % p for k in range(3))] += 1
    hist = Counter(counts.values())
    check(hist == {1: 440912, 2: 2432, 3: 832, 4: 96, 5: 96, 6: 96, 22: 8, 44: 8})
    rows = []
    for c in (z, 1):
        poles = sum(1 << i for i in range(16) if pow(z, 2 * i, p) == c)
        classes = Counter()
        ordinary = Counter()
        for k, a in locs.items():
            r = (a[0], (a[1] + c * a[3]) % p, (a[2] + c) % p)
            classes[r] += 1
            if not k & poles:
                ordinary[r] += 1
        rows.append((counts[0, -c % p, 0], max(classes.values()), max(ordinary.values())))
    check(rows == [(44, 2, 2), (22, 7, 2)])
    return rows


def jet(L, ell, beta, p):
    """Monic A with A L = beta mod Y^ell, when ell is positive."""
    a = []
    if ell:
        inv = pow(L[0], -1, p)
        for i in range(ell):
            v = (beta if i == 0 else 0) - sum(a[j] * L[i - j] for j in range(i))
            a.append(v * inv % p)
    return (*a, 1)


def label(T, z, ell, beta, p):
    L = tuple(cubic.locator(T, z, p))
    A = jet(L, ell, beta, p)
    C = mul(A, L, p)
    if ell:
        check(C[:ell] == (beta,) + (0,) * (ell - 1))
    return cubic.reduce_cubic(C, p), C, A, L


def seed(n, p):
    z = cubic.root(p, n)
    U, V = [tuple(sorted(x * (n // 16) for x in s)) for s in
            [(8, 1, 6, 9, 14), (8, 2, 7, 10, 15)]]
    a, b = (label(t, z, 3, 0, p)[0] for t in (U, V))
    c, d = (label(t, z, 3, 1, p)[0] for t in (U, V))
    beta = (b[0] - a[0]) * pow(c[0] - d[0] + b[0] - a[0], -1, p) % p
    r, C, A, L = label(U, z, 3, beta, p)
    s, B, H, M = label(V, z, 3, beta, p)
    check(r == s and C != B and L[0] != M[0] and len(gcd(A, H, p)) == 1)
    check(all(cubic.evaluate(f, pow(z, i, p), p) for f in (A, H) for i in range(n)))
    return beta


def compare(n, p):
    z = cubic.root(p, n)
    beta = seed(n, p)
    grid = [pow(z, i, p) for i in range(n)]
    out = []
    for ell in range(4):
        groups = defaultdict(list)
        for T in combinations(range(1, n), 5):
            r, C, A, L = label(T, z, ell, beta, p)
            groups[r].append(T)
        best = [1, 1, 0, 0, 1]
        for family in groups.values():
            if len(family) == 1:
                continue
            products = {}
            for T in family:
                r, C, A, L = label(T, z, ell, beta, p)
                products[C] = A
            clean = [A for A in products.values() if all(cubic.evaluate(A, x, p) for x in grid)]
            moving = len(clean) > 1 and len(set(clean)) > 1 and len(
                reduce(lambda a, b: gcd(a, b, p), clean)) == 1
            descriptions = Counter(label(t, z, ell, beta, p)[1] for t in family)
            stats = (len(family), len(products), len(clean),
                     len(clean) if moving else 0, max(descriptions.values()))
            best = list(map(max, zip(best, stats)))
        if not best[2]:
            best[2] = int(any(all(cubic.evaluate(label(ts[0], z, ell, beta, p)[2], x, p)
                                  for x in grid) for ts in groups.values()))
        out.append(tuple(best))
    expected = [(2, 2, 2, 0, 1), (2, 2, 2, 0, 1), (1, 1, 1, 0, 1), (6, 2, 2, 2, 6)]
    if (p, n) == (65537, 32):
        expected[2] = (6, 1, 1, 0, 6)
    check(out == expected)
    return out


def lift(p, n, supports, denominator, ell, beta):
    """Check all positions of a length-2n scalar code, common zero at 1."""
    g = cubic.root(p, 2 * n)
    z = g * g % p
    m = len(supports[0]) - (len(denominator) - 1 - ell)
    polys = [label(s, z, ell, beta, p)[1] for s in supports]
    R = polys[0]
    check(len(set(polys)) == len(polys))
    for T, C in zip(supports, polys):
        q, r = divmod_poly([(a - b) % p for a, b in zip(R, C)], denominator, p)
        check(not r and len(q) <= m)
        hits = set()
        for i in range(2 * n):
            x = pow(g, i, p)
            y = x * x % p
            den = cubic.evaluate(denominator, y, p)
            check(den or i % n == 0)
            received = ((x - 1) * cubic.evaluate(R, y, p) * pow(den, -1, p) % p
                        if den else 0)
            if (x - 1) * cubic.evaluate(q, y, p) % p == received:
                hits.add(i)
        check({0} | set(T) | {i + n for i in T} <= hits)
    return R


def controls(p):
    z = cubic.root(p, 16)
    # Equal root products give congruence modulo Y.
    lift(p, 16, [(1, 5), (2, 4)], (0, 1), 0, 0)
    # Negative doubling gives simultaneous congruence modulo Y(Y^3-1).
    buckets = defaultdict(list)
    for T in combinations(range(1, 16), 8):
        sig = cubic.signature(set(T), 16)
        if sig:
            cubic.test_label(set(T), 16, z, p, *sig)
            buckets[sig].append(T)
    family = max(buckets.values(), key=len)
    check(len(family) == 2)
    lift(p, 16, family, (0, -1, 0, 0, 1), 0, 0)
    # Remove each of six roots in turn. Restoring it as cofactor gives one product.
    C = set()
    for j in range(1, 7):
        L = cubic.locator(set(range(1, 7)) - {j}, z, p)
        C.add(mul(L, (-pow(z, j, p), 1), p))
    check(len(C) == 1)
    for n in (16, 32):
        pair = [tuple(x * (n // 16) for x in s)
                for s in [(8, 1, 6, 9, 14), (8, 2, 7, 10, 15)]]
        R = lift(p, n, pair, (0, 0, 0, -1, 0, 0, 1), 3, seed(n, p))
        if p == 65537:
            check(R == (4079, 0, 0, 8704, 12782, 8156, 64991, 64993, 1))


def simple_poles():
    """A degree-one correction across four simple rational poles."""
    p, z, beta = 65537, 64, 3
    poles = (0, 4483, 10432, 51467)
    check(pow(beta, 16, p) != 1 and all(pow(x, 16, p) != 1 for x in poles))
    D = (1,)
    for x in poles:
        D = mul(D, (-x, 1), p)
    pair = [(1, 2, 3, 4), (5, 6, 7, 9)]
    R = lift(p, 16, pair, D, 1, p - beta)
    L, M = (cubic.locator(T, z, p) for T in pair)
    u, v = (pow(Q[0], -1, p) for Q in (L, M))
    check(u != v)
    # A zero denominator imposes either no condition or an inconsistency.
    def equation(num, den):
        if den % p:
            return num * pow(den, -1, p) % p
        return None if num % p == 0 else False

    check(equation(0, 0) is None and equation(1, 0) is False)
    for x in poles[1:]:
        l, m = (cubic.evaluate(Q, x, p) for Q in (L, M))
        check(equation(x * (l - m), u * l - v * m) == beta)
    for Q in (L, M):
        # After subtracting Y, the evaluations of R/L must form a constant word.
        values = [(cubic.evaluate(R, x, p) * pow(cubic.evaluate(Q, x, p), -1, p) - x) % p
                  for x in poles]
        weights = []
        for x in poles:
            w = 1
            for y in poles:
                if x != y:
                    w = w * (x - y) % p
            weights.append(pow(w, -1, p))
        for j in range(3):
            check(sum(w * y * pow(x, j, p)
                      for w, y, x in zip(weights, values, poles)) % p == 0)


def packing():
    ball = sum(comb(131, i) * comb(124, i) for i in range(16))
    check(comb(255, 131) // ball == 16942457285714245858377749909871842236 < 2**128)
    half = comb(127, 64)
    eighth = comb(255, 34) // (1 + 34 * 221)
    tight = max(comb(128, t) // (1 + t * (128 - t)) for t in [65, 66])
    check(tight == 5757487029309635304359516292399171)
    check(half == 11975573020964041433067793888190275875)
    check(eighth == 299226237128797735851085641583368222915)
    check(tight < half < cubic.BLS // 2**128 < eighth < 2**128)
    check([2**30 - (t + 1) * (2**30 // n) + 1 for t, n in
           [(131, 256), (68, 512)]] == [520093697, 929038337])
    print("packing", comb(255, 131) // ball, half, eighth, tight)
    print("first over budget", [p // 2**128 + 1 for p in (*P, cubic.BLS)])


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    packing()
    simple_poles()
    for name, p in zip(("65537", "P1", "P2", "BLS"), (65537, *P, cubic.BLS)):
        controls(p)
        print(name, histogram(p), seed(16, p), seed(32, p), flush=True)
        for n in (16, 32):
            print(name, n, compare(n, p), flush=True)
