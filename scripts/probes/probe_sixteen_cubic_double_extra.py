#!/usr/bin/env python3
"""Exact 29-label MCA certificate on mu_16; includes the entire budget-28 window.

All identities are in Z[z]/(z^8+1). Norms are checked independently by
integer resultants. Galois selection removes eleven apparent prime exceptions.
The exhaustive reference-field census is a template upper bound only.
"""
import sys
sys.dont_write_bytecode = True
from itertools import combinations
from math import prod
from sympy import Symbol, resultant, factorint
from probe_sixteen_cubic_extra import values, scale, doubled_inverse
from probe_sixteen_cubic_triangle import (
    ZERO, ONE, ROOTS, add, sub, mul, det, norm, prime, admissible_power)
from sixteen_cubics.heights import prime as reference_prime_certificate

if not __debug__:
    raise RuntimeError('Assertions must be enabled')
OWNERS = (None, 0, 1, 1, 2, 0, 0, 0, 2, 1, 1, 1, 2, 0, 0, 0)
SUPPORTS = ((2, 3, 11, 12, 13, 14, 15), (5, 6, 9, 10, 11, 12, 13))
RAW_PRIMES = {2, 3, 7, 17, 31, 47, 79, 97, 113, 127, 191, 193,
              223, 239, 241, 257, 337, 593, 719}
EXCEPTIONS = {3, 7, 17, 31, 47, 79, 113}
GCD_DEGREES = {3: 8, 7: 8, 17: 8, 31: 8, 47: 8, 79: 8, 97: 6,
               113: 8, 127: 2, 191: 6, 193: 4, 223: 2, 239: 6,
               241: 2, 257: 2, 337: 4, 593: 4, 719: 2}


def interpolate_eight(word, anchors):
    out = []
    for x in ROOTS:
        value = ZERO
        for i in anchors:
            term = word[i]
            for j in anchors:
                if j != i:
                    term = mul(term, mul(sub(x, ROOTS[j]), doubled_inverse(i, j)))
            value = add(value, term)
        out.append(value)
    assert all(out[i] == scale(8, word[i]) for i in anchors)
    return out


def certificate():
    heads = values()
    rows = [heads[j][h] if h is not None else (ZERO, ZERO)
            for j, h in enumerate(OWNERS)]
    cores = [{j for j in range(1, 16) if rows[j] == heads[j][h]} for h in range(3)]
    assert list(map(len, cores)) == [7, 7, 7]
    ordinary = []
    for j in range(1, 16):
        for h in range(3):
            v = tuple(sub(a, b) for a, b in zip(rows[j], heads[j][h]))
            if v != (ZERO, ZERO):
                ordinary.append((j, h, v))
    assert len(ordinary) == 24
    extra = []
    for support in SUPPORTS:
        a = interpolate_eight([u for u, v in rows], support[:4])
        b = interpolate_eight([v for u, v in rows], support[:4])
        j = support[4]
        du, dv = sub(scale(8, rows[j][0]), a[j]), sub(scale(8, rows[j][1]), b[j])
        alpha, beta = scale(8, dv), scale(-8, du)
        f = [sub(mul(dv, u), mul(du, v)) for u, v in zip(a, b)]
        assert (du, dv) != (ZERO, ZERO)
        assert all(add(mul(alpha, rows[j][0]), mul(beta, rows[j][1])) == f[j]
                   for j in support)
        extra.append((alpha, beta, f, (du, dv)))
    a, b, f, _ = extra[0]
    c, d, g, _ = extra[1]
    denominator = sub(mul(a, d), mul(b, c))
    x = sub(mul(f[0], d), mul(g[0], b))
    y = sub(mul(a, g[0]), mul(c, f[0]))
    for alpha, beta, f, _ in extra:
        assert add(mul(alpha, x), mul(beta, y)) == mul(denominator, f[0])
    vectors = [v for _, _, v in ordinary] + [t[3] for t in extra]
    vectors += [(sub(x, mul(denominator, a)), sub(y, mul(denominator, b)))
                for a, b in heads[0]]
    expressions = [denominator] + [det(v, w) for v, w in combinations(vectors, 2)]
    assert len(vectors) == 29 and len(expressions) == 407
    X = Symbol('X')
    norms, bad = set(), set()
    for expression in expressions:
        n = norm(expression)
        assert n > 0
        assert n == abs(int(resultant(sum(c*X**i for i, c in enumerate(expression)), X**8+1, X)))
        norms.add(n)
    for n in norms:
        factors = factorint(n)
        assert all(prime(int(p)) for p in factors)
        assert prod(int(p)**int(e) for p, e in factors.items()) == n
        bad.update(map(int, factors))
    assert bad == RAW_PRIMES and len(norms) == 122
    assert max(n.bit_length() for n in norms) == 289
    print('cores', [sorted(c) for c in cores])
    print('407 integral nonvanishing checks; 122 independent resultant norms; maximum 289 bits')
    print('raw prime factors', sorted(bad))
    return heads, rows, cores, ordinary, extra, denominator, x, y, expressions


def polynomial_gcd(a, b, p):
    def trim(v):
        while v and not v[-1]:
            v.pop()
        return v
    a, b = trim(list(a)), trim(list(b))
    while b:
        while len(a) >= len(b):
            q, k = a[-1]*pow(b[-1], -1, p) % p, len(a)-len(b)
            for j, v in enumerate(b):
                a[k+j] = (a[k+j]-q*v) % p
            trim(a)
        a, b = b, a
    return [v*pow(a[-1], -1, p) % p for v in a]


def field_control(expressions):
    excluded = set()
    for p in sorted(RAW_PRIMES-{2}):
        product = ONE
        for a in expressions:
            product = tuple(v % p for v in mul(product, a))
        g = polynomial_gcd(product, (1, 0, 0, 0, 0, 0, 0, 0, 1), p)
        assert len(g)-1 == GCD_DEGREES[p]
        # Independent exact polynomial gcd, without finite-field factor sorting.
        X = Symbol('X')
        from sympy import Poly, gcd
        independent = gcd(Poly(sum(v*X**i for i, v in enumerate(product)), X, modulus=p),
                          Poly(X**8+1, X, modulus=p))
        assert [int(independent.nth(i)) % p for i in range(len(g))] == g
        if len(g) == 9:
            excluded.add(p)
        if p == 719:
            assert g == [1, 624, 1]  # z^2 - 95z + 1; six primitive roots remain good.
    assert excluded == EXCEPTIONS
    assert all(admissible_power(p, 28, 29) is None for p in EXCEPTIONS)
    assert all(admissible_power(p, 28, 29) is None for p in range(3, 719, 2) if prime(p))
    assert prime(719) and admissible_power(719, 28, 29) == (14, 28)
    # A literal field-control certificate at the minimum characteristic.
    # Choose z^2 + 95z + 1=0, the conjugate trace opposite the bad trace.
    p = 719
    def qm(a, b):
        return ((a[0]*b[0]-a[1]*b[1]) % p,
                (a[0]*b[1]+a[1]*b[0]-95*a[1]*b[1]) % p)
    def ev(a):
        value = (0, 0)
        for c in reversed(a):
            value = qm(value, (0, 1))
            value = ((value[0]+c) % p, value[1])
        return value
    assert pow((95**2-4) % p, (p-1)//2, p) == p-1
    z8 = (1, 0)
    for _ in range(8):
        z8 = qm(z8, (0, 1))
    assert z8 == (p-1, 0)
    assert all(ev(a) != (0, 0) for a in expressions)
    print('Galois-selection remaining exceptions', sorted(excluded))
    print('characteristic 719: all 407 checks pass in F_719[z]/(z^2+95z+1)')
    print('budget 28: exact minimum characteristic 719 at exponent 14; every field covered')


def reference_census(data):
    heads, rows, cores, ordinary, extra, D, X, Y, _ = data
    p = 2**128-159
    z = pow(5, (p-1)//16, p)
    xs = [pow(z, j, p) for j in range(16)]
    def ev(a):
        return sum(c*pow(z, i, p) for i, c in enumerate(a)) % p
    hv = [[tuple(ev(a) for a in h) for h in row] for row in heads]
    uv = [tuple(ev(a) for a in row) for row in rows]
    uv[0] = (ev(X)*pow(ev(D), -1, p) % p, ev(Y)*pow(ev(D), -1, p) % p)
    candidates, joint, old = {}, set(), set()
    def predictions(T):
        result = []
        for j in range(16):
            pair = [0, 0]
            for i in T:
                weight = 1
                for k in T:
                    if k != i:
                        weight = weight*(xs[j]-xs[k])*pow(xs[i]-xs[k], -1, p) % p
                pair = [(a+weight*b) % p for a, b in zip(pair, uv[i])]
            result.append(tuple(pair))
        return result
    for T in combinations(range(1, 16), 4):
        pred = predictions(T)
        core, groups = [], {}
        for j in range(1, 16):
            du, dv = [(a-b) % p for a, b in zip(uv[j], pred[j])]
            if not du and not dv:
                core.append(j)
            else:
                g = -du*pow(dv, -1, p) % p if dv else p
                groups.setdefault(g, []).append(j)
        if len(core) >= 7:
            joint.add(tuple(pred))
        for g, hits in groups.items():
            if len(core)+len(hits) < 7:
                continue
            word = tuple((a+g*b) % p if g != p else b for a, b in pred)
            candidates[g, word] = tuple(sorted(core+hits))
            if len(core)+len(hits) >= 8:
                old.add(g)
    outside = [(g, w, S) for (g, w), S in candidates.items()
               if all(w != tuple((row[h][0]+g*row[h][1]) % p if g != p else row[h][1]
                                 for row in hv) for h in range(3))]
    assert joint == {tuple(row[h] for row in hv) for h in range(3)}
    assert len(candidates) == 26 and len(old) == 24 and len(outside) == 2
    assert {S for _, _, S in outside} == set(SUPPORTS)
    assert len(old | {g for g, _, _ in outside}) == 26
    # Independently scan every eight-subset, solving its residual two-column system.
    # Rank one is precisely a nonjoint fold; rank zero is jointly explainable.
    labels, cache = set(), {}
    for S in combinations(range(16), 8):
        T = S[:4]
        if T not in cache:
            cache[T] = predictions(T)
        pred = cache[T]
        residual = [tuple((a-b) % p for a, b in zip(uv[j], pred[j])) for j in S[4:]]
        v = next((v for v in residual if v != (0, 0)), None)
        if v is not None and all((v[0]*w[1]-v[1]*w[0]) % p == 0 for w in residual):
            labels.add(-v[0]*pow(v[1], -1, p) % p if v[1] else p)
    hole_labels = {-(uv[0][0]-a)*pow(uv[0][1]-b, -1, p) % p for a, b in hv[0]}
    assert len(labels) == 29 and p not in labels
    assert labels == old | {g for g, _, _ in outside} | hole_labels
    for i, (alpha, beta, f, _) in enumerate(extra):
        gamma = ev(beta)*pow(ev(alpha), -1, p) % p
        assert gamma in labels
        assert all((ev(alpha)*uv[j][0]+ev(beta)*uv[j][1]-ev(f[j])) % p == 0
                   for j in SUPPORTS[i]+(0,))
    print('reference field: all 12,870 eight-subsets give exactly 29 finite bad labels')
    print('fifteen-site census: 3 joint heads; 24 old labels; 2 outside seven-hit decoders')
    print('template maximum 29 under p>2^96 (or p^|<p,-1>|>2^192); unrestricted M8 open')


if __name__ == '__main__':
    reference_prime_certificate()
    data = certificate()
    field_control(data[-1])
    reference_census(data)
