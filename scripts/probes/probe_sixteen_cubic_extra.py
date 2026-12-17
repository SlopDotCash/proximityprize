#!/usr/bin/env python3
"""Integral certificate for 28 MCA labels at eight errors on the smooth [16,4] code.

The extra decoder lies outside the three affine heads. No floating arithmetic,
field-size extrapolation, or modular positive identity is used in the certificate.
"""
import sys
sys.dont_write_bytecode = True

from itertools import combinations
from math import gcd, prod
from sympy import Symbol, resultant, factorint
from sixteen_cubics.heights import prime as reference_prime_certificate
from probe_sixteen_cubic_triangle import (
    ZERO, ONE, ROOTS, add, sub, mul, det, norm, prime, admissible_power, Q)

if not __debug__:
    raise RuntimeError('Assertions must be enabled')
I, J, K = (7, 1), (15, 6), (2, 9)
OWNERS = (0, 0, 1, 1, 2, 1, 0, 0, None, 1, 2, 1, 2, 0, 0, 0)
SUPPORT = (2, 3, 11, 12, 13, 14, 15)
ANCHORS = SUPPORT[:4]
HOLE = 8


def scale(n, a):
    return tuple(n*x for x in a)


def values():
    def A(x):
        return mul(sub(x, ROOTS[I[0]]), sub(x, ROOTS[I[1]]))

    def B(x):
        return mul(sub(x, ROOTS[J[0]]), sub(x, ROOTS[J[1]]))

    c, d = (ROOTS[j] for j in K)
    D = mul(sub(c, d), mul(A(c), A(d)))
    s, t = mul(B(c), A(d)), mul(B(d), A(c))
    answer = []
    for x in ROOTS:
        n0 = sub(mul(s, sub(x, d)), mul(t, sub(x, c)))
        n1 = sub(mul(mul(c, s), sub(x, d)), mul(mul(d, t), sub(x, c)))
        answer.append(((ZERO, ZERO), (mul(A(x), n0), mul(A(x), n1)),
                       (mul(D, B(x)), mul(mul(D, x), B(x)))))
    return answer


def doubled_inverse(i, j):
    # 2/(z^i-z^j), by a finite geometric sum; valid integrally.
    v = ZERO
    for k in range(8//gcd(16, j-i)):
        v = add(v, ROOTS[(k*(j-i)-i) % 16])
    assert mul(sub(ROOTS[i], ROOTS[j]), v) == scale(2, ONE)
    return v


def interpolate_eight(word):
    """Evaluate eight times the cubic interpolant on ANCHORS."""
    out = []
    for x in ROOTS:
        value = ZERO
        for i in ANCHORS:
            term = word[i]
            for j in ANCHORS:
                if j != i:
                    term = mul(term, mul(sub(x, ROOTS[j]), doubled_inverse(i, j)))
            value = add(value, term)
        out.append(value)
    assert all(out[i] == scale(8, word[i]) for i in ANCHORS)
    return out


def certificate():
    hs = values()
    uv = [hs[j][h] if h is not None else (ZERO, ZERO) for j, h in enumerate(OWNERS)]
    cores = [{j for j, h in enumerate(OWNERS) if h is not None and hs[j][h] == hs[j][i]}
             for i in range(3)]
    assert list(map(len, cores)) == [7, 7, 7]
    ordinary = []
    for j, owner in enumerate(OWNERS):
        if owner is None:
            continue
        for h in range(3):
            v = tuple(sub(a, b) for a, b in zip(hs[j][owner], hs[j][h]))
            if v != (ZERO, ZERO):
                ordinary.append((j, h, v))
    assert len(ordinary) == 24
    a = interpolate_eight([u for u, v in uv])
    b = interpolate_eight([v for u, v in uv])
    at = SUPPORT[4]
    du, dv = sub(scale(8, uv[at][0]), a[at]), sub(scale(8, uv[at][1]), b[at])
    alpha, beta = scale(8, dv), scale(-8, du)
    f = [sub(mul(dv, u), mul(du, v)) for u, v in zip(a, b)]
    for j in SUPPORT:
        assert add(mul(alpha, uv[j][0]), mul(beta, uv[j][1])) == f[j]
    # Nonjointness: four anchors determine both rows; the fifth has nonzero residual.
    assert (du, dv) != (ZERO, ZERO)
    vectors = [v for _, _, v in ordinary] + [(du, dv)]
    expressions = [det(u, v) for u, v in combinations(vectors, 2)]
    # The extra hole equation is different from every head's equation at its label.
    for h in range(3):
        expressions.append(sub(f[HOLE], add(mul(alpha, hs[HOLE][h][0]),
                                            mul(beta, hs[HOLE][h][1]))))
    # The three head values at the hole must remain pairwise distinct.
    expressions.append(det(hs[HOLE][1], hs[HOLE][2]))
    assert len(expressions) == 304
    norms, bad = set(), set()
    X = Symbol('X')
    for expression in expressions:
        n = norm(expression)
        assert n > 0
        assert n == abs(int(resultant(sum(c*X**i for i, c in enumerate(expression)), X**8+1, X)))
        norms.add(n)
        factors = factorint(n)
        assert all(prime(int(p)) for p in factors)
        assert prod(int(p)**int(e) for p, e in factors.items()) == n
        bad.update(map(int, factors))
    assert all(admissible_power(p, 27, 28) is None for p in bad if p != 2)
    assert all(admissible_power(p, 27, 28) is None for p in range(3, 2141, 2) if prime(p))
    assert prime(2141) and admissible_power(2141, 27, 28) == (12, 27)
    print('cores', [sorted(c) for c in cores])
    print('extra support', SUPPORT, 'anchors', ANCHORS, 'hole', HOLE)
    print('ordinary directions', len(ordinary), 'new fixed direction', 1, 'new hole directions', 3)
    print('minor/noncollision checks', len(expressions), 'distinct norms', len(norms))
    print('exceptional primes', sorted(bad))
    print('maximum norm bits', max(n.bit_length() for n in norms))
    print('all exceptional primes avoid budget 27; exact minimum characteristic 2141, attained at 2141**12')
    return hs, uv, cores, ordinary, alpha, beta, f


def finite_control(data):
    """Choose an actual hole point and verify all 28 witnesses by exact field arithmetic."""
    hs, uv, cores, ordinary, alpha, beta, f = data
    p, z = 2**128-159, pow(5, ((2**128-159)-1)//16, 2**128-159)
    def ev(a):
        return sum(c*pow(z, i, p) for i, c in enumerate(a)) % p
    hv = [[tuple(ev(a) for a in h) for h in row] for row in hs]
    rows = [tuple(ev(a) for a in row) for row in uv]
    alpha, beta, f = ev(alpha), ev(beta), list(map(ev, f))
    assert alpha and beta
    ordinary_labels = {-ev(v[0])*pow(ev(v[1]), -1, p) % p if ev(v[1]) else p
                       for _, _, v in ordinary}
    extra = beta*pow(alpha, -1, p) % p
    assert len(ordinary_labels) == 24 and extra not in ordinary_labels
    assert all((hv[HOLE][h][0]+extra*hv[HOLE][h][1]-f[HOLE]*pow(alpha, -1, p)) % p
               for h in range(3))
    hole_labels = []
    for y in range(1000):
        x = (f[HOLE]-beta*y)*pow(alpha, -1, p) % p
        if any(y == hv[HOLE][h][1] for h in range(3)):
            continue
        labels = [-(x-hv[HOLE][h][0])*pow(y-hv[HOLE][h][1], -1, p) % p for h in range(3)]
        if len(set(labels)) == 3 and not set(labels) & (ordinary_labels | {extra}):
            hole_labels = labels
            rows[HOLE] = (x, y)
            break
    assert len(hole_labels) == 3
    labels = ordinary_labels | {extra} | set(hole_labels)
    assert len(labels) == 28
    # All displayed directions happen to be finite in this control.
    assert p not in labels
    for j, h, v in ordinary:
        g = -ev(v[0])*pow(ev(v[1]), -1, p) % p
        assert all((rows[t][0]+g*rows[t][1]-hv[t][h][0]-g*hv[t][h][1]) % p == 0
                   for t in cores[h] | {j})
        assert rows[j] != hv[j][h]
    for h, g in enumerate(hole_labels):
        assert all((rows[t][0]+g*rows[t][1]-hv[t][h][0]-g*hv[t][h][1]) % p == 0
                   for t in cores[h] | {HOLE})
        assert rows[HOLE] != hv[HOLE][h]
    assert all((alpha*rows[t][0]+beta*rows[t][1]-f[t]) % p == 0 for t in SUPPORT+(HOLE,))
    print('reference-prime control: 28 finite labels; hole second coordinate', rows[HOLE][1])


def template_census(data):
    """All seven-hit decoders on the fixed fifteen sites, at the reference prime.

    The graph-rank transfer in sixteen-cubic-extra.md makes this an exact
    template upper bound in characteristic greater than 2**96.
    """
    hs, uv, _, _, _, _, _ = data
    p = 2**128-159
    z = pow(5, (p-1)//16, p)
    xs = [pow(z, j, p) for j in range(16)]
    def ev(a):
        return sum(c*pow(z, i, p) for i, c in enumerate(a)) % p
    hv = [[tuple(ev(a) for a in h) for h in row] for row in hs]
    rows = [tuple(ev(a) for a in row) for row in uv]
    fixed = [j for j in range(16) if j != HOLE]
    candidates, joint, old = {}, set(), set()
    for T in combinations(fixed, 4):
        predictions = []
        for j in range(16):
            pair = [0, 0]
            for i in T:
                weight = 1
                for k in T:
                    if k != i:
                        weight = weight*(xs[j]-xs[k])*pow(xs[i]-xs[k], -1, p) % p
                pair = [(a+weight*b) % p for a, b in zip(pair, rows[i])]
            predictions.append(tuple(pair))
        core, groups = [], {}
        for j in fixed:
            du, dv = [(a-b) % p for a, b in zip(rows[j], predictions[j])]
            if not du and not dv:
                core.append(j)
            else:
                g = -du*pow(dv, -1, p) % p if dv else p
                groups.setdefault(g, []).append(j)
        if len(core) >= 7:
            joint.add(tuple(predictions))
        for g, hits in groups.items():
            if len(core)+len(hits) < 7:
                continue
            word = tuple((a+g*b) % p if g != p else b for a, b in predictions)
            candidates[g, word] = tuple(sorted(core+hits))
            if len(core)+len(hits) >= 8:
                old.add(g)
    assert len(joint) == 3
    assert joint == {tuple(row[h] for row in hv) for h in range(3)}
    extra = []
    for (g, word), hits in candidates.items():
        head_words = [tuple((row[h][0]+g*row[h][1]) % p if g != p else row[h][1]
                            for row in hv) for h in range(3)]
        if word not in head_words:
            extra.append((g, word, hits))
    assert len(candidates) == 25 and len(old) == 24 and len(extra) == 1
    assert extra[0][0] not in old and extra[0][2] == SUPPORT
    print('complete fifteen-site census: 3 joint heads, 24 old labels, 1 outside seven-hit decoder')
    print('exact maximum over all hole choices in this template: 28, under the graph-rank guard')


if __name__ == '__main__':
    reference_prime_certificate()
    data = certificate()
    finite_control(data)
    template_census(data)
