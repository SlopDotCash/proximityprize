#!/usr/bin/env python3
"""Exact certificate for new smooth [16,4] MCA cutoffs at budgets 18--26.

Default: integral cyclotomic certificate, independent resultants, exact
prime-power exclusions, and a direct prime-field witness check.
--upper: also replay the existing seven-error census retaining 307,311,313.
All generated C++ and executables stay under /tmp; no shared source is edited.
"""
import argparse
from itertools import combinations
from math import isqrt
from pathlib import Path
import subprocess
import tempfile

from sympy import Symbol, factorint, resultant

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

ZERO = (0,) * 8
ONE = (1,) + (0,) * 7
ROOTS = tuple(tuple((1 if j < 8 else -1) if i == j % 8 else 0
                    for i in range(8)) for j in range(16))
I, J, K = (12, 5), (9, 3), (15, 11)
OWNERS = (0, 1, 1, 0, 2, 0, 0, 1, 0, 0, None, 1, 0, 2, 2, 1)
BAD_PRIMES = {2, 3, 7, 17, 31, 47, 79, 97, 113, 127, 191, 193, 223,
              239, 241, 257, 271, 337, 367, 433, 449}
Q = 2**128


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def mul(a, b):
    n = len(a)
    assert len(b) == n
    c = [0] * n
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[(i + j) % n] += x * y * (1 if i + j < n else -1)
    return tuple(c)


def det(a, b):
    return sub(mul(a[0], b[1]), mul(a[1], b[0]))


def norm(a):
    """Norm by successive relative norms, with no numerical approximation."""
    while len(a) > 1:
        even, odd = a[::2], a[1::2]
        oo = mul(odd, odd)
        # Multiplication by Y in Z[Y]/(Y^(n/2)+1).
        yoo = (-oo[-1],) + oo[:-1]
        a = sub(mul(even, even), yoo)
    return abs(a[0])


def prime(p):
    return p >= 2 and all(p % d for d in range(2, 1 + isqrt(p)))


def admissible_power(p, lo=18, hi=27, order=16):
    q, r = p, 1
    while q < lo * Q:
        q *= p
        r += 1
    # p>=3 and hi/lo<3: no subsequent power can enter the window.
    assert p * lo >= hi
    return (r, q // Q) if q < hi * Q and (q - 1) % order == 0 else None


def heads():
    a, b = (ROOTS[i] for i in I)
    u, v = (ROOTS[i] for i in J)
    c, d = (ROOTS[i] for i in K)

    def A(x):
        return mul(sub(x, a), sub(x, b))

    def B(x):
        return mul(sub(x, u), sub(x, v))

    D = mul(sub(c, d), mul(A(c), A(d)))
    s, t = mul(B(c), A(d)), mul(B(d), A(c))
    values = []
    for x in ROOTS:
        n0 = sub(mul(s, sub(x, d)), mul(t, sub(x, c)))
        n1 = sub(mul(mul(c, s), sub(x, d)), mul(mul(d, t), sub(x, c)))
        hs = ((ZERO, ZERO), (mul(A(x), n0), mul(A(x), n1)),
              (mul(D, B(x)), mul(mul(D, x), B(x))))
        rhs = mul(mul(mul(mul(D, sub(s, t)), A(x)), B(x)),
                  mul(sub(x, c), sub(x, d)))
        assert det(hs[1], hs[2]) == rhs
        values.append(hs)
    assert norm(D) and norm(sub(s, t))
    return values


def integral_certificate():
    values = heads()
    cores = []
    for h in range(3):
        core = {j for j, owner in enumerate(OWNERS)
                if owner is not None and values[j][h] == values[j][owner]}
        assert len(core) == 7
        cores.append(core)
    assert [sorted(c) for c in cores] == [
        [0, 3, 5, 6, 8, 9, 12], [1, 2, 5, 7, 11, 12, 15],
        [3, 4, 9, 11, 13, 14, 15]]
    labels = []
    for j, owner in enumerate(OWNERS):
        if owner is None:
            continue
        for h in range(3):
            vector = tuple(sub(x, y) for x, y in zip(values[j][owner], values[j][h]))
            if vector == (ZERO, ZERO):
                continue
            if all(det(vector, r[2]) != ZERO for r in labels):
                labels.append((j, h, vector))
    assert len(labels) == 24
    expressions = [det(a[2], b[2]) for a, b in combinations(labels, 2)]
    hole = 10
    # At the hole all three head values are different and noncollinear.
    expressions.append(det(values[hole][1], values[hole][2]))
    X = Symbol('X')
    primes, norms = set(), set()
    for a in expressions:
        n = norm(a)
        assert n > 0
        # Independently compute the same norm as an integral resultant.
        assert n == abs(int(resultant(sum(v * X**i for i, v in enumerate(a)), X**8 + 1, X)))
        norms.add(n)
        factors = factorint(n)
        assert all(prime(int(p)) for p in factors)
        product = 1
        for p, e in factors.items():
            product *= int(p)**int(e)
            primes.add(int(p))
        assert product == n
    assert primes == BAD_PRIMES
    assert all(admissible_power(p) is None for p in primes if p != 2)
    small = {p: admissible_power(p) for p in range(3, 449, 2)
             if prime(p) and admissible_power(p) is not None}
    assert small == {307: (16, 18), 311: (16, 22), 313: (16, 24)}
    print('cores', [sorted(c) for c in cores])
    print('ordinary projective labels', len(labels), 'minor checks', len(expressions))
    print('distinct norms', len(norms), 'collision primes', sorted(primes))
    print('eligible characteristics below 449', small)
    for order in (16, 32, 64):
        rows = []
        for B in range(16, 27):
            p = 3
            while not (prime(p) and admissible_power(p, B, B + 1, order)):
                p += 2
            r, _ = admissible_power(p, B, B + 1, order)
            rows.append((B, p, r))
        print('exact minimum characteristics, order', order, rows)
    return values, cores, labels


def field_check(values, cores, labels):
    """Independent ordinary prime-field witness, including the hole and a chart.

This control is not used for the all-characteristic conclusion.
"""
    p, z = 65537, pow(3, 4096, 65537)
    assert pow(z, 8, p) == p - 1

    def ev(a):
        return sum(v * pow(z, i, p) for i, v in enumerate(a)) % p

    vv = [[tuple(ev(a) for a in h) for h in row] for row in values]

    # Recover each cubic independently from four evaluations and check all
    # sixteen sites. This does not reuse the polynomial construction.
    xs = [pow(z, j, p) for j in range(16)]
    for h in range(3):
        for coordinate in range(2):
            coeff = [0] * 4
            for i in range(4):
                basis, denominator = [1], 1
                for j in range(4):
                    if j == i:
                        continue
                    new = [0] * (len(basis) + 1)
                    for k, v in enumerate(basis):
                        new[k] = (new[k] - xs[j] * v) % p
                        new[k + 1] = (new[k + 1] + v) % p
                    basis = new
                    denominator = denominator * (xs[i] - xs[j]) % p
                scale = vv[i][h][coordinate] * pow(denominator, -1, p) % p
                coeff = [(v + scale * w) % p for v, w in zip(coeff, basis)]
            assert all(sum(v * pow(x, k, p) for k, v in enumerate(coeff)) % p
                       == vv[j][h][coordinate] for j, x in enumerate(xs))

    def direction(a, b):
        u, v = ((a[i] - b[i]) % p for i in range(2))
        assert u or v
        return None if v == 0 else -u * pow(v, -1, p) % p

    old = {direction(vv[j][OWNERS[j]], vv[j][h]) for j, h, _ in labels}
    assert len(old) == 24
    hole = next((u, v) for u in range(100) for v in range(100)
                if (u, v) not in vv[10]
                and len({direction((u, v), h) for h in vv[10]}) == 3
                and not old & {direction((u, v), h) for h in vv[10]})
    rows = [hole if owner is None else vv[j][owner] for j, owner in enumerate(OWNERS)]
    certs = [(j, h) for j, h, _ in labels] + [(10, h) for h in range(3)]
    all_dirs = {direction(rows[j], vv[j][h]) for j, h in certs}
    assert len(all_dirs) == 27
    # Choose a row shear (u,v)->(u,v+c*u) with no vertical target.
    shear = next(c for c in range(28) if all(
        (rows[j][1] - vv[j][h][1] + c * (rows[j][0] - vv[j][h][0])) % p
        for j, h in certs))
    transform = lambda a: (a[0], (a[1] + shear * a[0]) % p)
    rows = list(map(transform, rows))
    vv = [[transform(h) for h in hs] for hs in vv]
    gammas = []
    for j, h in certs:
        g = direction(rows[j], vv[j][h])
        assert g is not None and j not in cores[h]
        hits = {i for i in range(16)
                if (rows[i][0] + g * rows[i][1] - vv[i][h][0] - g * vv[i][h][1]) % p == 0}
        assert cores[h] | {j} <= hits and len(hits) >= 8
        assert rows[j] != vv[j][h]
        gammas.append(g)
    assert len(set(gammas)) == 27
    print('independent prime-field control: 27 finite labels; hole', hole, 'shear', shear)


def replay_upper():
    source = Path(__file__).resolve().parent / 'sixteen_cubics/mca_seven.cpp'
    code = source.read_text()
    replacements = {
        'if (x < 449)': 'if (x < 307)',
        'if (i >= 449)': 'if (i >= 449 || i == 307 || i == 311 || i == 313)',
        'if (x >= 449)': 'if (x >= 449 || x == 307 || x == 311 || x == 313)',
    }
    for old, new in replacements.items():
        assert code.count(old) == 1, 'Upper certificate changed; review the adapter'
        code = code.replace(old, new)
    # The old budget-16/17 guard is an independent valid check, left intact.
    with tempfile.TemporaryDirectory(prefix='lane31-upper-', dir='/tmp') as tmp:
        cpp, exe = Path(tmp) / 'upper.cpp', Path(tmp) / 'upper'
        cpp.write_text(code)
        subprocess.run(['c++', '-std=c++17', '-O3', '-Wall', '-Wextra', '-Werror',
                        '-fsanitize=undefined', '-fno-sanitize-recover=all', str(cpp), '-o', str(exe)], check=True)
        subprocess.run([str(exe)], check=True)
    print('seven-error upper bound replay passed with 307,311,313 retained')


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--upper', action='store_true')
    args = parser.parse_args()
    field_check(*integral_certificate())
    if args.upper:
        replay_upper()


if __name__ == '__main__':
    main()
