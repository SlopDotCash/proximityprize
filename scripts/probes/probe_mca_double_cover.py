#!/usr/bin/env python3
"""Exact small-prime control for the two degree-two covers; stdlib only.
Not a search for, or exclusion of, the actual MCA configuration.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

if not __debug__:
    raise SystemExit("Run with assertions enabled")
from itertools import product

P = 97


def trim(a):
    a = [v % P for v in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def add(a, b):
    return trim(
        [
            (a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
            for i in range(max(len(a), len(b)))
        ]
    )


def scale(a, c):
    return trim([v * c for v in a])


def sub(a, b):
    return add(a, scale(b, -1))


def mul(a, b):
    c = [0] * (len(a) + len(b) - 1) if a and b else []
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            c[i + j] = (c[i + j] + v * w) % P
    return trim(c)


def power(a, n):
    r = [1]
    for _ in range(n):
        r = mul(r, a)
    return r


def divmodp(a, b):
    a = trim(a)
    b = trim(b)
    q = [0] * max(0, len(a) - len(b) + 1)
    while a and len(a) >= len(b):
        j = len(a) - len(b)
        v = a[-1] * pow(b[-1], -1, P) % P
        q[j] = v
        a = sub(a, [0] * j + scale(b, v))
    return trim(q), a


def quo(a, b):
    q, r = divmodp(a, b)
    assert not r
    return q


def gcd(a, b):
    while b:
        a, b = b, divmodp(a, b)[1]
    return scale(a, pow(a[-1], -1, P)) if a else []


def deriv(a):
    return trim([i * a[i] for i in range(1, len(a))])


def rank(columns):
    rows = [
        [c[i] if i < len(c) else 0 for c in columns]
        for i in range(max(map(len, columns)))
    ]
    r = 0
    for j in range(len(columns)):
        pivot = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        rows[r] = [(v * pow(rows[r][j], -1, P)) % P for v in rows[r]]
        for i in range(len(rows)):
            if i != r:
                v = rows[i][j]
                rows[i] = [(u - v * w) % P for u, w in zip(rows[i], rows[r])]
        r += 1
    return r


# a=x^6+x^5+1; A is the terms x^9 through x^5 of a^(3/2).
a = [1, 0, 0, 0, 0, 1, 1]
A = [0] * 5 + [
    3 * pow(128, -1, P) % P,
    -pow(16, -1, P) % P,
    3 * pow(8, -1, P) % P,
    3 * pow(2, -1, P) % P,
    1,
]
F = sub(power(A, 2), power(a, 3))
b = divmodp(A, a)[1]
c = quo(sub(power(b, 2), F), a)
assert len(F) - 1 == 13
assert gcd(F, deriv(F)) == [1]
assert gcd(a, deriv(a)) == [1]
assert gcd(A, a) == [1]
assert len(c) - 1 == 7
# C:y^2=F, f=A+y, t=(y-b)/a.
# Verify both norm and the (2,7) equation a*t^2+2*b*t+c=0.
assert sub(power(A, 2), F) == power(a, 3)
assert add(sub(F, power(b, 2)), mul(a, c)) == []


def pairmul(u, v):
    return (
        add(mul(u[0], v[0]), mul(F, mul(u[1], v[1]))),
        add(mul(u[0], v[1]), mul(u[1], v[0])),
    )


def pairpow(u, n):
    r = ([1], [])
    for _ in range(n):
        r = pairmul(r, u)
    return r


f3 = pairpow((A, [1]), 3)
columns = []
for j in range(9):
    h = pairmul(f3, pairpow((scale(b, -1), [1]), j))
    columns.append(mul(power(a, 8 - j), h[1]))
r = rank(columns)
assert r == 9


# Independent verification: Frobenius/repeated evaluations produce same rank
# (degrees <97 so evaluation on the whole field is injective).
def ev(a, x):
    r = 0
    for v in reversed(a):
        r = (r * x + v) % P
    return r


assert max(map(len, columns)) <= 97
assert rank([[ev(c, x) for x in range(P)] for c in columns]) == 9

# Exact transformed-grid identity for all s and all omitted roots zeta.
G = [x for x in range(1, P) if pow(x, 32, P) == 1]
assert len(G) == 32
cases = 0
for s in range(P):
    for zeta in G:
        if s in G and s != zeta:
            continue  # infinity cannot be a retained site
        numerator = sub(power([1, s], 32), [0] * 32 + [1])
        K = quo(numerator, trim([1, s - zeta]))
        retained = [z for z in G if z != zeta]
        roots = [pow(z - s, -1, P) for z in retained]
        assert len(K) - 1 == 31 and gcd(K, deriv(K)) == [1]
        assert all(ev(K, x) == 0 for x in roots)
        cases += 1

assert cases == 2112
print(f"F{P}: rank {r}, {cases} transformed grids")
# New family: the sextic invariant exists, but is not squarefree.
B = [1, 0, 1]
U = [1, 1, 0, 1]
V = [1, 0, 0, 0, 1]
a = sub(power(U, 2), scale(power(B, 2), 4))
b = mul(B, V)
A = add(mul(power(B, 2), V), mul(a, U))
F = add(
    add(mul(power(B, 2), power(V, 2)), scale(mul(mul(a, U), V), 2)),
    scale(power(a, 2), 4),
)
c = scale(add(scale(mul(U, V), 2), scale(a, 4)), -pow(4, -1, P))
assert sub(power(A, 2), mul(F, power(B, 2))) == power(a, 3)
assert sub(power(b, 2), scale(mul(a, c), 4)) == F
assert len(a) == 7 and len(F) == 14 and len(c) == 8
assert gcd(a, deriv(a)) == [1] and gcd(F, deriv(F)) == [1]
assert gcd(a, F) == [1] and gcd(a, B) == [1]


def pm(u, v):
    return (
        add(mul(u[0], v[0]), mul(F, mul(u[1], v[1]))),
        add(mul(u[0], v[1]), mul(u[1], v[0])),
    )


def pp(u, n):
    r = ([1], [])
    for _ in range(n):
        r = pm(r, u)
    return r


f = (A, B)
nt = (scale(b, -1), [1])
r2n = pp(nt, 2)
r2n = (sub(r2n[0], scale(power(a, 2), 4)), r2n[1])
prod = pm(f, r2n)
assert prod[1] == []
H = quo(prod[0], scale(power(a, 2), 4))
assert len(H) == 11
assert H == scale(mul(a, V), pow(2, -1, P))
cols = []
for j in range(9):
    h = pm(pp(f, 3), pp(nt, j))
    cols.append(scale(mul(power(a, 8 - j), h[1]), pow(2, 8 - j, P)))
# R6=(t^2-1)^3, independently check coefficient relation.
r6 = [-1, 0, 3, 0, -3, 0, 1]
s = []
for j, v in enumerate(r6):
    s = add(s, scale(cols[j], v))
assert not s
r = rank(cols)


# Check via evaluations using a direct quadratic-ring recurrence, not columns.
def ev(v, x):
    z = 0
    for c0 in reversed(v):
        z = (z * x + c0) % P
    return z


def mnum(u, v, Fx):
    return ((u[0] * v[0] + Fx * u[1] * v[1]) % P, (u[0] * v[1] + u[1] * v[0]) % P)


ecols = [[] for _ in range(9)]
for x in range(P):
    ax = ev(a, x)
    if not ax:
        continue
    Fx = ev(F, x)
    ff = (ev(A, x), ev(B, x))
    ff3 = mnum(mnum(ff, ff, Fx), ff, Fx)
    tt = (-ev(b, x) * pow(2 * ax, -1, P) % P, pow(2 * ax, -1, P))
    z = (1, 0)
    for j in range(9):
        ecols[j].append(mnum(ff3, z, Fx)[1])
        z = mnum(z, tt, Fx)
re = rank(ecols)
assert r == re
assert re == 8
print(f"F{P}: rank {re}, repeated-root kernel verified")

# Independent finite checks of the overlap and connectivity inequalities.
for i, j in product((6, 7), repeat=2):
    if i > j or i == j == 6:
        continue
    others = [7] * 7 if i == 6 else [6] + [7] * 6
    for shared in range(i + 1):
        need = i + j - 2 * shared
        limit = sum(i + j + k - 17 - shared for k in others)
        if need <= limit:
            assert shared <= (1 if i == 6 else 2)
for degree in range(1, 8):
    assert [d for d in range(1, 8) if 7 % d == 0 and 7 // d < degree] in ([], [7])
print("All independent-triple pair capacities and degree alternatives passed")
