"""Full closed-list and support-deformation verification. Standard Python 3."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations
from math import prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


p, n, k, t, Q = 17, 14, 5, 7, 4
Y = (0, 0, 0, 0, 0, 2, 12, 4, 0, 11, 12, 12, 16, 13)
F = (
    (0, 1, 9, 6, 1),
    (4, 1, 15, 15, 16),
    (5, 9, 8, 4, 2),
    (7, 15, 9, 9, 9),
    (0, 10, 4, 1, 2),
)
Z = (10, 9, 2, 0, 13, 5, 13, 2, 10, 8, 12, 10, 11, 2)
G = (
    (10, 12, 7, 8, 7, 16),
    (10, 3, 15, 7, 5, 3),
    (6, 10, 0, 13, 12, 7),
    (4, 11, 4, 0, 7, 8),
    (10, 7, 0, 16, 6, 4),
)
D = range(n)


def ev(f, x):
    return sum(c * pow(x, j, p) for j, c in enumerate(f)) % p


def hits(y, f):
    return tuple(i for i in D if ev(f, i) == y[i])


def interp(T, y, x):
    return (
        sum(y[i] * prod((x - j) * pow(i - j, -1, p) for j in T if i != j) for i in T)
        % p
    )


S = [hits(Y, f) for f in F]
assert len(F) == len(set(F)) == p // Q + 1
assert all(len(s) == t and set(s) <= set(hits(Z, g)) for s, g in zip(S, G))
# Every degree < k polynomial hitting t positions is determined on some k-subset.
rows = {tuple(ev(f, i) for i in D) for f in F}
for T in combinations(D, k):
    r = tuple(interp(T, Y, i) for i in D)
    if sum(a == b for a, b in zip(r, Y)) >= t:
        assert r in rows
orig_sizes = [len({ev(f, z) for f in F}) for z in range(p)] + [len({f[-1] for f in F})]
assert max(orig_sizes) == p // Q
print("Original complete list projective image sizes", orig_sizes)
for z in range(n, p):
    # Any forced edge must be shared by both deformations.
    assert all(
        (ev(F[i], z), ev(G[i], z)) != (ev(F[j], z), ev(G[j], z))
        for i, j in combinations(range(len(F)), 2)
    )
    print("New labels at", z, [(-ev(g, z)) % p for g in G])
z = 14
assert len({ev(g, z) for g in G}) == len(F)
V = [pow(i - z, -1, p) for i in D]
U = [v * a % p for v, a in zip(V, Z)]
for s, g in zip(S, G):
    gamma = -ev(g, z) % p
    W = [(a + gamma * b) % p for a, b in zip(U, V)]
    assert all(interp(s[:k], W, i) == W[i] for i in s)
    assert any(interp(s[:k], V, i) != V[i] for i in s)
print("All five actual bad labels verified at z=14")

print("Rigid original family and a common-site exchange")
Q = 3
Y = (0, 0, 0, 0, 0, 4, 16, 2, 8, 10, 6, 13, 15, 15)
F = (
    (6, 12, 13, 16, 6),
    (0, 4, 10, 12, 8),
    (13, 13, 11, 0, 14),
    (0, 1, 5, 11, 14),
    (0, 6, 7, 1, 14),
    (4, 11, 11, 12, 13),
)
S = [hits(Y, f) for f in F]
assert len(F) == len(set(F)) == p // Q + 1
assert all(len(s) == t for s in S)
rows = {tuple(ev(f, i) for i in D) for f in F}
for T in combinations(D, k):
    r = tuple(interp(T, Y, i) for i in D)
    if sum(a == b for a, b in zip(r, Y)) >= t:
        assert r in rows
orig_sizes = [len({ev(f, z) for f in F}) for z in range(p)] + [len({f[-1] for f in F})]
assert max(orig_sizes) == p // Q
print("Original complete list projective image sizes", orig_sizes)


def rank(A):
    a = [list(r) for r in A]
    i = 0
    for j in range(n):
        v = next((r for r in range(i, len(a)) if a[r][j] % p), None)
        if v is None:
            continue
        a[i], a[v] = a[v], a[i]
        c = pow(a[i][j], -1, p)
        a[i] = [x * c % p for x in a[i]]
        for r in range(i + 1, len(a)):
            a[r] = [(x - a[r][j] * y) % p for x, y in zip(a[r], a[i])]
        i += 1
    return i


def constraints(T):
    return [
        [pow(prod(x - j for j in s if x != j), -1, p) if x in s else 0 for x in D]
        for s in T
    ]


C = constraints(S)
basis = [[pow(x, i, p) for x in D] for i in range(k + 1)] + [
    Y,
    [x * Y[x] % p for x in D],
]
assert all(sum(x * y for x, y in zip(c, v)) % p == 0 for c in C for v in basis)
assert rank(C) == 6 and rank(basis) == 8
print("Check rank", rank(C), "translation and multiplier rank", rank(basis))
S1 = [s if 0 in s else (0,) + s[1:] for s in S]
Z = (4, 3, 10, 12, 3, 12, 15, 13, 16, 8, 0, 11, 6, 0)
G = (
    (4, 14, 3, 3, 9, 0),
    (4, 14, 9, 14, 9, 4),
    (4, 1, 6, 14, 12, 7),
    (4, 7, 10, 5, 6, 15),
    (4, 15, 4, 1, 10, 2),
    (4, 12, 13, 15, 6, 7),
)
assert all(set(s) <= set(hits(Z, g)) for s, g in zip(S1, G))
assert rank(basis + [Z]) == 9
assert len({ev(g, z) for g in G}) == len(F)
V = [pow(i - z, -1, p) for i in D]
U = [v * a % p for v, a in zip(V, Z)]
for s, g in zip(S1, G):
    gamma = -ev(g, z) % p
    W = [(a + gamma * b) % p for a, b in zip(U, V)]
    assert all(interp(s[:k], W, i) == W[i] for i in s)
    assert any(interp(s[:k], V, i) != V[i] for i in s)
print("After exchange all six bad labels at z=14 verified", [-ev(g, z) % p for g in G])
