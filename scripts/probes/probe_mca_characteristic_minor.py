"""Check the integer minor and the cyclotomic and BLS equations independently."""

import argparse
from math import prod

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

P = int("73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001", 16)
assert (
    P == 52435875175126190479447740508185965837690552500527637822603658699938581184513
)
# Use right truncations of P to define the addition table.
add = {(0, 0)}
v = P
while v > 1:
    u = v // 2
    if v % 2:
        add.update([(v - 1, 0), (v - 1, 1)])
    add.update([(u, u), (u, 0), (0, u)])
    v = u


def incidence(i, j):
    return {("a", i): 1, ("b", j): 1, ("c", (i + j) % P): -1}


system = [incidence(i, j) for i, j in sorted(add)]
cols = set().union(*system)
assert len(cols) == 1031 and len(system) == 1029
# Eliminate by substitution of unit pivots with small fill.
gauge = {("a", 0), ("b", 0)}
rows = [{x: v for x, v in r.items() if x not in gauge} for r in system]


def reduce_matrix(rows):
    adj = {}
    for i, row in enumerate(rows):
        for j in row:
            adj.setdefault(j, set()).add(i)
    assert len(adj) == len(rows)
    while len(adj) > 1:
        # Pick a unit from a shortest row, preferring a rare column.
        choice = min(
            (
                (len(row), len(adj[j]), i, j)
                for i, row in enumerate(rows)
                for j, a in row.items()
                if abs(a) == 1
            ),
            default=None,
        )
        assert choice
        _, _, i, j = choice
        pivot = rows[i]
        rows[i] = {}
        for a in pivot:
            adj[a].remove(i)
        for h in list(adj[j]):
            row = rows[h]
            c = row[j] * pivot[j]
            for a, b in pivot.items():
                w = row.get(a, 0) - c * b
                if w:
                    row[a] = w
                    adj[a].add(h)
                else:
                    row.pop(a, None)
                    adj[a].discard(h)
        assert not adj[j]
        del adj[j]
    return [abs(v) for row in rows for v in row.values()]


assert reduce_matrix(rows) == [P]
print("gauge-fixed determinant magnitude", P, "unit pivots", len(system) - 1)


# Use a phase chosen by explicitly alternating signs. Test all 106
# locators in Z[Z]/(Z^128+1), with no floating arithmetic.
def data(a, b):
    def expand(s):
        return {j for i in s for j in [i // 2, 128 - i // 2]}

    omit = expand({a, b})
    both = expand(omit)
    signs = {j: (1 if j % 3 else -1) for j in range(1, 128) if j not in both | omit}
    signs[32] = -1
    signs.update({j: 1 if j % 2 == 0 else -1 for j in range(1, 25)})
    signs.update({1: 1, 2: -1})
    return signs, both, omit


def phase(S):
    return sum(i * d for i, d in S.items()) % 512, sum(S.values()) % 4


def residues(S, both):
    return {j * d % 256 for j, d in S.items()} | both | {256 - j for j in both}


def flip(S, indices):
    return {j: (-d if j in indices else d) for j, d in S.items()}


s, f, e = data(100, 108)
correction = {(0, 0): set()}
for j in range(1, 25):
    correction.update(
        {((a + s[j] * j) % 256, 1 - b): ss | {j} for (a, b), ss in correction.items()}
    )
assert len(correction) == 512


def fixed(S, F):
    a, b = phase(S)
    j, k = phase(s)
    return residues(flip(S, correction[(a - j) // 2 % 256, (b - k) // 2 % 2]), F)


masks = [residues(s, f)]
for j in range(3, 25, 2):
    masks.append(residues(flip(s, {1, 2, j, j + 1}), f))
for j in sorted(s):
    if j > 24 and j != 32:
        masks.append(fixed(flip(s, {j}), f))
for u in (100, 108):
    S, F, _ = data(u, 116)
    for b in (-1, 1):
        masks.append(fixed({j: (b if j in e else d) for j, d in S.items()}, F))
assert len(masks) == 106


def signature(T):
    # Simultaneously track products at +1,-1 and 0 by signed cyclic shifts.
    x = [1] + [0] * 127
    y = x[:]
    for j in T:
        d = j % 128
        h = 1 if j < 128 else -1
        for a, V in [(1, x), (-1, y)]:
            W = V[128 - d :] + V[: 128 - d]
            V[:] = [
                a * v + (h if i < d else -h) * w for i, (v, w) in enumerate(zip(V, W))
            ]
    return tuple(x), tuple(y), sum(T) % 256


check = signature(masks[0])
seen = set()
for i, T in enumerate(masks):
    assert len(T) == 131 and not T & {0, 128, 32} and signature(T) == check
    if i >= 3:
        assert len(seen & T) >= 128
    seen |= T
assert len(seen) == 253
print(
    "exact cyclotomic locator tests", len(masks), "ordinary fibres covered", len(seen)
)
# Verify BLS labels using the actual derivative differences, including
# the two fresh labels used at the hole.
z = pow(7, (P - 1) // 256, P)
roots = [pow(z, j, P) for j in range(256)]
A, B, C = masks[:3]


def patch(T, y):
    def loc(D):
        return prod(y - roots[i] for i in D) % P

    def diff(D):
        return loc(D) * sum(pow(y - roots[i], -1, P) for i in D) % P

    if y in {1, P - 1}:
        return (diff(A) - diff(T)) * pow(2, -1, P) % P
    return (loc(A) - loc(T)) * pow(y**3 - y, -1, P) % P


def ratio(y):
    a, b, c = [patch(T, y) for T in masks[:3]]
    assert len({a, b, c}) == 3
    return (c - a) * pow(b - a, -1, P) % P


b = ratio(1)
a = (1 - b) % P
ratio(P - 1)
ratio(roots[32])


def value(t, i):
    return {"a": i * pow(a, -1, P), "b": 1 + i * pow(b, -1, P), "c": b + i}[t] % P


labels = {q: value(*q) for q in cols}
assert len(set(labels.values())) == len(cols)
for row in system:
    l, h, w = [labels[q] for q in row]
    x, y, z0 = (0, 1, b)
    U = (x * h - y * l) * pow(h - l, -1, P) % P
    W = (y - x) * pow(h - l, -1, P) % P
    assert W and (U + l * W) % P == x and (U + h * W) % P == y and (U + w * W) % P == z0
print("BLS arithmetic labels and equations", len(labels), len(system))
