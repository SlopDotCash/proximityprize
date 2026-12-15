"""Check the BLS arithmetic and the agreement masks for all 512 phases."""

import argparse
from collections import Counter
from math import prod

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
if not __debug__:
    raise RuntimeError("Run with assertions enabled")


p = 52435875175126190479447740508185965837690552500527637822603658699938581184513
m = 1 << 22
n, k = 256 * m, 128 * m
budget = p >> 128
z = pow(7, (p - 1) // 256, p)
assert pow(z, 128, p) == p - 1 and (p - 1) % n == 0
# Numerical inputs only from the two-pole certificate, no enumeration.
N = 23125839625857636375866681264198123520
E = 23224916803846013329711220740532994048
T0 = 255556469576164972033678296527056
D7 = N - (E - N) // 2
assert 2 * D7 == 3 * N - E
M = (2 * (D7 - T0) + 511) // 512
assert M == 90140802657788561460829600967711568
r, g = 1710, 2452
slack = m - r * g
t = 131 * m + m - 1 + g
assert n - t == 520091245 and slack == 1384 and r * M >= budget + 1
print("threshold, budget, excess", t, budget, r * M - budget)


def arithmetic():
    # For each binary prefix certify the increment as an integer combination
    # of the edge equations, after subtraction of the origin equation.
    # Record C_i-C_0 in units of C_1-C_0. Do not reduce these units mod p.
    edges = set()

    def edge(i, j):
        h = (i + j) % p
        edges.add((i, j, h))
        return h

    edge(0, 0)
    units = {0: 0, 1: 1}
    prefix = 1
    for digit in bin(p)[3:]:
        i = prefix
        assert edge(i, 0) == edge(0, i) == i
        d = edge(i, i)
        assert d == 2 * i < p
        units[d] = 2 * units[i]
        prefix = d
        if digit == "1":
            assert edge(d, 0) == d and (0, 1, 1) in edges
            prefix = edge(d, 1)
            v = units[d] + units[1]
            if prefix:
                units[prefix] = v
            else:
                assert v == p and units[0] == 0
        assert prefix == 0 or units[prefix] == prefix
    assert prefix == 0
    return sorted(edges)


edges = arithmetic()
uses = [Counter(e[j] for e in edges) for j in range(3)]
labels = sum(map(len, uses))
assert len(edges) == 1029 <= slack and labels == 1031 < r
# Repeat the origin triple on the remaining + sites.
assert labels == sum(len(c) for c in uses)
edges += [(0, 0, 0)] * (slack - len(edges))
counts = [Counter(e[j] for e in edges) for j in range(3)]
assert all(max(c.values()) <= g for c in counts)
print(
    "actual + sites, maximum incidence", len(edges), [max(c.values()) for c in counts]
)
# Cover the - surplus and hole with A,B from two fresh groups, displacing
# at most one of A,B,C per group site.
assert slack + 1 <= g and r >= 2


# Compute masks independently via paths in the inverse-pair tree.
def children(j):
    return (j // 2, 128 - j // 2)


def pattern(i, j):
    empty = {v for a in (i, j) for v in children(a)}
    double = {v for a in empty for v in children(a)}
    assert len(empty) == 4 and len(double) == 8 and min(empty | double) > 24
    assert not (empty & double) and 32 not in empty | double
    return empty, double


seed = (1, -2, -3, 4) + tuple((-1) ** i * i for i in range(5, 25))
E0, F0 = pattern(100, 108)
free = sorted(set(range(25, 128)) - E0 - F0 - {32})


def variants(init):
    # Direct sign assignment, indexed by actual phase, not subset sums.
    table = {(0, 0): ()}
    for v in init:
        table = {
            ((a + w) % 512, (b + s) % 4): u + (w,)
            for (a, b), u in table.items()
            for s, w in ((1, abs(v)), (-1, -abs(v)))
        }
    return table


def phi(u):
    return sum(u) % 512, sum(1 if v > 0 else -1 for v in u) % 4


def mask(u, F):
    T = {v % 256 for v in u} | F | {256 - v for v in F}
    assert len(T) == 131 and not T & {0, 128, 32}
    return T


def toggle(u, indices):
    return tuple(-v if abs(v) in indices else v for v in u)


def signatures(T):
    return tuple(prod(a - pow(z, j, p) for j in T) % p for a in (0, 1, -1))


def derivative(T, a):
    return sum(pow(a - pow(z, j, p), -1, p) for j in T) % p


def fit(u, phase, table):
    a, b = phi(u)
    h, l = phase
    return u + table[(h - a) % 512, (l - b) % 4]


small = variants(seed)
big = variants(free)
all_phases = {(a, b) for a in range(0, 512, 2) for b in (1, 3)}
assert len(small) == len(big) == 512
assert {phi(seed + (-32,) + u) for u in big.values()} == all_phases
ordinary = set(range(256)) - {0, 128, 32}


def verify(phase, direct):
    s = fit(seed + (-32,), phase, big)
    u = [s, toggle(s, {1, 2, 3, 4}), toggle(s, {1, 2, 5, 6})]
    assert all(phi(v) == phase for v in u)
    A, B, C = [mask(v, F0) for v in u]
    overlaps = [A & B, A & C, B & C]
    assert all(len(T) * m + m - 1 == k - 1 for T in overlaps)
    assert len({frozenset(T) for T in overlaps}) == 3
    covered = A | B | C
    steps = []

    def extend(v, F):
        assert phi(v) == phase
        T = mask(v, F)
        assert len(T & covered) * m >= k
        if T - covered:
            covered.update(T)
            steps.append(T)

    for i in range(7, 25, 2):
        extend(toggle(s, {1, 2, i, i + 1}), F0)
    for i in free:
        extend(fit(toggle(s[24:], {i}), phase, small), F0)
    for parent in (100, 108):
        E, F = pattern(parent, 116)
        for sign in (1, -1):
            tail = (-32,) + tuple(
                sign * i if i in E0 else i
                for i in range(25, 128)
                if i not in E | F | {32}
            )
            extend(fit(tail, phase, small), F)
    assert covered == ordinary
    if direct:
        sig = signatures(A)
        assert all(signatures(T) == sig for T in [B, C] + steps)
        for a in (1, -1):
            vals = [derivative(T, a) for T in [A, B, C]]
            assert len(set(vals)) == 3
            if a == 1:
                network_check(*vals)
    return len(steps)


def network_check(x, y, w):
    # Any affine change of the derivative coordinate gives the same relation.
    alpha = (y - w) * pow(y - x, -1, p) % p
    beta = (1 - alpha) % p
    rows = {}
    for i, j, h in edges:
        a, b, c = (
            i * pow(alpha, -1, p) % p,
            (1 + j * pow(beta, -1, p)) % p,
            (beta + h) % p,
        )
        for col, l, v in zip(range(3), (i, j, h), (a, b, c)):
            assert rows.setdefault((col, l), v) == v
        slope = (b - a) * pow(y - x, -1, p) % p
        assert slope and (a + slope * (w - x)) % p == c
    assert len(set(rows.values())) == labels


steps = Counter(
    verify(ph, ph in [(0, 1), (178, 3), (510, 1)]) for ph in sorted(all_phases)
)
print("phases by number of propagation masks", steps)
assert max(steps) * 2 + 2 <= r
# At most 3 mandatory anchors plus one propagation mask beyond the base
# palette per group. All arithmetic labels are already counted as anchors.
U = r * (M + 8)
assert 1 + (M + 4) * (U + labels) < p and 8 * r < budget
assert 3 * labels**2 < p
print("slope avoidance bound", 1 + (M + 4) * (U + labels), "<", p)
print("ok")
