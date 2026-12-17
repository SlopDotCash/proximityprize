#!/usr/bin/env python3
"""Check a sixteen-label attack by integer identities at eighth roots."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations, product

if not __debug__:
    raise SystemExit("Run with assertions enabled")

roots = [(0, 1, 2), (2, 3, 7), (0, 1, 3)]
assignment = (0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 2, 1)


def cross(a, b, x, y):
    # Expand G_a(w^x) G_b(w^y) - G_a(w^y) G_b(w^x) modulo w^8-1.
    c = [0] * 8
    for sign, u, v in [(1, x, y), (-1, y, x)]:
        args = [u] * len(a) + [v] * len(b)
        for bits in product(range(2), repeat=len(args)):
            j = sum(r if k else s for r, s, k in zip(a + b, args, bits, strict=True))
            c[j % 8] += sign * (-1) ** sum(bits)
    return c


for a, b, x, y in [((0, 1), (3, 7), 5, 6), ((2, 7), (0, 1), 4, 5)]:
    row = cross(a, b, x, y)
    assert row[:4] == row[4:]
    print(f"reduced cross product at {x},{y} = {row}")

equality = {}
for i, j in combinations(range(4), 2):
    same = set()
    if j == 3:
        same.update(roots[i])
    else:
        assert roots[i] != roots[j] and 5 not in roots[i] + roots[j]
        for x in range(8):
            row = cross(roots[i], roots[j], 5, x)
            if row[:4] == row[4:]:
                same.add(x)
    # All differences are nonzero cubics or lower, so three roots suffice.
    assert len(same) == 3
    equality[i, j] = same

cores = []
for i in range(4):
    core = {
        j for j, a in enumerate(assignment)
        if i == a or j % 8 in equality[min(i, a), max(i, a)]
    }
    assert len(core) == 10
    cores.append(core)
assert not set.intersection(*cores)
for j in range(16):
    assert any(j not in c and len(c | {j}) == 11 for c in cores)
print("All sixteen labels have an eleven-site witness.")


def cap(n, k, e):
    assert 2 * e <= n - k
    return max(e + 1, (1 + (n - e) // (n - k + 1 - e)) * (1 + e // (n - k + 1 - 2 * e)))


assert [cap(*row) for row in [(16, 8, 4), (16, 4, 6), (16, 2, 6)]] == [15, 14, 7]
for k in [16, 8, 4, 2]:
    a = (32 - k) // 2
    assert cap(32, k, a - 1) <= 15 < 2 * (a + 1)
assert cap(64, 32, 14) == 15
assert 42 <= 64 - 16 and 42 <= 128 - 64
print("Apolar and three-support budget comparisons passed.")
