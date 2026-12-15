"""Exact finite check of a supported pole transfer on the nonzero field elements."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from itertools import combinations

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

p = 257
assert all(p % d for d in range(2, 17))
domain = list(range(1, p))
rows = [
    {x: 0 for x in domain},
    {x: -8 * x * (x**2 + 1) % p for x in domain},
    {x: ((x - 1) ** 4 - 16) % p for x in domain},
]
assert all((rows[2][x] - rows[1][x] - (x + 1) ** 4 + 16) % p == 0 for x in domain)
marks = [set() for _ in rows]
center = {}
for i, j in combinations(range(3), 2):
    hits = {x for x in domain if rows[i][x] == rows[j][x]}
    assert (
        hits
        == {
            (0, 1): {16, p - 16},
            (0, 2): {3, p - 1, 33, p - 31},
            (1, 2): {1, p - 3, 31, p - 33},
        }[i, j]
    )
    assert not hits.intersection(center)
    for x in hits:
        center[x] = rows[i][x]
    marks[i].update(hits)
    marks[j].update(hits)
remaining = sorted(set(domain) - set(center))
assert len(remaining) == 246
for index, x in enumerate(remaining):
    i = index // 82
    center[x] = rows[i][x]
    marks[i].add(x)
assert list(map(len, marks)) == [88, 88, 90]
assert all(
    s == {x for x in domain if center[x] == row[x]} for s, row in zip(marks, rows)
)


# After subtracting row zero there are 12 coefficients for two quintics.
# The two affine multiples are independent, so rank 10 verifies exactness.
def rank(mat):
    a = [r[:] for r in mat]
    m = 0
    for j in range(len(a[0])):
        h = next((i for i in range(m, len(a)) if a[i][j] % p), None)
        if h is None:
            continue
        a[m], a[h] = a[h], a[m]
        inv = pow(a[m][j], -1, p)
        a[m] = [c * inv % p for c in a[m]]
        for i in range(m + 1, len(a)):
            a[i] = [(c - a[i][j] * d) % p for c, d in zip(a[i], a[m])]
        m += 1
    return m


equations = []
for i, j in combinations(range(3), 2):
    for x in marks[i] & marks[j]:
        equations.append(
            [
                ((int(i == b) - int(j == b)) * pow(x, d, p)) % p
                for b in (1, 2)
                for d in range(6)
            ]
        )
assert rank(equations) == 10
for index in (0, 5):
    assert rank(equations + [[int(t == index) for t in range(12)]]) == 10

# Each residual below is a linear functional in the finite label.
U = {x: center[x] * pow(x, -2, p) % p for x in domain}
V = {x: (center[x] - rows[2][x]) * pow(x, -1, p) % p for x in domain}
W = {x: (U[x] + V[x]) % p for x in domain}


def errors(word, sites):
    xs = sorted(sites)
    coeff = [word[x] for x in xs[:5]]
    for degree in range(1, 5):
        for j in range(4, degree - 1, -1):
            coeff[j] = (
                (coeff[j] - coeff[j - 1]) * pow(xs[j] - xs[j - degree], -1, p) % p
            )

    def predict(x):
        value = 0
        for c, t in reversed(list(zip(coeff, xs[:5]))):
            value = (c + (x - t) * value) % p
        return value

    return [(word[x] - predict(x)) % p for x in xs]


labels = []
for sites in marks:
    a, b = errors(U, sites), errors(W, sites)
    assert any(b)
    legal = [h for h in range(p) if all((x + h * y) % p == 0 for x, y in zip(a, b))]
    assert len(legal) == 1
    labels.append(legal[0])
assert labels == [0, 8 * pow(7, -1, p) % p, p - 1] and len(set(labels)) == 3
print(
    "Fixed supports",
    list(map(len, marks)),
    "rank",
    rank(equations),
    "distinct finite labels",
    labels,
)
