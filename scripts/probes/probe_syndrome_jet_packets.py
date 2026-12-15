"""Check the seven-label witness in syndrome-depth.md on the grid F_17^×."""

import argparse
from collections import Counter
from itertools import combinations, product
from math import comb

Q = 17
FIELD = range(Q)
GRID = range(1, Q)
ROOTS = (0, 1, 2, 3, 8, 12)
ZERO = (0, 0, 0)
# Coefficients of zero and of (T - a)^2, in ascending order.
LABELS = (ZERO,) + tuple((a * a % Q, -2 * a % Q, 1) for a in ROOTS)


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def dot(v, w):
    return sum(a * b for a, b in zip(v, w, strict=True)) % Q


def projected(rows):
    """Count different slopes and coincident unordered pairs after row projection."""
    counts = Counter(tuple(dot(v, row) for row in rows) for v in LABELS)
    pairs = sum(comb(n, 2) for n in counts.values())
    require(len(LABELS) ** 2 <= len(counts) * (len(LABELS) + 2 * pairs), "second moment")
    return len(counts), pairs


def greedy_row():
    """Process linear forms in order of their final nonzero coefficient."""
    groups = [[], [], []]
    for u, v in combinations(LABELS, 2):
        diff = tuple((a - b) % Q for a, b in zip(u, v, strict=True))
        groups[max(i for i, a in enumerate(diff) if a)].append(diff)
    row = [0, 0, 0]
    for i, group in enumerate(groups):
        forbidden = Counter(-dot(row, v) * pow(v[i], -1, Q) % Q for v in group)
        row[i] = min(FIELD, key=forbidden.__getitem__)
        require(forbidden[row[i]] * Q <= len(group), "greedy choice")
    return tuple(row)


def verify():
    # For a slope vector v, the three rows of the codeword are v_i times X - 1.
    def word(v):
        return [tuple((x - 1) * c % Q for c in v) for x in GRID]

    words = [word(v) for v in LABELS]
    centre = [ZERO] + [words[(i - 1) % 7][i] for i in range(1, 16)]
    errors = [sum(x != y for x, y in zip(w, centre, strict=True)) for w in words]
    require(errors == [12] + [13] * 6, "common radius")
    # All rows vanish at 1 and 2, so any combination in the code vanishes identically.
    require(centre[:2] == [ZERO, ZERO], "two roots")
    require(
        all(any(dot(z, v) for v in centre) for z in product(FIELD, repeat=3) if z != ZERO),
        "row syndrome rank",
    )

    one, two = [], []
    for a in FIELD:
        value = (1, a, a * a % Q)
        derivative = (0, 1, 2 * a % Q)
        one.append(projected((value,)))
        two.append(projected((value, derivative)))
    require(Counter(n for n, _ in one) == {4: 1, 5: 2, 6: 14}, "scalar packet counts")
    require(Counter(n for n, _ in two) == {6: 6, 7: 11}, "depth-two packet counts")
    for depth, packets in enumerate((one, two), 1):
        bound = 2 // depth
        require(sum(p for _, p in packets) <= comb(7, 2) * bound, "packet collision count")
        require(max(n for n, _ in packets) * (Q + 6 * bound) >= Q * 7, "packet transfer")

    row = greedy_row()
    require(projected((row,)) == (7, 0), "scalar separation")
    print("Errors per word", errors)
    print("Labels retained at depth one", sorted(Counter(n for n, _ in one).items()))
    print("Labels retained at depth two", sorted(Counter(n for n, _ in two).items()))
    print("Separating scalar row", row)


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    verify()
