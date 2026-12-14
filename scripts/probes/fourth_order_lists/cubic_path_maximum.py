"""Maximum size-36 path and phase class on the order-128 quotient.

See docs/research/proximity-gap/cubic-path-maximum.md. Use assertions.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: cubic_path_maximum.py")


import json
from collections import Counter, defaultdict
from functools import cache
from itertools import pairwise, product
from math import isqrt

if __package__:
    from ..sponsor_ceilings import named_cubic
else:
    import sys
    from pathlib import Path

    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    from sponsor_ceilings import named_cubic


HEIGHT = 7
N = 1 << HEIGHT
SIZE = 36
MAXIMUM = 1257484486
DENOMINATOR = 2**SIZE * 3 ** (N - 1 - SIZE)


@cache
def phase(node):
    if node % 2:
        return 0
    left, right = named_cubic.a.children(node, N)
    return (node + phase(left) + phase(right)) % N


def scales(height):
    """Carry each copy of the standard child subtree to its actual root."""
    root = 1 << (height - 1)
    child = root // 2
    left, right = named_cubic.a.children(root, N)
    p, q = left // child, right // child
    assert p % 2 and q % 2 and (p * child, q * child) == (left, right)
    return p, q


def combine(left, right, height):
    """Table i accounts for exactly i selected ancestors above the root."""
    p, q = scales(height)
    shift = phase(1 << (height - 1))
    assert len(left) == len(right) == HEIGHT + 2 - height
    result = []
    for i in range(len(left) - 1):
        row = defaultdict(int)
        for bit in (0, 1):
            for (s, x), a in left[i + bit].items():
                for (t, y), b in right[i + bit].items():
                    size = s + t + bit
                    if height < HEIGHT or size == SIZE:
                        row[size, (p * x + q * y + bit * shift) % N] += a * b
        result.append(dict(row))
    return result


@cache
def small(target):
    """One target per pair of sibling leaves in the transported order."""
    if len(target) == 1:
        leaf = [
            {(target[0] - i, 0): 1} if target[0] - i in (0, 1) else {}
            for i in range(HEIGHT)
        ]
        return combine(leaf, leaf, 2)
    mid = len(target) // 2
    height = len(target).bit_length() + 1
    return combine(small(target[:mid]), small(target[mid:]), height)


def autocorrelation(row):
    # Subtract sizes in Z and phases in Z/128. Only the latter wrap.
    result = defaultdict(int)
    for (s, x), a in row.items():
        for (t, y), b in row.items():
            result[s - t, (x - y) % N] += a * b
    return result


def bound(table, height):
    """Ceiling of the normalized Fourier mean, using z = 2/3."""
    nodes = (1 << height) - 1
    rows = [
        {(s, x): a * 2**s * 3 ** (nodes - s) for (s, x), a in row.items()}
        for row in table
    ]
    assert len(rows) == HEIGHT + 1 - height >= 2
    while len(rows) > 2:
        corr = [autocorrelation(row) for row in rows]
        rows = [
            {k: 3 * a.get(k, 0) + 2 * b.get(k, 0) for k in a.keys() | b.keys()}
            for a, b in pairwise(corr)
        ]
    # Only the constant term of the final autocorrelation is needed.
    numerator = sum(
        factor * sum(value**2 for value in row.values())
        for factor, row in zip((3, 2), rows, strict=True)
    )
    return (numerator + DENOMINATOR - 1) // DENOMINATOR


def ordered_leaves(height):
    if height == 1:
        return (1,)
    return tuple(p * j % N for p in scales(height) for j in ordered_leaves(height - 1))


def control(scale):
    """Enumerate all subsets by following parents, independently of combine."""
    root = 8 * scale
    leaves = [scale * j % N for j in ordered_leaves(4)]
    assert sorted(leaves) == [j for j in range(1, N, 2) if (-2) ** 3 * j % N == root]
    nodes = sorted({(-2) ** i * j % N for j in leaves for i in range(4)})
    assert len(nodes) == 15
    index = {j: 1 << i for i, j in enumerate(nodes)}

    def ancestors(j):
        mask = index[j]
        while j != root:
            j = -2 * j % N
            mask |= index[j]
        return mask

    paths = [ancestors(j) for j in leaves]
    parents = [(j, ancestors(j)) for j in nodes if j % 2 == 0]
    direct = defaultdict(Counter)
    for mask in range(1 << len(nodes)):
        counts = [(mask & path).bit_count() for path in paths]
        if counts[::2] != counts[1::2]:
            continue
        residue = sum(j * (mask & path).bit_count() for j, path in parents) % N
        direct[tuple(counts[::2])][mask.bit_count(), residue] += 1

    assert len(direct) == 311
    for target in product(range(8), repeat=4):
        for i, row in enumerate(small(target)):
            shifted = tuple(v - i for v in target)
            transported = {(s, scale * x % N): a for (s, x), a in row.items()}
            assert transported == direct.get(shifted, {})


def search():
    previous = []
    for target in product(range(8), repeat=4):
        table = small(target)
        if any(table):
            previous.append((bound(table, 4), target, table))
    largest = max(x for x, _, _ in previous)
    assert (len(previous), largest) == (656, 8771988598)
    census = [(4, 8**4, len(previous), largest)]
    discarded = 0
    for height, cutoff in ((5, 400000000), (6, 1060000000), (7, MAXIMUM - 1)):
        # A pair containing any previously discarded target is harmless.
        assert discarded < largest and discarded * largest <= cutoff**2
        survivors = []
        examined = 0
        for a, v, left in previous:
            for b, u, right in previous:
                if a * b <= cutoff**2:
                    continue
                examined += 1
                table = combine(left, right, height)
                if height == HEIGHT:
                    value = max(table[0].values(), default=0)
                else:
                    value = bound(table, height)
                assert value <= isqrt(a * b) + 1
                if value > cutoff:
                    survivors.append((value, v + u, table))
        largest = max(x for x, _, _ in survivors)
        census.append((height, examined, len(survivors), largest))
        if height == 6:
            assert sorted((v, x) for x, v, _ in survivors) == [
                ((2,) * 16, 1466325210),
                ((3,) * 16, 1123433054),
            ]
            # Removing one or more forced leaves multiplies the bound by z^d.
            assert 2 * largest < 3 * MAXIMUM
        discarded, previous = cutoff, survivors

    assert census[1:] == [
        (5, 252, 9, 2627864507),
        (6, 24, 2, 1466325210),
        (7, 3, 1, MAXIMUM),
    ]
    [(value, target, table)] = previous
    assert value == MAXIMUM and target == (2,) * 32
    phases = {x: a for (s, x), a in table[0].items() if s == SIZE}
    assert phases == named_cubic.phase_count(N, 2, SIZE)
    winning = sorted(x for x, a in phases.items() if a == value)
    assert winning == list(range(2, N, 4))
    assert sum(phases.values()) == 80470714473
    return {
        "census": census,
        "maximum": value,
        "uniform_target": 2,
        "winning_phases": winning,
        "unphased": sum(phases.values()),
    }


def verify():
    for scale in (1, 7):
        control(scale)
    result = search()
    n = named_cubic.n
    h = n // N
    assert n == 2**30 and 32 * h == 2**28
    agreements = (SIZE + 1) * h - 1
    budgets = [p // 2**128 for p in named_cubic.P]
    assert budgets == [2**30, 2**31] and budgets[0] < MAXIMUM < budgets[1]
    assert all((p - 1) % n == 0 for p in named_cubic.P)
    return dict(
        result,
        agreements=agreements,
        errors=n - agreements,
        budgets=budgets,
        margins=[MAXIMUM - b for b in budgets],
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print(json.dumps(verify(), sort_keys=True))
