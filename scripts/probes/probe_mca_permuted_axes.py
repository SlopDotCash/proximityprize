"""Permutation-independent counts for two reciprocal poles at BLS half rate."""

from collections import Counter
from functools import lru_cache

from probe_padded_deep_mca import BLS, check

UNIT = 2**118
BUDGET = BLS // 2**128
NEEDED = (BUDGET + 3418) // 3419
ERROR = 511 * 2**68 * 2**37


def sparse():
    """Four non-singleton blocks per pattern, with signed degree at most two."""
    rows = []
    for a in range(4, 64, 4):
        if a == 32:
            continue
        for j in (a // 2, 64 - a // 2):
            other = 64 - j
            blocks = {a: -1, j: 1, other // 2: 1, 64 - other // 2: 1}
            check(len(blocks) == 4 and 32 not in blocks, "switch overlaps")
            row = {z: s for b, s in blocks.items() for z in (b, 128 - b)}
            check(len(row) == 8 and sum(row.values()) == 4, "loss")
            for leaf in range(1, 128, 2):
                path = 0
                while leaf:
                    path += row.get(leaf, 0)
                    leaf = min(2 * leaf, 256 - 2 * leaf)
                check(path == 0, "nonconstant depth")
            rows.append(row)
    check(len({tuple(sorted(d.items())) for d in rows}) == 28, "duplicate")
    for j in range(1, 128):
        counts = Counter(row.get(j, 0) for row in rows)
        check(max(counts[-1], counts[1]) <= 2, "signed degree")
    # Two 8-sparse vectors, then the contraction with pairs of coordinates.
    check(max(2 * 4 * len(rows[0]), 127) <= 135, "profile tests")
    for f in range(1, 128):
        check(256**f <= 2**136 * f**f, "Fourier error")


@lru_cache(None)
def tree(j, depth, omitted, marked, orientations):
    """Two children of j have the same multiplicity. Marking forces both to be double."""
    if j % 2:
        return Counter({0: 1}) if depth == 0 else Counter()
    out = Counter()
    l, r = j // 2, 128 - j // 2
    for e in (0, 1, 2):
        if marked in (l, r) and e != 2:
            continue
        choices = (1, 2, 0)[e] if omitted in (l, r) else (1, 4, 1)[e]
        if not choices:
            continue
        a = tree(l, depth - e, omitted, marked, orientations)
        b = tree(r, depth - e, omitted, marked, orientations)
        for u, x in a.items():
            for v, y in b.items():
                if e + u + v <= 65:
                    out[e + u + v] += x * y * (choices if orientations else 1)
    return out


def mass(omitted, marked=None, orientations=True):
    if marked == 64:
        return 0
    root = 2 if orientations and omitted != 64 else 1
    return root * tree(64, 6, omitted, marked, orientations)[65]


def run():
    sparse()
    check(mass(None, orientations=False) < 2**37, "number of patterns")
    print("Needed, scaled by 512", 512 * NEEDED)
    print("Total character error", ERROR)
    total = mass(32)
    print("Abstract mass", total)
    check(total + ERROR < 512 * NEEDED + 5 * UNIT, "at least 24 patterns")
    check(total - mass(32, 32) == total, "omitted point")
    # Compare the empty top mass to the slack without invoking a parity condition.
    empty_top = sum(
        2 * x * tree(96, 6, 32, None, True)[65 - u]
        for u, x in tree(32, 6, 32, None, True).items()
    )
    check(total - empty_top + ERROR < 512 * NEEDED, "empty top necessary")
    for j in (1, 2, 4, 8, 16, 32, 64):
        raw = mass(j)
        print("Omitted", j, "mass", raw)
        if j not in (16, 32):
            check(raw + ERROR < 512 * NEEDED, "raw upper bound")
    hi = max(mass(32, j) for j in range(1, 128))
    forced = mass(16, 8)
    print("Largest abstract double mass", hi)
    print("Physical double mass at 8", forced)
    check(mass(16) - forced + hi + 2 * ERROR < 512 * NEEDED, "two marginal counts")


if __name__ == "__main__":
    run()
