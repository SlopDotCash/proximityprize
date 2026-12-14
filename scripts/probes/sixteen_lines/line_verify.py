"""Exact checks for docs/research/proximity-gap/three-line-agreements.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: line_verify.py")


import sys
from collections import Counter
from functools import reduce
from itertools import combinations
from math import prod
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "sixteen_cubics"))
from heights import ONE, P, ZERO, add, conjugate, mul, prime, shift

SITES = tuple(range(16))
Z = pow(5, (P - 1) // 16, P)
X = tuple(pow(Z, i, P) for i in SITES)
QUAD = (0, 1, 8, 9)


def row_height(s):
    """Product of the conjugate lengths of the determinant row divided by 1-z."""
    # For i < j, (z^i - z^j)/(1-z) is a geometric sum. Signs do not affect lengths.
    entries = [add(*(shift(ONE, k) for k in range(i, j))) for i, j in combinations(s, 2)]
    squared = add(*(mul(u, conjugate(u, 15)) for u in entries))
    value = reduce(mul, (conjugate(squared, h) for h in (1, 3, 5, 7)))
    assert value[1:] == ZERO[1:] and value[0] > 0
    return value[0]


def check_field_and_construction():
    prime()
    assert pow(Z, 8, P) == P - 1 and len(set(X)) == 16
    heights = [row_height(s) for s in combinations(SITES, 3)]
    assert len(heights) == 560 and max(heights) == 2048
    assert 2048**14 == (2**77)**2 < P**2
    print("Reference prime", P, "maximum row height", max(heights))

    y = [(x * x - pow(x, -1, P)) % P for x in X]
    listed = set()
    for a, b, c in combinations(SITES, 3):
        slope = (y[b] - y[a]) * pow(X[b] - X[a], -1, P) % P
        offset = (y[a] - slope * X[a]) % P
        hit = (slope * X[c] + offset) % P == y[c]
        assert hit == ((a + b + c) % 16 == 0)
        if hit:
            listed.add((slope, offset))
    assert len(listed) == 35
    print("Lines on the product construction", len(listed))


def partitions(ratios, remaining):
    """One side of each balanced partition with equal products."""
    target = prod(ratios[i] for i in remaining) % P
    if pow(target, (P - 1) // 2, P) != 1:
        return
    first = remaining[0]
    for rest in combinations(remaining[1:], 5):
        value = ratios[first] * prod(ratios[i] for i in rest) % P
        if value * value % P == target:
            yield (first,) + rest


def allowed_pairs():
    """For anchors a<b and omitted h, find every possible other omission c."""
    allowed = {}
    for a, b in combinations(SITES, 2):
        others = [i for i in SITES if i not in (a, b)]
        ratios = {i: (X[i] - X[a]) * pow(X[i] - X[b], -1, P) % P for i in others}
        for c, h in combinations(others, 2):
            remaining = [i for i in others if i not in (c, h)]
            if any(partitions(ratios, remaining)):
                allowed.setdefault((a, b, h), set()).add(c)
                allowed.setdefault((a, b, c), set()).add(h)
    return allowed


def check_supports():
    allowed = allowed_pairs()
    counts = Counter(map(len, allowed.values()))
    assert counts == {1: 496, 2: 608}

    def possible(s):
        for a, b in combinations(s, 2):
            c, h = (i for i in s if i not in (a, b))
            if c not in allowed.get((a, b, h), ()):
                return False
        return True

    supports = {s for s in combinations(SITES, 4) if possible(s)}
    orbit = {
        tuple(sorted((u * i + v) % 16 for i in QUAD))
        for u in range(1, 16, 2)
        for v in SITES
    }
    assert supports == orbit and len(supports) == 16
    print("Allowed omissions", dict(sorted(counts.items())), "four-site supports", len(supports))


def exclude_quad():
    """Reject simultaneous perfect matchings at the four normalized anchors."""
    outside = tuple(i for i in SITES if i not in QUAD)
    diff = {(i, q): (X[i] - X[q]) % P for i in outside for q in QUAD}
    inv = {key: pow(d, -1, P) for key, d in diff.items()}
    depths = Counter()

    def search(remaining, single, paired):
        depths[len(outside) - len(remaining)] += 1
        if not single:
            raise AssertionError("Found a closed component")
        # Every current singleton needs a partner among the remaining sites.
        # At i, only classes forcing the same ordinate can be closed together.
        capacity = 0
        for i in remaining:
            forced = Counter(v * diff[i, q] % P for q, v in single)
            capacity += max(forced.values())
        if capacity < len(single):
            return

        q, v = min(single)
        for i in remaining:
            y = v * diff[i, q] % P
            keys = {(r, y * inv[i, r] % P) for r in QUAD}
            if keys.isdisjoint(paired):
                search(remaining - {i}, single ^ keys, paired | (single & keys))

    # The first exterior ordinate can be scaled to one.
    search(set(outside[1:]), {(q, inv[outside[0], q]) for q in QUAD}, set())
    histogram = [depths[d] for d in range(1, 13)]
    assert histogram == [1, 11, 110, 990, 1728, 201, 24, 10, 7, 0, 0, 0]
    print("Four-anchor states", sum(histogram), "by depth", histogram, "closed components 0")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_field_and_construction()
    check_supports()
    exclude_quad()
