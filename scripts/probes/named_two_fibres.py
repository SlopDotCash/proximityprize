"""Two disjoint collections for the half-rate named fields. See named-two-fibres.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: named_two_fibres.py")

from collections import Counter
from itertools import product

if __package__:
    from .named_pole_transport import PRIMES, children, direct, histogram
else:
    from named_pole_transport import PRIMES, children, direct, histogram


def branch(i, forced):
    """Count both path targets, size, occupancy and cost capped at five."""
    choices = [
        (a, b) for a, b in product(range(2), repeat=2) if a - b == forced.get(i, 0)
    ]
    if i % 2:
        return Counter((a, b, a + b, a + b, 0) for a, b in choices)

    left, right = (branch(j, forced) for j in children(i, 128))
    out = Counter()
    for ((u, v, s, r, c), m), ((w, z, t, q, d), n) in product(
        left.items(), right.items()
    ):
        if u != w or v != z:
            continue
        cost = min(5, c + d + abs(r - q))
        for a, b in choices:
            if u + a <= 3 and v + b <= 3 and s + t + a + b <= 68:
                out[u + a, v + b, s + t + a + b, a + b, cost] += m * n
    return out


def poles(phase, root, p, expected):
    """Check the two substitutions and count only supports of cost above four."""

    def c(i):
        x = pow(root, i, p)
        return (1 + x) * pow(1 - x, -1, p) % p

    nodes = {32}
    layer = nodes.copy()
    while all(i % 2 == 0 for i in layer):
        layer = {j for i in layer for j in children(i, 128)}
        nodes.update(layer)
    assert len(nodes) == 63
    assert nodes | {-i % 128 for i in nodes} == set(range(1, 128)) - {64}
    parents = {i for i in nodes if i % 4 == 2}
    assert parents == set(range(2, 128, 8))

    values = set()
    mass = 0
    for j in parents:
        k = (j - phase) % 128
        assert k in parents and j != k
        forced = {j: 1, k: -1}
        for i in (j, k):
            for leaf in children(i, 128):
                forced[leaf] = -forced[i]
        assert len(forced) == 6 and forced.keys() <= nodes
        stat = sum(d * c(i) for i, d in forced.items()) % p
        assert stat == 3 * (c(j) - c(k)) % p
        values.add(stat)
        counts = branch(32, forced)
        by_cost = [sum(counts[3, 3, 68, r, d] for r in range(3)) for d in range(6)]
        assert (sum(by_cost), by_cost[5]) == expected
        mass += by_cost[5]
    assert len(values) == 16
    return mass


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for certificate verification")
    direct()
    n = 2**30
    h = n // 128
    cases = (
        (3, 8, 2294, 3640, 1069928658, (248937, 245708), 1073859986, 494925579),
        (37, 64, 820, 10214, 2144218842, (299786, 289566), 2148851898, 494927053),
    )
    for p, case in zip(PRIMES, cases, strict=True):
        gen, phase, gain, labels, opposite, pattern, total, errors = case
        assert (p - 1) % n == 0
        root = pow(gen, (p - 1) // 128, p)
        assert pow(root, 64, p) == p - 1
        hist = histogram(6, 3, 68, 4, phase // 2)
        ranked = sorted(hist.elements(), reverse=True)
        assert len(ranked) >= labels and sum(ranked[:labels]) == opposite
        mass = poles(phase, root, p, pattern)
        assert opposite + mass == total > p // 2**128
        assert 1 <= 16 * gain <= h and labels * gain <= h - 16 * gain + 1
        assert 63 * h + h - 1 < n // 2 and n - (69 * h - 1 + gain) == errors
        print(
            "phase, opposite, pole, total, errors", phase, opposite, mass, total, errors
        )


if __name__ == "__main__":
    verify()
