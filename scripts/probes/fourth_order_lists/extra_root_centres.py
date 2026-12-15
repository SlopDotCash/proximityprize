"""Integer checks for the restricted rational-centre theorem in extra-root-centres.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import combinations
from math import comb

N = 1 << 30
Q = N // 8
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
NAMED = (
    365375409332725729550921208179070755120141565953,
    730750818665451459101842416358141509841924915201,
)
SPONSOR_AGREEMENTS = (723_288_417, 474_369_420, 310_710_569, 204_309_248)
NAMED_AGREEMENTS = (
    (754_368_055, 533_554_972, 366_414_397),
    (752_693_018, 523_986_010, 364_535_349),
)


def norm_checks(p, den, b, energy_fraction, cube_fraction):
    """Compare geometric means without forming integers of degree N/2."""
    a, d = energy_fraction
    c, e = cube_fraction
    assert p**a > (2 * N + 4 * b) ** d
    assert p**c > (32 * b**2) ** e
    assert p > (8 * N) ** 4 and p > (4 * b) ** 8
    for exponent in range(4, 31):
        size = 1 << exponent
        degree = size // 2
        limit = size // den
        assert limit == (N // den) // (N // size) < degree
        positive = (limit + 1) // 2
        assert 8 * (2 * positive) >= degree
        if exponent >= 16:
            assert 2 * positive * d >= degree * a
            assert 2 * ((limit // 3 + 1) // 2) * e >= degree * c
            # At most one in every three consecutive odd tests has trivial phase.
            forced = 2 * (positive - (positive + 2) // 3)
            assert 16 * forced >= degree
    for depth in range(13):
        for drops in range(b.bit_length()):
            assert N >> (depth + drops) >= 1 << 16


def population(labels, j):
    groups = Counter(sum(subset) % 8 for subset in combinations(labels, j))
    return max(groups.values())


def check_row(den, t, cutoff, b):
    k, m = N // den, N // cutoff
    j, w = divmod(t, Q)
    cap = population(range(1, 8), j)
    assert cap == {2: 3, 4: 5, 8: 3, 16: 1}[den]
    assert min(w, Q - w) > 8 * b * 4096
    assert 2 * t - k + 2 < N
    for depth in range(13):
        h = 1 << depth
        for blocks in range(1, b + 1):
            extra = h * blocks
            s = max(m + 1, t + extra - k - Q + 1)
            assert extra < Q and t + extra < N
            assert m + 1 <= s <= min(Q, t + extra - k - m)
            assert t + extra - Q - s < k
    print(f"1/{den}: t={t}, errors={N - t}, j={j}, w={w}, maximum={cap}")


def small_checks(p, product):
    """Check the completed-root classification for all six-subsets at length 16."""
    g = next(
        z for x in range(2, 100) if pow(z := pow(x, (p - 1) // 16, p), 8, p) == p - 1
    )
    grid = [pow(g, e, p) for e in range(16)]
    on_grid = product in grid
    assert on_grid == (product == 1)
    seen = {}
    trials = 0
    for subset in combinations(range(16), 6):
        y = product * grid[-sum(subset) % 16] % p
        moments = (
            (sum(grid[i] for i in subset) + y) % p,
            (sum(grid[-i] for i in subset) + pow(y, -1, p)) % p,
        )
        roots = Counter(subset)
        if on_grid:
            roots[grid.index(y)] += 1
        folded = tuple(roots[i] - roots[i + 8] for i in range(8))
        invariant = (None if on_grid else y, folded)
        assert seen.setdefault(moments, invariant) == invariant
        trials += 1
    assert trials == comb(16, 6)


def small_counterexample():
    p, g = 97, 8
    assert pow(g, 8, p) == p - 1
    signatures = set()
    for subset, y in [((0, 1, 2, 3, 4, 8), 94), ((2, 8, 10, 11, 12, 14), 24)]:
        assert y * pow(g, sum(subset), p) % p == 2 and pow(y, 16, p) != 1
        signatures.add(
            tuple(
                (sum(pow(g, u * i, p) for i in subset) + pow(y, u, p)) % p
                for u in (1, -1)
            )
        )
    assert len(signatures) == 1


def main():
    assert all((p - 1) % N == 0 for p in (*NAMED, BLS))
    assert min(NAMED) > 2**158
    norm_checks(BLS, 16, 7, (1, 8), (1000, 24008))
    norm_checks(2**158, 10, 6, (1999, 10000), (333, 5000))
    assert [population(range(8), j) for j in range(9)] == [1, 1, 4, 7, 10, 7, 4, 1, 1]
    for omit in range(8):
        labels = set(range(8)) - {omit}
        assert [population(labels, j) for j in range(8)] == [1, 1, 3, 5, 5, 3, 1, 1]
    for p in (*NAMED, BLS):
        for product in (1, 2):
            small_checks(p, product)
    small_counterexample()
    print("Sponsor range")
    for den, t in zip((2, 4, 8, 16), SPONSOR_AGREEMENTS, strict=True):
        check_row(den, t, 16, 7)
    check_row(8, 310_710_570, 16, 7)  # Adjacent eighth-rate threshold.
    for i, row in enumerate(NAMED_AGREEMENTS, 1):
        print(f"Named field {i}")
        for den, t in zip((2, 4, 8), row, strict=True):
            check_row(den, t, 10, 6)


if __name__ == "__main__":
    main()
