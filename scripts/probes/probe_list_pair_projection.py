"""Check the pair inequalities, threshold example and cubic sharpness example.

The proof for arbitrary grids is in ListPairSupport, ListPairProjection
and ListPairTriangle. These small checks use only the standard library.
"""

from itertools import product
from math import comb


N = 1 << 30
K = N // 2 - 1
M = N // 8
A = 722_281_590
THRESHOLD = 43 * N // 64


def charges():
    for a, b, c, d in product(range(2), repeat=4):
        # A site outside the union is missed on at least one endpoint of each pair.
        outside = (1 - a * b) * (1 - c * d)
        assert outside <= (2 - a - b) * (2 - c - d)
        assert (1 - a * b) * (1 - a * c) <= (1 - a) + (1 - b) * (1 - c)
    assert 8 * A - 3 * N - 4 * K == 409_543_604
    assert 3 * A - N - K == 556_232_035
    assert (3 * N + 4 * K + 3 * M) // 8 + 1 == THRESHOLD == 721_420_288
    assert 3 * THRESHOLD > N + K + 3 * M
    assert 2 * comb(8, 3) == 112


def distance_example():
    # The words equal zero on a given subset of each type of site.
    # Assign each miss its own private nonzero symbol.
    blocks = [(frozenset(range(4)), 11 * N // 32 - 2)]
    blocks.extend((frozenset(pair), N // 64 + 1) for pair in [(0, 1), (2, 3)])
    blocks.extend((frozenset((i, j)), 5 * N // 32) for i in [0, 1] for j in [2, 3])
    assert sum(length for _, length in blocks) == N
    assert sum(length for _, length in blocks[:3]) == 3 * M
    for i in range(4):
        assert sum(s for hits, s in blocks if i in hits) == THRESHOLD - 1
        for j in range(i):
            assert sum(s for hits, s in blocks if i in hits and j in hits) <= K
    for hits, _ in blocks[3:]:
        assert len(hits & {0, 1}) == len(hits & {2, 3}) == 1


def cubic_example(p, z):
    assert pow(z, 8, p) == 1 and pow(z, 4, p) != 1
    i = z * z % p
    scale = (-1 - i) * pow(-1 + i, -1, p) % p
    totals = [0] * 3
    for j in range(8):
        y = pow(z, j, p)
        row = [0, (y - 1) * (y * y - i) % p, scale * (y - 1) * (y * y + i) % p]
        if y == p - 1:
            assert len(set(row)) == 3
            for w in range(3):
                totals[w] += M // 3 + int(w < M % 3)
        else:
            best = max(row, key=row.count)
            assert row.count(best) == (3 if y == 1 else 2)
            for w in range(3):
                totals[w] += M * int(row[w] == best)
    assert min(totals) == 2 * N // 3


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the assertions execute.")
    charges()
    distance_example()
    tests = 0
    for p in (17, 41, 73, 89, 97, 113, 193, 257):
        for z in range(1, p):
            if pow(z, 4, p) == p - 1:
                cubic_example(p, z)
                tests += 1
    assert tests == 32
    print("Checked pair charges, both sharpness examples and", tests, "order-eight generators.")
