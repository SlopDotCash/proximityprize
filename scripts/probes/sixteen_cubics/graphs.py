"""Nine seven-hit cubics on sixteen sites, assuming booksize at most two.

See docs/research/proximity-gap/cubic-graphs.md. Python 3.10 or later.
Vertices are words. Edges indicate three common selected hits.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import combinations

N = 9
PAIRS = list(combinations(range(N), 2))


def partitions(n, upper, total):
    """Nonincreasing degree lists."""
    if n == 0:
        if total == 0:
            yield ()
        return
    for first in range(min(total, upper), (total + n - 1) // n - 1, -1):
        for rest in partitions(n - 1, first, total - first):
            yield (first, *rest)


def graphs(e):
    """Include at least one labeling of every graph with the required degrees."""
    for degree in partitions(N, N - 1, 2 * e):
        if sum(d * d for d in degree) > (N + 2) * e:
            continue
        yield from graphs_of_degree(degree)


def graphs_of_degree(degree):
    remaining = list(degree)
    adj = [0] * N

    def visit(i):
        if i == N:
            yield tuple(adj)
            return
        # Each edge ij forces degree[i] + degree[j] <= N + 2.
        possible = [
            j
            for j in range(i + 1, N)
            if remaining[j] and degree[i] + degree[j] <= N + 2
        ]
        for fresh in combinations(possible, remaining[i]):
            # Among later equal-degree vertices with identical previous
            # adjacencies, order neighbors of i before nonneighbors.
            if any(
                j > i + 1
                and degree[j] == degree[j - 1]
                and adj[j] == adj[j - 1]
                and j - 1 not in fresh
                for j in fresh
            ):
                continue
            for j in fresh:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
                remaining[j] -= 1
            if all(remaining[j] <= N - i - 2 for j in range(i + 1, N)) and all(
                (adj[x] & adj[y]).bit_count() <= 2 for x, y in PAIRS if adj[x] >> y & 1
            ):
                yield from visit(i + 1)
            for j in fresh:
                adj[i] ^= 1 << j
                adj[j] ^= 1 << i
                remaining[j] += 1

    yield from visit(0)


def check_forced_sites(adj):
    """Assume every diamond has a fourfold hit and detect pair overuse."""
    degree = [a.bit_count() for a in adj]
    assert degree == [5] * 6 + [4] * 3
    required = [{i for i in range(N) if degree[i] == 4}]
    for a, b in PAIRS:
        common = adj[a] & adj[b]
        if adj[a] >> b & 1 and common.bit_count() == 2:
            c, d = [i for i in range(N) if common >> i & 1]
            assert not (adj[c] >> d & 1)
            site = {a, b, c, d}
            assert site not in required
            required.append(site)
    assert any(
        sum(i in m and j in m for m in required) > 2 + ((adj[i] >> j) & 1)
        for i, j in PAIRS
    )


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    counts = Counter()
    for e in range(21, 25):
        for adj in graphs(e):
            assert sum(x.bit_count() for x in adj) == 2 * e
            assert e == 21
            # Equality gives degree four on the unique three-site, five elsewhere.
            if adj[0].bit_count() > 5:
                counts["excluded by degree"] += 1
            else:
                check_forced_sites(adj)
                counts["forced-site contradiction"] += 1
    assert counts == {"excluded by degree": 10, "forced-site contradiction": 80}
    print(dict(counts))


if __name__ == "__main__":
    main()
