"""Exact counts and simultaneous probability bounds for list-full-apolar.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()


from math import comb

ORDER = 512
H = 2**21
N = ORDER * H
K = 32 * H
S = 34 * H
DIM = 31 * H + 2
D = (N - K) // 2
MINORITY = 1_262_000
DEFICIT = 17_394


def population(labels: range) -> tuple[int, int]:
    """Count product-one subsets and their least single-label occupancy."""
    table = [[0] * ORDER for _ in range(34)]
    table[0][0] = 1
    for index, label in enumerate(labels):
        for size in range(min(33, index + 1), 0, -1):
            row = table[size - 1]
            shifted = row[-label:] + row[:-label]
            table[size] = [a + b for a, b in zip(table[size], shifted, strict=True)]
    assert all(sum(row) == comb(len(labels), size) for size, row in enumerate(table))
    total = table[33][0]
    # Multiply the generating polynomial by tZ^x/(1+tZ^x) for each x.
    counts = [
        sum((-1) ** (j - 1) * table[33 - j][-j * x % ORDER] for j in range(1, 34))
        for x in labels
    ]
    assert sum(counts) == 33 * total and max(counts) <= total
    return total, min(counts)


def check_exceptions() -> dict[str, int]:
    """Return b for each exceptional probability strictly below 2^(-b)."""
    first, second = 273 * H + 1, 238 * H + 1
    assert first + second + H - 2 == N
    assert 2 * H + second == D + 1 and 2 * D == N - K
    assert H - 2 + DIM == K and S <= 2 * DIM
    assert max(first, second, N - first, N - second) <= 274 * H
    assert 0 < MINORITY < S - K == 2 * H
    assert 17**11 < 2 * 16**11
    assert 7**10000 < 2**28074
    assert 449**10000 < 2**1960 * 392**10000
    assert 4 * H == 2**23 and 448 == 7 * 2**6
    mixed_bits = 23 + (28074 * S + 1960 * 274 * H + 9999) // 10000

    j = DEFICIT
    r = S - K - (273 - 32) * j
    assert 0 < r < H - j and K - j >= 2 * r
    assert K + r <= S - (H - 2) and K + r <= 2 * DIM
    choices = comb(ORDER - 1, 32)
    mixed = choices * comb(K, j) * comb(N, r + j)
    return {
        "apolar": 254 - ((N + 1) * second).bit_length(),
        "at_least_2h": 254 * (S - K) - (4 * S + (N + 10) // 11),
        "below_2h": (254 - 6) * MINORITY - mixed_bits,
        "mixed_fibres": 254 * r - mixed.bit_length(),
        "complete_fibres": 254 - (choices * N).bit_length(),
    }


def main() -> None:
    first = population(range(239, ORDER))
    second = population(range(1, 239))
    total = first[0] + second[0]
    assert total > 2**132 > (2**256 - 1) // 2**128
    assert 1000 * min(first[1], second[1]) > total
    gaps = check_exceptions()
    assert len(gaps) < 2**3 and min(gaps.values()) >= 53
    print("sector populations and minimum occupancies", first, second)
    print("total", total, "degree", D, "agreements", S - 1, "errors", N - S + 1)
    print("minimum hits in 32 fibres for exclusion", K - DEFICIT)
    print("exception bit gaps", gaps)


if __name__ == "__main__":
    main()
