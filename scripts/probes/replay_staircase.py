"""Exact integer replay of the eight length-2^30 staircase profiles."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from math import prod

N = 2**30
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BLS = P // 2**128
ROWS = [
    (
        BLS,
        2,
        728870538,
        105,
        59,
        141,
        22925066,
        24615602250136911,
        [
            141,
            141,
            141,
            141,
            141,
            141,
            141,
            141,
            141,
            141,
            141,
            141,
            141,
            141,
            141,
            141,
            141,
            141,
            140,
            140,
        ],
    ),
    (
        BLS,
        4,
        482450523,
        100,
        79,
        179,
        40700214,
        43701522217204950,
        [
            179,
            179,
            179,
            179,
            179,
            179,
            179,
            179,
            178,
            178,
            178,
            178,
            178,
            178,
            178,
            178,
            177,
            177,
            176,
            176,
            175,
            174,
            172,
            169,
            163,
            151,
            151,
        ],
    ),
    (
        BLS,
        8,
        319748869,
        97,
        95,
        230,
        58989066,
        63339027786946283,
        [
            230,
            230,
            230,
            230,
            230,
            230,
            230,
            230,
            229,
            229,
            229,
            229,
            229,
            229,
            229,
            229,
            228,
            228,
            228,
            227,
            227,
            226,
            226,
            225,
            224,
            222,
            219,
            216,
            211,
            202,
            187,
            187,
        ],
    ),
    (
        BLS,
        16,
        212980476,
        93,
        110,
        294,
        76655870,
        82308614155863789,
        [
            294,
            294,
            294,
            294,
            294,
            294,
            293,
            293,
            293,
            293,
            293,
            293,
            293,
            293,
            293,
            293,
            292,
            292,
            292,
            292,
            292,
            291,
            291,
            290,
            290,
            289,
            288,
            287,
            285,
            284,
            281,
            277,
            272,
            264,
            251,
            230,
            230,
        ],
    ),
    (
        2**127,
        2,
        728803301,
        107,
        61,
        144,
        25987514,
        27903880768166751,
        [
            144,
            144,
            144,
            144,
            144,
            144,
            144,
            144,
            144,
            144,
            144,
            144,
            144,
            143,
            143,
            143,
            142,
            140,
            138,
            132,
            132,
        ],
    ),
    (
        2**127,
        4,
        482375059,
        102,
        81,
        182,
        45362072,
        48707154100233327,
        [
            182,
            182,
            182,
            182,
            182,
            182,
            182,
            182,
            182,
            182,
            182,
            182,
            182,
            181,
            181,
            181,
            181,
            181,
            180,
            180,
            179,
            178,
            176,
            173,
            169,
            162,
            145,
            145,
        ],
    ),
    (
        2**127,
        8,
        319679598,
        99,
        97,
        235,
        65212266,
        70021137682735099,
        [
            235,
            234,
            234,
            234,
            234,
            234,
            234,
            234,
            234,
            234,
            234,
            234,
            234,
            234,
            233,
            233,
            233,
            233,
            232,
            232,
            232,
            231,
            230,
            230,
            229,
            227,
            225,
            222,
            218,
            211,
            200,
            181,
            181,
        ],
    ),
    (
        2**127,
        16,
        212916712,
        96,
        113,
        302,
        88398180,
        94916823440737203,
        [
            302,
            302,
            302,
            302,
            302,
            302,
            302,
            302,
            301,
            301,
            301,
            301,
            301,
            301,
            300,
            300,
            300,
            299,
            299,
            299,
            298,
            297,
            297,
            296,
            295,
            294,
            292,
            291,
            289,
            286,
            283,
            278,
            272,
            264,
            252,
            236,
            211,
            211,
        ],
    ),
]


def replay(budget, denominator, hits, m, w, v, rank, source, heights):
    k = N // denominator
    degree = k - 1
    ceiling = m * hits
    assert k <= hits <= N and ceiling > degree * v
    assert w + 1 < 216 and w <= v <= 320
    assert len(heights) == w // 3 + 1 and v == heights[0]
    assert heights == sorted(heights, reverse=True)
    assert heights[-1] >= w
    rows = cols = 0
    for a, height in enumerate(heights):
        for j in range((w - 3 * a) // 2 + 1):
            for i in range(w - 3 * a - 2 * j + 1):
                x = a + j + i
                z = w - 3 * a - 2 * j - i
                d = min(3 * z, z + i + j, (6 * z + 3 * i) // 4)
                # For b below the switch use m-4b, then use m-d-b.
                b_stop = v + 1 - x
                switch = min(b_stop, (d + 2) // 3)
                count = min(switch, (m + 3) // 4)
                rows += count * m - 2 * count * (count - 1)
                start = max(m - d - switch, 0)
                count = min(b_stop - switch, start)
                rows += count * start - count * (count - 1) // 2
                # Only the source, not the rank, benefits from the clipped support.
                count = height + 1 - x
                cols += count * ceiling - degree * count * (x + height) // 2
    assert rows == rank and cols == source and N * rows < cols

    def incidence(order):
        return prod(Fraction(N - k + j, hits - k + j) for j in range(1, order + 1))

    def charge(order, j):
        return j * (1 + 2 * k * max(0, j - 1)) ** order

    high = sum(charge(3, height - i) for i, height in enumerate(heights[:-1]))
    low = sum(charge(2, j) for j in range(v + 1))
    total = incidence(3) * high + incidence(2) * low
    assert total <= budget
    print(denominator, N - hits, cols - N * rows, (budget - total) // 1)


if __name__ == "__main__":
    print("denominator, safe errors, dimension surplus, floor of unused charge")
    for row in ROWS:
        replay(*row)
