#!/usr/bin/env python3
"""BLS order-512 opposite double poles with at most three antipodal pairs.

See moving-cofactor.md. The certificate uses the same two order-256
exclusions as the one-pole bound. All weights and comparisons are exact.
"""

import argparse
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb

from probe_moving_cofactor import BUDGET, cap

Z = [Q(i, 20) for i in range(1, 17)]
D = [
    Q(i, 20)
    for i in (
        2,
        5,
        10,
        15,
        20,
        25,
        30,
        40,
        50,
        60,
        80,
        100,
        140,
        200,
        300,
        500,
        1000,
        2000,
    )
]
SPHERICAL = [
    8,
    14,
    22,
    33,
    47,
    53,
    66,
    73,
    88,
    91,
    102,
    111,
    118,
    121,
    123,
    124,
    125,
    157,
    187,
    211,
    212,
    280,
    281,
    337,
    338,
    386,
    390,
    428,
    429,
    465,
    466,
    498,
    533,
]


@cache
def profiles(radius_sq):
    if 2 * radius_sq < 135:
        return 135 // (135 - 2 * radius_sq)
    return min(
        cap(radius_sq, b) for b in SPHERICAL if 2 * radius_sq * (1000 - b) < 135000
    )


def weighted_leaf_max(z, d, odd):
    """Integer numerator recurrence. Each node has denominator 20^3."""
    zi, di = int(z * 20), int(d * 20)
    assert Q(zi, 20) == z and Q(di, 20) == d
    a = [1]
    for depth in range(7):
        t = zi * (odd if depth == 0 else 1)
        padded = [0, 0] + a + [0, 0]
        a = [
            8000 * x * x + 400 * t * y * y + di * t * t * w * w
            for x, y, w in zip(padded[2:], padded[1:], padded)
        ]
    return Q(max(a), 8000**127)


@cache
def prices(k, odd):
    return [(weighted_leaf_max(z, d, odd) / z**k, d) for z in Z for d in D]


def sum_masks(k, b, odd):
    return min(m // d**b for m, d in prices(k, odd))


def proof():
    assert 4 * 33 < 135 and Q(127, 64) * 4 * 33 < 512
    assert 2 * 64 * Q(127, 64) < 256
    # The two children of each inverse-pair node are opposite siblings.
    assert sorted(j for b in range(1, 64) for j in (b, 128 - b)) == [
        j for j in range(1, 128) if j != 64
    ]

    # An antisymmetric perturbation on the two child subtrees is
    # orthogonal to each analogous perturbation on every other pair.
    def path(j):
        if j % 2:
            return {j}
        return path(j // 2) | path(128 - j // 2)

    haar = [{j: 1 if j in path(b) else -1 for j in path(2 * b)} for b in range(1, 64)]
    assert all(
        sum(a.get(j, 0) * s for j, s in c.items()) == 0
        for i, a in enumerate(haar)
        for c in haar[:i]
    )
    assert all(any(a.values()) and sum(a.values()) == 0 for a in haar)
    # Unit weights give the previously checked constant-path maximum.
    assert weighted_leaf_max(Q(1), Q(1), 1) == 10206486516250019296066673
    printed = []
    for k in (68, 67):
        cost = 0
        for b in range(k // 2 + 1):
            radius_sq = k + 2 * b - (k * k // 127)
            choices = profiles(radius_sq)
            # Fix at most four signs to leave 64 undetermined inverse pairs.
            orientations = 2 ** max(0, k - 2 * b - 64)
            # Each odd exponent has two lifts. For internal nodes, fix
            # all but 33 of the even signs if there are more than 33.
            lifts = sum_masks(k, b, 2) + 2**35 * sum_masks(k, b, 1)
            cost += choices * orientations * lifts
        printed.append(cost)
    total = sum(printed) * 512
    print("unpaired, without and with -1 in squared support", *printed)
    print("512 linear cofactor classes", total, "spare", BUDGET - total)
    assert total < BUDGET
    return total


@cache
def joint_prices(odd):
    """Two weighted tree recurrences with signed derivative digits.

    Each local denominator is 20^3. Integer accumulation avoids rounding when
    squaring through seven levels. A target never used by a child has zero cost.
    """
    result = []
    for t in range(1, 31):
        for d in (
            4,
            8,
            13,
            16,
            20,
            25,
            30,
            40,
            50,
            60,
            80,
            100,
            140,
            200,
            300,
            500,
            1000,
            2000,
        ):
            rows = {(0, 0): 1}
            for level in range(7):
                w = t * (odd if level == 0 else 1)
                nxt = defaultdict(int)
                for (a, b), value in rows.items():
                    term = value * value
                    nxt[a, 2 * b] += 8000 * term
                    nxt[a + 1, 2 * b + 1] += 400 * w * term
                    nxt[a + 1, 2 * b - 1] += 400 * w * term
                    nxt[a + 2, 2 * b] += d * w * w * term
                rows = nxt
            result.append((Q(max(rows.values()), 8000**127), Q(t, 20), Q(d, 20)))
    return result


def composite():
    # Split ordinary masks after b0 inverse pairs. Price the first band by
    # one monotone estimate, then choose the better inequality for each b.
    splits = {68: 6, 67: 6, 66: 6, 65: 6, 64: 6, 63: 5, 62: 5, 61: 4}
    total = 0
    for j in (68, 66, 64, 62):
        fixed = 0
        for k in (j, j - 1):
            b0 = splits[k]
            shift = k - k * k // 127

            def lifts(b, mode):
                def term(odd):
                    if mode == "joint":
                        return min(w // (z**k * d**b) for w, z, d in joint_prices(odd))
                    return min(
                        m // d**b for m, d in prices(k, odd) if mode != "band" or d <= 1
                    )

                return term(2) + 2 ** (j - 33) * term(1)

            fixed += profiles(shift + 2 * b0) * lifts(b0, "band")
            for b in range(k // 2 + 1):
                h = k - 2 * b
                C = profiles(shift + 2 * b)
                orientations = 2 ** max(0, h - 64)
                if b <= b0:
                    if orientations > 1:
                        fixed += C * (orientations - 1) * lifts(b, "mask")
                    continue
                S = (
                    8192 // (8192 - 254 * h)
                    if h <= 32
                    else profiles((127 * 135 * h + 8191) // 8192)
                )
                # For the same formal derivative vector, choose at most h signs
                # to recover all singleton sites. Residual doubled occupancies
                # give at most two logs after halving the profile difference.
                fixed += min(
                    C * orientations * lifts(b, "mask"),
                    min(C, 2 ** (h + 1)) * S * lifts(b, "joint"),
                )
        total += comb(255, (68 - j) // 2) * fixed * 512
        print("through paired count", (68 - j) // 2, fixed, total, flush=True)
    early = 10620188493823950814199151301700966400
    # Sixteen unpaired roots. Choose their squares and fix only the odd lifts.
    # There are 128 odd and 127 available even positions. A linear cofactor
    # has <=256 constant terms for these positions. Two square roots restore
    # the paired factor and its derivative, then the even signs are unique.
    choices = sum(comb(128, o) * comb(127, 16 - o) * 2**o for o in range(17))
    sixteen = choices * 256 * 2 * 550186
    print("16 unpaired positions and cost", choices, sixteen)
    print(
        "combined through 16 and from 62",
        total + early + sixteen,
        "spare",
        BUDGET - total - early - sixteen,
    )
    assert total + early + sixteen == 142076354482493503690358772167367739392 < BUDGET
    assert total + early < BUDGET


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.parse_args()
    if not __debug__:
        parser.error("assertions must be enabled")
    proof()
    composite()
