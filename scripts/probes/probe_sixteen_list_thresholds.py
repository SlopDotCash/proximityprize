#!/usr/bin/env python3
"""List thresholds on a smooth 16-site grid, with joint column agreements.

For prime fields at tolerance 2^-128 use budget q // 2**128. The table also
holds for arbitrary 0 <= budget < q if the characteristic exceeds 2**96.
The caller supplies the budget and the hypotheses. This is a lookup, not
a primality test. See docs/research/proximity-gap/six-hit-census.md.
"""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser, ArgumentTypeError
from fractions import Fraction
from math import comb


def _plain_int(value):
    """Parse only a plain signed decimal integer spelling."""
    digits = value[1:] if value.startswith("-") else value
    if not digits or not digits.isascii() or not digits.isdigit():
        raise ArgumentTypeError(f"invalid plain integer value: {value!r}")
    return int(value)


# Exact maximum list sizes at consecutive error counts starting at zero.
# Stop at k agreements. With fewer than k constraints, at least q messages
# can fit, strictly more than any allowed budget.
SIZES = {
    8: (1,) * 5 + (3, 13, 715, 12870),
    4: (1,) * 7 + (2, 4, 8, 21, 273, 1820),
    2: (1,) * 8 + (2, 2, 3, 6, 10, 35, 120),
    1: tuple(16 // t for t in range(16, 0, -1)),
}


def first_failure(k, budget):
    """Smallest number of errors at which the budget can be exceeded."""
    if k not in SIZES or type(budget) is not int or budget < 0:
        raise ValueError("Use k in 8, 4, 2, 1 and a nonnegative integer budget.")
    sizes = SIZES[k]
    return next((e for e, count in enumerate(sizes) if count > budget), len(sizes))


def verify():
    """Compare the thresholds to the three published tables and the constant formula."""
    ends = {
        8: ((0, 0), (2, 5), (12, 6), (714, 7), (12869, 8)),
        4: ((0, 0), (1, 7), (3, 8), (7, 9), (20, 10), (272, 11), (1819, 12)),
        2: ((0, 0), (1, 8), (2, 10), (5, 11), (9, 12), (34, 13), (119, 14)),
    }
    for k, counts in SIZES.items():
        assert len(counts) == 17 - k and tuple(sorted(counts)) == counts
        assert counts[-1] == comb(16, k)
        for budget in (*range(12871), 2**128 - 1):
            e = first_failure(k, budget)
            if k == 1:
                assert e == 16 - 16 // (budget + 1)
            else:
                assert e == next((v for hi, v in ends[k] if budget <= hi), 17 - k)
            assert e == 0 or counts[e - 1] <= budget
            assert e == len(counts) or counts[e] > budget
    return 4 * 12872


def main():
    parser = ArgumentParser(description=__doc__, allow_abbrev=False)
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--budget", type=_plain_int, help="nonnegative list budget below the field size")
    choice.add_argument("--self-test", action="store_true", help="check every transition")
    args = parser.parse_args()
    if args.self_test:
        if not __debug__:
            raise SystemExit("Use Python without -O for checks.")
        print(verify(), "budget and rate checks passed.")
        return
    if args.budget < 0:
        parser.error("the budget must be nonnegative")
    print("Rate    Last safe errors    First failing errors    Excluded radius")
    for k in SIZES:
        e = first_failure(k, args.budget)
        previous = str(e - 1) if e else "none"
        print(f"1/{16 // k:<6}{previous:<20}{e:<24}{Fraction(e, 16)}")


if __name__ == "__main__":
    main()
