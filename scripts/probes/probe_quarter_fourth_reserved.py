#!/usr/bin/env python3
"""Combine pp26-fourth contact elimination with final-factor reservation.

Written MCA assembly: quarter-fourth-reserved.md. Exact integer/rational replay;
no frozen source is edited. Use assertions; memory is capped at 8 GiB.
"""

import argparse
from collections import Counter
from fractions import Fraction
from math import ceil

import probe_pp26_fourth as fourth
import probe_quarter_mca_reserved as reserved

assert __debug__, "Run without -O"
GAIN = 4439
A = fourth.old.A - GAIN
LO, HI = 171, 214


def configure():
    """Set runtime parameters only, before evaluating any cached arithmetic."""
    fourth.A, fourth.GAIN, fourth.old.lo = A, GAIN, LO
    reserved.A = A
    reserved.AUX = tuple(
        (h, (order * A - 1) // reserved.D, w)
        for name, order, w, ell, h, u, corners in reserved.UNIFORM
        if name in ("Bridge", "Early", "Middle")
    )
    reserved.W = max(row[3] for row in fourth.PROFILES)
    reserved.V = max(row[2] for row in fourth.PROFILES)
    reserved.L = max(row[4] for row in fourth.PROFILES)
    reserved.exceptional.cache_clear()
    reserved.prefix.cache_clear()
    assert reserved.LO == LO and reserved.HI == HI
    assert fourth.old.hi == HI
    assert A == 485638763


def inherited():
    reserved.uniform_checks()
    count = 0
    for idx, row in enumerate(reserved.ROWS):
        if idx not in (5, 6):
            count += reserved.q.check_row(idx, *row, A=A, joint=reserved.JOINT)
    print("inherited signed entries", count, flush=True)


def coverage():
    # This prices the largest of all four fourth-power rows, even when a
    # cheaper row succeeds. No degree is reserved in the primary exception.
    assert reserved.cleared_fee() == 131248348595358858291390173234222400000
    assert reserved.cleared_fee() > reserved.n + HI * reserved.k
    result = reserved.coverage()
    assert result[0] <= reserved.B
    print(
        "direct height 171 remains unaffordable",
        reserved.prefix((171, 11, 4)) + reserved.direct(171, 11, 4),
        flush=True,
    )
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--only", choices=("critical", "inherited", "coverage"))
    parser.add_argument("--profile", type=int, choices=range(4))
    args = parser.parse_args()
    configure()
    fourth.force()
    if args.only in (None, "inherited"):
        inherited()
    if args.only in (None, "critical"):
        profiles = fourth.PROFILES if args.profile is None else [fourth.PROFILES[args.profile]]
        for row in profiles:
            fourth.critical(row)
    if args.only in (None, "coverage"):
        coverage()
    print(
        "agreements, safe errors, first failure lower bound",
        A,
        reserved.n - A,
        reserved.n - A + 1,
        flush=True,
    )


if __name__ == "__main__":
    main()
