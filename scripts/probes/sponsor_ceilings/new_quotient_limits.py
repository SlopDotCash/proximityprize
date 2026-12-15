#!/usr/bin/env python3
"""Bounds for one fixed path vector in the power-quotient constructions."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from math import comb

BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513


def check(condition):
    if not condition:
        raise ArithmeticError("power quotient check failed")


def main():
    bounds = {
        "antichain": comb(127, 63),
        "binary forest": comb(134, 67) // 68,
        "split multiset": comb(278, 23),
    }
    for method, value in bounds.items():
        print(f"{method}: {value} < BLS budget")
        check(value < BLS // 2**128)
    n = 1 << 30
    records = {2: 3 * 2**22, 4: 5 * 2**21, 8: 2 * 2**22, 16: 2 * 2**21}
    checked = 0
    for rate, surplus in records.items():
        k = n // rate
        for depth in range(1, 31):
            order = 1 << depth
            h = n // order
            for power in range(1, depth + 1):
                b = 1 << power
                checked += 1
                if (b + 3) * h <= surplus or order // b <= 128:
                    continue
                max_size = k // h + b + 2
                if b == 2:
                    check(rate in (8, 16) and max_size <= 68)
                else:
                    check(rate == 16 and order // b == 256)
                    check((max_size - 1) // (b - 1) <= 23)
    print(f"{checked} parameter triples covered")


if __name__ == "__main__":
    main()
