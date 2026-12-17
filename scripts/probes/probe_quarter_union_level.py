"""Check the two-partition level on the ten F17 orbits from probe_quarter_split_trigonal."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")

from itertools import combinations

from probe_quarter_split_trigonal import (
    P,
    cubic_characters,
    curve_counts,
    orbit,
    pencil_count,
)


def main():
    assert P == 17
    chars, sub = cubic_characters()
    remaining = set(combinations(range(1, P), 6))
    counts = {}
    while remaining:
        sites = min(remaining)
        members = orbit(sites)
        remaining -= members
        c = pencil_count(sites)
        if not c:
            continue
        n2, n4 = curve_counts(sites, chars, sub)
        a = (n2 - P**2 - 1) // 2
        b = (4 * a * a - 2 * (P**4 + 1 - n4)) // 8
        assert b - 2 * P * a + 2 * P**2 == 0
        level = 6 * P**2 - 3 * P * a + b
        if c == 2:
            assert level % 4 == 0
        if c >= 3:
            assert level == 0 or (c == 3 and level % 3 == 0)
        print(sites, len(members), c, level)
        counts[c] = counts.get(c, 0) + len(members)
    assert counts == {1: 4224, 2: 1056, 3: 352, 4: 176, 6: 88}


if __name__ == "__main__":
    main()
