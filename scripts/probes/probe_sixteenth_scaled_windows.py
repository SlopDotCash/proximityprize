#!/usr/bin/env python3
"""Exact continuation of the sixteenth-rate certificate, reusing its checked lattice kernel.
No saved counts, network, floating arithmetic or disabled assertions are used.
"""

import argparse

if __package__:
    from . import probe_sixteenth_separant_sections as c
else:
    import probe_sixteenth_separant_sections as c


def configure(agreement):
    c.require(c.k < agreement <= c.n, "agreement range")
    c.require(not c.FRONTIER_MODE, "configure once per process")
    c.A = agreement
    c.configure_graded()
    c.LOW_START = 457
    c.LOW_END = 642
    c.EIGHT_END = 21
    heights = {
        "primary": 5500,
        "middle": 2500000,
        "base": 100000000,
        "ten": 250000000,
        "quadratic": 50000000,
        "nine2": 200000000,
    }
    scales = {
        "base": 2,
        "ten": 4,
        "nine": 4,
        "eight": 4,
        "seven": 4,
        "nine2": 2,
        "short8": 8,
        "short8d": 8,
        "short7": 8,
        "short6": 4,
        "short6d": 4,
    }
    for idx, row in enumerate(c.UNIFORM):
        name, m, W, H, L, U, corners = row
        if name == "early":
            H = 10200
            corners = corners[1:]
        if name == "quadratic":
            corners = [(3, 3, 8, 21, 2), (3, 3, 7, 24, 2)]
        if name == "nine":
            W, L, U, H = 13966, 3432, 6860, 200000000
        if name == "eight":
            W, L, U, H = 14133, 3448, 6893, 100000000
        if name == "seven":
            W, L, U, H = 14300, 3458, 6914, 100000000
        if name == "short8":
            W, L, U, H = 7386, 1764, 3520, 174817
            corners = [(620, 3, 8, 4), (560, 3, 9, 16), (551, 16, 9, 16)]
        if name == "short7":
            W, L, U, H = 7405, 1760, 3520, 168931
            corners = [(642, 3, 7, 4)]
        H = heights.get(name, H)
        scale = scales.get(name, 1)
        c.UNIFORM[idx] = (
            name,
            m * scale,
            W * scale,
            H * scale,
            L * scale,
            U * scale,
            corners,
        )
    c.UNIFORM.append(
        ("early_height", 144, 171, 10000, 41, 82, c.trans(2200, 85, 24)[:1])
    )
    c.UNIFORM.append(("short9", 6000, 7360, 220000, 1730, 3491, [(540, 17, 9, 17)]))
    c.g0 = (5500, (80 * c.A - 1) // c.D, 94)
    for idx in [16, 23, 25]:
        old = c.SIGNED_BODIES[idx]
        new = (old[0], c.LOW_START, *old[2:])
        c.SIGNED_BODIES[idx] = new
        c.SIGNED_INTERVAL_CAP[new] = c.SIGNED_INTERVAL_CAP[old]
        c.REBATES[new] = c.REBATES[old]
    low = (8, 3, 1350, 115222, 103904, 23550, 20000000000, 3523, 4)
    pos = len(c.SIGNED_BODIES)
    c.SIGNED_BODIES.append(low)
    c.SIGNED_INTERVAL_CAP[low] = 46833
    c.REBATES[low] = 696
    c.SIGNED_INTERVALS.extend(
        (pos, d, 313955 - (d - 13) * 2000, d * c.D, 21 * c.D) for d in range(13, 21)
    )
    tail = (8, 3, 1350, 60320, 59797, 12529, 2000000000, 1686, 5)
    pos = len(c.SIGNED_BODIES)
    c.SIGNED_BODIES.append(tail)
    c.SIGNED_INTERVAL_CAP[tail] = 25012
    c.REBATES[tail] = 119
    c.SIGNED_INTERVALS.extend((pos, d, 154154, d * c.D, 21 * c.D) for d in (18, 19, 20))
    c.SIGNED_INTERVALS.extend(
        [(24, 22, 1240000, 22 * c.D, 24 * c.D), (24, 23, 1220000, 23 * c.D, 24 * c.D)]
    )
    c.SIGNED_INTERVALS.extend(
        [
            (10, 20, 153000, 20 * c.D, 21 * c.D),
            (15, 20, 154000, 20 * c.D, 21 * c.D),
            (25, 16, 1850000, 16 * c.D, 24 * c.D),
            (25, 17, 1820000, 17 * c.D, 24 * c.D),
        ]
    )


def main():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument("--agreement", type=int, default=213600000)
    p.add_argument(
        "--only", choices=["all", "signed", "uniform", "controls"], default="all"
    )
    args = p.parse_args()
    configure(args.agreement)
    if args.only in ("all", "controls"):
        c.controls()
    if args.only == "controls":
        return
    if args.only in ("all", "signed"):
        c.signed_intervals()
    if args.only == "signed":
        return
    caps = c.check_uniform()
    if args.only == "uniform":
        return
    # The two Early choices have identical m, W, L and U. Verify
    # the common envelope before using it for the pooled prefix.
    c.require(
        all(a >= b for a, b in zip(caps["early"], caps["early_height"], strict=True)),
        "split early envelope",
    )
    rows = {row[0]: row for row in c.UNIFORM}
    c.require(
        rows["early_height"][-1] + rows["early"][-1] == c.trans(2200, 85, 24),
        "complete early transition",
    )
    c.require(
        rows["early_height"][-1][0][0] > c.g2[0],
        "early height cannot remove a terminal shape",
    )
    c.finish(caps)
    for caps in c.COUNT_CASES:
        c.require(
            c.count(*caps) == c.alternative_population(*caps), "independent strip count"
        )
    print(
        "independent populations",
        len(c.POPULATION_CASES),
        "strip/graph counts",
        len(c.COUNT_CASES),
        flush=True,
    )


if __name__ == "__main__":
    main()
