"""Replay the 31 terminal cases of combined-below-half.md at half rate."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: combined_below_half.py")


from math import ceil

if __package__:
    from . import eight_linear as eight
    from . import primary_below_half as primary
    from . import terminal_below_half as terminal
else:
    import eight_linear as eight
    import primary_below_half as primary
    import terminal_below_half as terminal


def coverage():
    assert terminal.A == primary.A == eight.A == 723000000
    assert primary.N == 2**30 and primary.K == 2**29
    assert primary.B == 154095187621958656428822154526901524485
    assert (
        primary.SECTION == (100000000, 60000000) and primary.EXCEPTIONS == primary.N**2
    )
    covered = set()
    for q, w, lo, hi, v, weight, roots in (
        (1, 8, 17, 21, 3400000, 1947150, 15),
        (1, 9, 11, 17, 6897440, 3748800, 14),
        (1, 10, 8, 11, 6897440, 3748800, 14),
        (2, 8, 12, 20, 107584, 58496, 18),
        (2, 9, 11, 16, 690176, 368640, 14),
    ):
        assert (
            v <= primary.SECTION[0]
            and weight <= primary.SECTION[1]
            and roots <= primary.EXCEPTIONS
        )
        for d in range(lo, hi + 1):
            key = (q, w, d)
            assert key not in covered
            covered.add(key)
    assert len(covered) == 31 and covered == primary.TERMINAL
    high = max(
        primary.DISCARDED
        + ceil(primary.ep.phi(d, w, *primary.SECTION) * primary.GRAPH)
        + primary.EXCEPTIONS
        for d, w in ((21, 8), (17, 9), (11, 10))
    )
    isolated = 145359582759600281199703239634715861435
    assert high == 62985804167216346336665733242203749822 < isolated < primary.B
    assert primary.N - primary.A + 1 == 350741825
    print("terminal, isolated, reserve", high, isolated, primary.B - isolated)
    print(
        "agreements, safe errors, first-failure floor",
        primary.A,
        primary.N - primary.A,
        primary.N - primary.A + 1,
    )


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    primary.verify()
    terminal.verify()
    eight.ranges.verify()
    with eight.wc.parameters(primary.A):
        eight.replay()
    coverage()


if __name__ == "__main__":
    verify()
