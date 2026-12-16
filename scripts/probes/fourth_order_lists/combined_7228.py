"""Exact coverage and optional full arithmetic replay for combined-7228.md."""

import argparse

if __package__:
    from . import (
        eight_middle,
        eight_ranges,
        higher_weights,
        nine_ranges,
        seventeen_ranges,
        ten_ranges,
    )
    from . import primary_7228 as pr
else:
    import eight_middle
    import eight_ranges
    import higher_weights
    import nine_ranges
    import primary_7228 as pr
    import seventeen_ranges
    import ten_ranges


def cost(q, w, d):
    if w == 8:
        assert q == 1 and 17 <= d <= 25
        if d == 17:
            return seventeen_ranges.COST
        if d <= 20:
            return eight_ranges.cost(d)
        return eight_middle.cost(d)
    if w == 9:
        return nine_ranges.cost(d, q)
    if w == 10:
        return ten_ranges.cost(d, q)
    assert w == 11 and q in (1, 2)
    return higher_weights.cost(d, w)


def verify(full=False):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert pr.A == eight_middle.A == 722800000
    assert (
        eight_ranges.A
        == seventeen_ranges.A
        == nine_ranges.A
        == ten_ranges.A
        == 722000000
        < pr.A
    )
    assert pr.B == 154095187621958656428822154526901524485
    assert pr.DISCARDED == 2901378062798193756418130221411523428
    if full:
        pr.verify()
        seventeen_ranges.verify()
        eight_ranges.replay()
        eight_middle.replay()
        nine_ranges.verify()
        ten_ranges.verify()
        higher_weights.verify()
    covered = {}
    for q, w, lo, hi in (
        (1, 8, 17, 17),
        (1, 8, 18, 20),
        (1, 8, 21, 25),
        (1, 9, 11, 22),
        (1, 10, 8, 18),
        (1, 11, 7, 12),
        (2, 9, 11, 22),
        (2, 10, 10, 17),
        (2, 11, 9, 11),
    ):
        vals = []
        for d in range(lo, hi + 1):
            assert (q, w, d) not in covered
            charge = cost(q, w, d)
            assert 0 < charge < pr.B + 1 - pr.DISCARDED
            covered[q, w, d] = charge
            vals.append(charge)
        print("last degree, weight, degrees, maximum", q, w, lo, hi, max(vals))
    assert len(covered) == 61 and set(covered) == pr.TERMINAL
    maximum = max(covered.values())
    isolated = 146295311703084195092761508219863815351
    assert maximum + pr.DISCARDED < isolated < pr.B
    print(
        "maximal terminal, combined, reserve",
        maximum,
        maximum + pr.DISCARDED,
        pr.B - isolated,
    )
    assert pr.N == 2**30 and pr.K == 2**29 and pr.N - pr.A + 1 == 350941825
    print(
        "agreements, safe errors, first-failure floor",
        pr.A,
        pr.N - pr.A,
        pr.N - pr.A + 1,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--full", action="count", help="rerun each underlying certificate too"
    )
    full = parser.parse_args().full
    if full and full > 1:
        parser.error("--full may be given at most once")
    verify(bool(full))
