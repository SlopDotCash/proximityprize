"""Match the full degree census with the population bounds in combined-7224.md."""

import argparse

if __package__:
    from . import affine_7224 as affine
    from . import eight_7224 as eight
    from . import higher_7224 as higher
    from . import primary_7224 as pr
    from . import signed_7224 as signed
else:
    import affine_7224 as affine
    import eight_7224 as eight
    import higher_7224 as higher
    import primary_7224 as pr
    import signed_7224 as signed


def verify(full=False):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert 722400000 == pr.A == eight.A == higher.A == affine.A == signed.A
    assert (pr.N, pr.K, pr.G) == (2**30, 2**29, 185529093)
    assert pr.REMAINING == pr.rs.REMAINING == 146759943553630590310599705471681762236
    if full:
        pr.rs.verify()
        pr.verify()
        eight.verify()
        affine.verify()
        signed.verify()
        higher.verify()
    cover = {}

    def include(q, w, lo, hi, source):
        counts = []
        for d in range(lo, hi + 1):
            key = (q, w, d)
            assert key not in cover
            if source is eight:
                assert (q, w) == (1, 8)
                charge = eight.cost(d)
            elif source is higher:
                assert q in (1, 2)
                charge = higher.cost(d, w)
            else:
                charge = source.cost(d, w, q)
            assert 0 < charge < pr.REMAINING
            cover[key] = charge
            counts.append(charge)
        print("last degree, weight, range, maximum", q, w, lo, hi, max(counts))

    include(1, 8, 21, 35, eight)
    include(1, 9, 24, 24, signed)
    include(1, 9, 25, 33, affine)
    for q in (1, 2):
        include(q, 10, 22, 25, signed)
        include(q, 10, 26, 30, affine)
        include(q, 11, 22, 26, higher)
        include(q, 12, 22, 22, higher)
    assert set(cover) == pr.TERMINAL and len(cover) == 55
    maximum = max(cover.values())
    assert pr.N - pr.A + 1 == 351341825
    print("largest case, shortfall", maximum, pr.REMAINING - maximum)
    print(
        "agreements, safe errors, first-failure floor",
        pr.A,
        pr.N - pr.A,
        pr.N - pr.A + 1,
    )

    return cover


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--full",
        action="count",
        help="include residual, primary and terminal calculations",
    )
    full = parser.parse_args().full
    if full and full > 1:
        parser.error("--full may be given at most once")
    verify(bool(full))
