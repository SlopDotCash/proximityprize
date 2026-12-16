"""Half-rate safety at 722350000 agreements. See combined-722350.md."""

import argparse

if __package__:
    from . import degree_26_half, early_eleven, early_twelve, late_eleven, outer_722350
else:
    import degree_26_half
    import early_eleven
    import early_twelve
    import late_eleven
    import outer_722350

A = 722350000
N = 2**30
MAXIMUM = 58291022578424257196234280294023168000


def verify(full=False):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    ref = outer_722350.old.ref
    assert (N, A, ref.K) == (outer_722350.N, outer_722350.A, 2**29)
    assert ref.rs.ap.A == 722000000 and len(ref.rs.TERMINAL) == 268
    if full:
        ref.rs.verify()
    cover = outer_722350.verify(full)
    assert len(cover) == 50
    assert all(
        722000000 <= count <= A
        for count in (
            early_eleven.A,
            early_twelve.A,
            degree_26_half.A,
            late_eleven.PARAM[27][0],
            late_eleven.PARAM[28][0],
        )
    )
    rest = {}
    for test, size in (
        (early_eleven, 8),
        (degree_26_half, 2),
        (late_eleven, 4),
        (early_twelve, 4),
    ):
        part = test.verify(full)
        assert len(part) == size and rest.keys().isdisjoint(part)
        rest.update(part)
    assert rest.keys() == outer_722350.PENDING and cover.keys().isdisjoint(rest)
    cover.update(rest)
    assert len(cover) == 68 and min(cover.values()) > 0
    assert max(cover.values()) == cover[1, 11, 28] == MAXIMUM < ref.REMAINING
    assert N - A + 1 == 351391825
    print(
        "cases, maximum charge, shortfall", len(cover), MAXIMUM, ref.REMAINING - MAXIMUM
    )
    print("agreements, safe errors, first-failure floor", A, N - A, N - A + 1)
    return cover


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--full",
        action="count",
        help="recompute the residual census and all specialized comparisons",
    )
    full = parser.parse_args().full
    if full and full > 1:
        parser.error("--full may be given at most once")
    verify(bool(full))
