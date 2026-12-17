"""End-to-end arithmetic replay for the written bound in combined-w-half.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: combined_w_half.py")


from math import ceil

if __package__:
    from . import linear_last_half as linear
    from . import nine_both_half as nine
    from . import primary_next_half as primary
    from . import quadratic_factors_half as quadratic
else:
    import linear_last_half as linear
    import nine_both_half as nine
    import primary_next_half as primary
    import quadratic_factors_half as quadratic


def coverage():
    assert primary.A == linear.A == quadratic.A == nine.A == 723050000
    assert primary.N == 2**30 and primary.K == 2**29
    assert primary.B == 154095187621958656428822154526901524485
    assert primary.SECTION == (6897440, 3748800) and primary.EXCEPTIONS == primary.N**2
    covered = set()
    for q, w, lo, hi, degree, weight, roots in (
        (1, 8, 17, 20, 3400000, 1965150, 14),
        (1, 10, 8, 10, 3400000, 1965150, 14),
        (1, 9, 11, 16, 6897440, 3748800, 14),
        (2, 9, 7, 16, 690176, 368640, 14),
        (2, 8, 12, 20, 1035264, 553728, 19),
    ):
        assert degree <= primary.SECTION[0] and weight <= primary.SECTION[1]
        assert roots <= primary.EXCEPTIONS
        for d in range(lo, hi + 1):
            key = (q, w, d)
            assert key not in covered
            covered.add(key)
    assert len(covered) == 32 and covered == primary.TERMINAL
    high = max(
        primary.DISCARDED
        + ceil(primary.ep.phi(d, w, *primary.SECTION) * primary.GRAPH)
        + primary.EXCEPTIONS
        for d, w in ((20, 8), (16, 9), (11, 10))
    )
    isolated = 148794354107775157437565247255553512301
    assert high < isolated < primary.B
    assert primary.N - primary.A + 1 == 350691825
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
    with quadratic.wc.parameters(primary.A):
        quadratic.replay()
        nine.replay()
    linear.verify(full=True)
    coverage()


if __name__ == "__main__":
    verify()
