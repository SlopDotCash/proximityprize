"""Exact coverage at 722500000 hits, including three affine weight-nine tests."""

import argparse
from unittest.mock import patch

if __package__:
    from . import eight_ungraded as eight
    from . import eleven_middle as eleven
    from . import primary_7225 as pr
    from . import signed_7225 as signed
else:
    import eight_ungraded as eight
    import eleven_middle as eleven
    import primary_7225 as pr
    import signed_7225 as signed

N, D, G, A = pr.N, pr.D, pr.G, pr.A
EXTRA = {28: (21, 1989, 675630), 29: (22, 1999, 843354), 30: (22, 1942, 1009940)}


def affine(d):
    """For weight nine use multiplier weight W-9 and all orders up to d+9."""
    m, W, v, c = eight.COMMON
    j, rho, expected = EXTRA[d]
    b = m + rho * j
    assert 4 * c <= W <= v and 4 * (c - 1) <= W - 9 <= v - d
    assert (rho + 1) * (d + 9) < b < pr.B
    p = (W, v, c)
    q = (W - 9, v - d, c - 1)
    Z, T, U = eight.er.dim(p)
    Y, t, u = eight.er.dim(q)
    z = Z - Y
    assert 0 < rho * z < Y
    L = (A * b - rho * (d * D - 9 + G)) * z - D * (T - t) + U - u + (d * D - 9) * Y

    def debit(g):
        order = b - rho * g
        return N * (eight.er.rank(order, p) - eight.er.rank(order - g, q))

    worst, g = max((debit(g), g) for g in range(d + 10))
    assert (L - worst) // ((b - rho) * z) == expected > 0
    print("affine weight nine, degree, worst order, floor", d, g, expected, flush=True)


def cost(q, w, d):
    if w == 8:
        assert q == 1
        return eight.cost(d)
    if w == 9 and d in EXTRA:
        assert q == 1
        _, W, v, _ = eight.COMMON
        return eight.er.prior.charge(d, 9, v, W)
    if w in (9, 10):
        return signed.cost(d, w, q)
    assert w == 11 and q in (1, 2)
    return eleven.cost(d)


def verify(full=False):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert A == eight.A == eleven.A == signed.A == 722500000
    assert pr.B == 154095187621958656428822154526901524485
    assert pr.REMAINING == pr.rs.REMAINING == 146759943553630590310599705471681762236
    if full:
        pr.rs.verify()
        pr.verify()
        eight.replay()
        eleven.verify()
        signed.verify()
    counter = signed.dp.cached_counter()
    with (
        patch.object(eight.wc.h.tc, "count", counter),
        patch.object(eight.er.prior.prior.sh.triangular_profiles, "count", counter),
    ):
        for d in EXTRA:
            affine(d)
    covered = {}
    for q, w, lo, hi in (
        (1, 8, 21, 33),
        (1, 9, 24, 27),
        (1, 9, 28, 30),
        (1, 10, 22, 27),
        (2, 10, 22, 27),
        (1, 11, 22, 23),
        (2, 11, 22, 23),
    ):
        charges = []
        for d in range(lo, hi + 1):
            key = (q, w, d)
            assert key not in covered
            charge = cost(*key)
            assert 0 < charge < pr.REMAINING
            covered[key] = charge
            charges.append(charge)
        print("last degree, weight, degrees, maximum", q, w, lo, hi, max(charges))
    assert len(covered) == 36 and set(covered) == pr.TERMINAL
    maximum = max(covered.values())
    assert N == 2**30 and pr.K == 2**29 and N - A + 1 == 351241825
    print("maximum, gap to required population", maximum, pr.REMAINING - maximum)
    print("agreements, safe errors, first-failure floor", A, N - A, N - A + 1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument(
        "--full",
        action="count",
        help="rerun the primary, residual census and terminal checks",
    )
    full = parser.parse_args().full
    if full and full > 1:
        parser.error("--full may be given at most once")
    verify(bool(full))
