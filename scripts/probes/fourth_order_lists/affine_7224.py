"""Exact affine-order tests for weights nine and ten at 722400000 hits."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: affine_7224.py")


from math import ceil
from unittest.mock import patch

if __package__:
    from . import eight_ungraded as eight
    from . import primary_7224 as pr
else:
    import eight_ungraded as eight
    import primary_7224 as pr

N, D, G, A = pr.N, pr.D, pr.G, pr.A
MINIMUM = 9700
ROWS = {
    (1, 9): (
        25,
        [
            (19, 2149),
            (20, 2098),
            (21, 2050),
            (21, 1989),
            (22, 1999),
            (22, 1942),
            (23, 1899),
            (24, 1858),
            (24, 1855),
        ],
    ),
    (1, 10): (26, [(20, 1983), (21, 1939), (22, 1898), (22, 1894), (23, 1854)]),
    (2, 10): (26, [(20, 1979), (21, 1936), (22, 1894), (22, 1891), (23, 1851)]),
}
TABLE = {
    (q, w, start + i): row
    for (q, w), (start, rows) in ROWS.items()
    for i, row in enumerate(rows)
}


def cost(d, w, q, scale=1):
    assert (q, w, d) in TABLE
    _, W, v, _ = eight.COMMON
    return ceil(q * (pr.K + 80) ** 3 * eight.ep.phi(d, w, scale * v, scale * W))


def affine(q, w, d, *, hits=A, scale=1):
    m, W, v, c = (value * scale for value in eight.COMMON)
    j, rho = TABLE[q, w, d]
    rho *= scale
    gamma = hits - D + 4
    b = m + rho * j
    assert 4 * c <= W <= v and 4 * (c - q) <= W - w <= v - d
    assert (rho + 1) * (d + w) < b < pr.B
    p = (W, v, c)
    mult = (W - w, v - d, c - q)
    Z, T, U = eight.er.dim(p)
    Y, t, u = eight.er.dim(mult)
    z = Z - Y
    assert 0 < rho * z < Y
    L = (
        (hits * b - rho * (d * D - w + gamma)) * z
        - D * (T - t)
        + U
        - u
        + (d * D - w) * Y
    )

    def debit(g):
        order = b - rho * g
        return N * (eight.er.rank(order, p) - eight.er.rank(order - g, mult))

    worst, g = max((debit(g), g) for g in range(d + w + 1))
    floor = (L - worst) // ((b - rho) * z)
    print("q,w,d,j,rho,worst,floor", q, w, d, j, rho, g, floor, flush=True)
    assert floor > 0
    return floor


def verify(hits=A):
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (N, D, G, A) == (2**30, 2**29 - 1, 185529093, 722400000)
    assert len(TABLE) == 19 and TABLE.keys() <= pr.TERMINAL
    assert hits in (A, 722389251)
    assert (
        6 * hits >= N
        and 10 * (hits - pr.K) >= N
        and 2 * max(eight.COMMON) < pr.K - 2600
    )

    def scale(q, w, d):
        return 2 if hits == 722389251 and (q, w, d) == (1, 10, 26) else 1

    counter = eight.er.prior.prior.sh.prices.cached_counter()
    with (
        patch.object(eight.wc.h.tc, "count", counter),
        patch.object(eight.er.prior.prior.sh.triangular_profiles, "count", counter),
    ):
        minimum = min(affine(*key, hits=hits, scale=scale(*key)) for key in TABLE)
    maximum = max(cost(d, w, q, scale(q, w, d)) for q, w, d in TABLE)
    assert minimum == (MINIMUM if hits == A else 703) and maximum < pr.REMAINING
    print("minimum margin, maximum charge", minimum, maximum)
    return maximum


if __name__ == "__main__":
    verify()
