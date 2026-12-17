"""Verify the two low-rate profiles in discriminant-caps.md.

Every quotient cut uses ordinary contact, including the separate cut
covering all remaining products of last degree at least three.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: discriminant_caps.py")


import json
from fractions import Fraction
from math import ceil

if __package__:
    from . import terminal_caps as tc
else:
    import terminal_caps as tc

cc, ci, N = tc.cc, tc.ci, tc.N

# Rate denominator, agreements, primary (m,W,v,c,l,b), auxiliary (m,W,v,c),
# last-linear residual caps from weight 4, quadratic caps from weight 8.
PROFILES = (
    (
        8,
        312591376,
        (2400, 2855, 5507, 451, 51, 51),
        (11035, 13030, 25700, 1827),
        (34, 32, 29, 26, 23, 19, 13, 6),
        (20, 15, 9),
    ),
    (
        16,
        206201930,
        (1962, 2813, 5921, 414, 42, 58),
        (10805, 15441, 33199, 2135),
        (46, 44, 41, 38, 35, 32, 28, 22, 16, 7),
        (33, 29, 25, 19, 13, 4),
    ),
)


def quadratic(A, k, d, w):
    """Either the coefficient of order k cuts properly or the cover is invariant."""
    original = ci.quadratic(d, w)
    proper = Fraction(A, N) * original
    # volume(3,d',w') uses caps max(1,d'-1), w'-3.
    chart = ci.fi.volume(3, max(2, d - 1), w - 4)
    invariant = 2 * chart + Fraction(A, k * N) * original
    return min(original, max(proper, invariant))


def certify(den, A, primary, aux, one, two):
    m4, W4, v4, c4, ell, b = primary
    m, W, v, c = aux
    k = N // den
    D = k - 1
    d0, w0 = v4 // ell, W4 // ell
    assert N % den == 0 and 6 <= k < A < N and 4 <= ell <= m4
    assert ell**3 <= 108 * (ell - 3) ** 2 and 2 * v4 // ell >= 2
    assert b >= 10 and 10 * d0 + b * w0 >= 10 + 4 * b
    assert (
        max(
            ell * (10 * v4 + b * W4),
            2 * W + v + 1,
            2 * W4 + v4 + 1,
            m,
            m4,
            N,
            k * (2 * d0 + 5),
        )
        < tc.BUDGET
    )
    assert D * v <= m * A and 0 < c4 <= W4 // 4 and 0 < c <= W // 4
    first = cc.board(m4, W4, v4, c4)
    z4, p4, _ = tc.moments(first)
    target = D * p4 + N * first.r
    L = target // (z4 - 1) + 1
    contact = m4 * A - L - (ell - 1) * (A - D)
    assert D * v4 < L and target + L < L * z4 and contact >= 0, (L - D * v4, contact)
    first.audit.update(jets=z4, moment=p4, L=L, contact=contact, ell=ell, b=b)
    board = cc.board(*aux)
    z, p, u = tc.moments(board)
    surplus = m * A * z - D * p + u - N * board.r
    tests = []
    for d, w, q, sharp in [*ci.cuts_for(one, two), (3, 12, 3, False)]:
        assert not sharp
        loss = ci.fi.hm.loss(board, A, D, d, w, q, A - D + 4, shift=W)
        tests.append({"cut": (d, w, q), "loss": loss, "margin": surplus - loss})
    worst = min(tests, key=lambda row: row["margin"])
    assert worst["margin"] > 0, worst
    board.audit.update(jets=z, moment=p, weight_moment=u, surplus=surplus, cuts=tests)
    # Compare the two irreducible branches before testing every linear split.
    for q, caps in enumerate((one, two), 1):
        assert all(
            4 * d >= w and w <= w0 and d <= d0 for w, d in enumerate(caps, 4 * q)
        )
    cost, active, extras = ci.coupled_charge(
        den,
        A,
        (m4, W4, v4, ell, b),
        aux,
        one,
        two,
        quadratic_bound=lambda d, w: quadratic(A, k, d, w),
    )
    assert extras == 0
    # Keep the same reserve as in the product-dependent calculation.
    reserve = (1 + w0) * N**2
    ceiling = ceil(cost) + reserve
    assert ceiling < tc.BUDGET, (ceiling, active, tc.BUDGET)
    return {
        "rate": den,
        "A": A,
        "first_failure_at_least": N - A + 1,
        "primary": first.audit,
        "auxiliary": board.audit,
        "critical_cut": worst,
        "one": one,
        "two": two,
        "active_charge": [*active[:3], str(active[3])],
        "extras": reserve,
        "ceiling": ceiling,
        "budget": tc.BUDGET,
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Certificate checks require assertions")
    for profile in PROFILES:
        print(json.dumps(certify(*profile)), flush=True)
