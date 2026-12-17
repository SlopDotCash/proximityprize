#!/usr/bin/env python3
"""Exact all-tail product sections with assigned-factor contact and one row budget.
These component certificates do not constitute a complete production MCA threshold.
"""

from fractions import Fraction as F

if __package__:
    from . import probe_sixteenth_separant_sections as c
    from .probe_multisection_prices_03f import price as retained_price
else:
    import probe_sixteenth_separant_sections as c
    from probe_multisection_prices_03f import price as retained_price


A = 213500000
SOURCE = (2000000000, 179039, 53451, 17000, 24810)
Q0 = 60320
# actual d,z,number of irreducible factors,slope; always w=10,last=2,h in[d,1350].
ROWS = (
    (4, 6, 1, 1657),
    (4, 6, 2, 1491),
    (5, 5, 1, 1734),
    (5, 5, 2, 1560),
    (6, 4, 1, 1820),
    (6, 4, 2, 1638),
    (8, 4, 1, 1778),
    (8, 4, 2, 1600),
    (10, 4, 1, 1737),
    (10, 4, 2, 1737),
)


def certificate(d, z, s, i, rho=None, verbose=True):
    H, V, W, L, U = SOURCE
    w = 10
    last = 2
    hmax = 1350
    c.require(
        w <= 2 * d + last and w <= d + z and 2 * last <= z <= (w + last) // 2,
        "actual support feasibility",
    )
    c.require(
        H - hmax >= max(V, Q0 + W) and max(H, Q0 * A) < c.P,
        "characteristic and affine chamber",
    )
    N, J = c.population(H, V, W, L, U)
    c.require(N == c.count(H, V, W, L, U), "independent source population")
    lower = F(max(d * c.D, s * (4 * c.D + 3)))
    bend = (
        F(4 * s * c.D + 3 * (s - 1) + 3 * (A - c.D))
        if rho is None
        else F(c.D + 3 * A) / rho
    )
    points = [lower] + ([bend] if bend > lower else [])
    margin = None
    arg = None
    checks = 0
    least_slope = None
    for h in (d, hmax):
        Np, Jp = c.population(H - h, V - d, W - w, L - last, U - z)
        E = N - Np
        S = Np - i * E
        c.require(
            E > 0 and S >= 0, "positive quotient and nonnegative complete-tail slope"
        )
        least_slope = S if least_slope is None else min(least_slope, S)
        stop = (Q0 + i - 1) // i
        for g in range(stop + 1):
            q = Q0 - i * g
            R = c.rankj(q, W, L, H, U) - c.rankj(q - g, W - w, L - last, H - h, U - z)
            c.require(
                R >= 0 and (g < stop or R == 0),
                "specified local image and complete zero tail",
            )
            for delta in points:
                eta = (
                    min(F(A - c.D), F(delta - 4 * s * c.D - 3 * (s - 1), 3))
                    if rho is None
                    else min(F(A - c.D), (rho * delta - 4 * c.D) / 3)
                )
                value = (
                    E * (Q0 * A - i * (delta + eta))
                    + Np * delta
                    - c.D * (J - Jp)
                    - c.n * R
                )
                c.require(
                    value > 0, ("product section", d, z, s, i, rho, h, g, delta, value)
                )
                normalized = F(value, (Q0 - i) * E)
                if margin is None or normalized < margin:
                    margin = normalized
                    arg = (h, g, delta)
                checks += 1
    if verbose:
        print(
            "PRODUCT SECTION",
            d,
            z,
            s,
            i,
            "rho",
            rho,
            "margin",
            margin,
            "at",
            arg,
            "checks",
            checks,
            flush=True,
        )
    return margin, checks


def joint_pair(verbose=True):
    H, V, W, L, U = SOURCE
    N, J = c.population(H, V, W, L, U)
    # Each of two components has actual (d,w,last,z)=(7,5,1,2), height 7..675.
    # Its evaluation-row rank is at most this quotient dimension.
    rank_cap = N - c.population(H - 675, V - 7, W - 5, L - 1, U - 2)[0]
    Emin = N - c.population(H - 14, V - 14, W - 10, L - 2, U - 4)[0]
    rho = F(rank_cap, Emin)
    c.require(F(1, 2) <= rho < 1, "valid two-component row share")
    for h1 in (7, 675):
        for h2 in (7, 675):
            E = N - c.population(H - h1 - h2, V - 14, W - 10, L - 2, U - 4)[0]
            for h in (h1, h2):
                Ei = N - c.population(H - h, V - 7, W - 5, L - 1, U - 2)[0]
                c.require(
                    E >= Emin and Ei <= rank_cap and Ei <= rho * E,
                    "component rank share at all height corners",
                )
    result = certificate(14, 4, 2, 1495, rho, verbose)
    fee = retained_price(c.k, A, (675, 7, 5), (H, V, W), L)
    # Negative control: the factor-count-only bound fails at the same fixed parameters.
    i = 1495
    delta = F(8 * c.D + 3 + 3 * (A - c.D))
    old_min = None
    for h in (14, 1350):
        Np, Jp = c.population(H - h, V - 14, W - 10, L - 2, U - 4)
        E = N - Np
        for g in range((Q0 + i - 1) // i + 1):
            q = Q0 - i * g
            R = c.rankj(q, W, L, H, U) - c.rankj(q - g, W - 10, L - 2, H - h, U - 4)
            val = (
                E * (Q0 * A - i * (delta + A - c.D))
                + Np * delta
                - c.D * (J - Jp)
                - c.n * R
            )
            old_min = val if old_min is None else min(old_min, val)
    c.require(old_min < 0, "same-source factor-count-only comparison fails")
    if verbose:
        print(
            "JOINT ROW SHARE",
            rho,
            "regular fee for one omitted component",
            fee,
            "negative old comparison",
            old_min,
            flush=True,
        )
    return result, fee


def main():
    results = [certificate(*row) for row in ROWS]
    result, fee = joint_pair()
    print(
        "PASS",
        len(results) + 1,
        "proper-section classes;",
        sum(x[1] for x in results) + result[1],
        "complete contact/height/degree comparisons; no complete MCA threshold claimed",
        flush=True,
    )


if __name__ == "__main__":
    main()
