#!/usr/bin/env python3
"""Complete index-ten linear removal from 8D onward at A=213500000.
This is a component certificate; the other endgame cases are not certified here.
"""

from fractions import Fraction as F

if __package__:
    from . import probe_sixteenth_separant_sections as c
    from .probe_multisection_prices_03f import price
else:
    import probe_sixteenth_separant_sections as c
    from probe_multisection_prices_03f import price


A = 213500000
SOURCE = (2000000000, 169193, 52411, 17000, 27850)
Q0 = 60320
# Slope 1815 at these actual (d,z) pairs; 1715 elsewhere.
HIGH = {
    (6, 4),
    (7, 3),
    (8, 2),
    (8, 3),
    (9, 2),
    (9, 3),
    (10, 2),
    (11, 2),
    (12, 2),
    (13, 2),
}


def bridge(verbose=True):
    H, V, W, L, U = SOURCE
    N, J = c.population(H, V, W, L, U)
    c.require(N == c.count(H, V, W, L, U), "independent bridge source count")
    c.require(
        H - 1350 >= max(V, Q0 + W) and max(H, Q0 * A) < c.P,
        "affine height and characteristic chamber",
    )
    minimum = None
    checks = classes = 0
    for d in range(5, 14):
        for z in range(max(2, 10 - d), 6):
            i = 1815 if (d, z) in HIGH else 1715
            lo = max(d, 10) * c.D
            hi = 13 * c.D
            bend = c.D + 3 * A
            points = sorted({lo, hi, *([bend] if lo <= bend <= hi else [])})
            for h in (d, 1350):
                Np, Jp = c.population(H - h, V - d, W - 10, L - 1, U - z)
                E = N - Np
                c.require(E > 0, "exact linear-factor quotient")
                stop = (Q0 + i - 1) // i
                for g in range(stop + 1):
                    q = Q0 - i * g
                    R = c.rankj(q, W, L, H, U) - c.rankj(
                        q - g, W - 10, L - 1, H - h, U - z
                    )
                    c.require(
                        R >= 0 and (g < stop or R == 0),
                        "complete specified local-image tail",
                    )
                    for delta in points:
                        eta = min(F(A - c.D), F(delta - 4 * c.D, 3))
                        val = (
                            E * (Q0 * A - i * (delta + eta))
                            + Np * delta
                            - c.D * (J - Jp)
                            - c.n * R
                        )
                        c.require(val > 0, ("Ten bridge", d, z, h, g, delta, val))
                        normalized = F(val, (Q0 - i) * E)
                        minimum = (
                            normalized if minimum is None else min(minimum, normalized)
                        )
                        checks += 1
            classes += 1
    c.require(classes == 30, "all actual small-degree combined classes")
    if verbose:
        print(
            "TEN BRIDGE",
            classes,
            "classes",
            checks,
            "comparisons; minimum normalized margin",
            minimum,
            flush=True,
        )
    return minimum, checks


def uniform_and_price(verbose=True):
    m = 192000
    H = 8000000000
    W = 221488
    L = 55168
    U = 109344
    V = (m * A - 1) // c.D
    N, J = c.population(H, V, W, L, U)
    c.require(
        H >= V >= m + W and max(H, m * A) < c.P, "ordinary source and characteristic"
    )
    c.require(N == c.count(H, V, W, L, U), "independent ordinary population")
    surplus = m * A * N - c.D * J - c.n * c.rankj(m, W, L, H, U)
    margins = []
    for low, eta in ((8, 5 * c.D // 3), (9, 2 * c.D), (13, A - c.D)):
        debit = 0
        for j in range(1, 1 + min(H // 4, V // 4, W // 10, L, U // 2)):
            v = min(V - 4 * j, (m * A - 1 - j * low * c.D - (j - 1) * eta) // c.D)
            if v < 0:
                break
            debit += eta * c.count(H - 4 * j, v, W - 10 * j, L - j, U - 2 * j)
        c.require(surplus - debit > 0, ("ordinary Ten range", low))
        margins.append(F(surplus - debit, m * N))
    c.require(
        all(a <= b for a, b in zip(SOURCE, (H, V, W, L, U))),
        "bridge is inside the ordinary auxiliary envelope",
    )
    c.require(
        4 * c.D + 3 * (5 * c.D // 3) + 2 >= 9 * c.D
        and 4 * c.D + 3 * (2 * c.D) + 2 >= 10 * c.D,
        "two ordinary overlap endpoints",
    )
    fee = price(c.k, A, (1350, 42, 10), (H, V, W), L)
    if verbose:
        print(
            "TEN COMPLETE 8D..field bound; uniform margin floors",
            [int(x) for x in margins],
            "retained common-envelope regular fee",
            fee,
            flush=True,
        )
    return fee


def controls():
    checks = 0
    for d in range(1, 43):
        for z in range(2, 7):
            possible = 10 <= 2 * d + 1 and 10 <= d + z and 2 * z <= 11
            if not possible:
                continue
            c.require(d >= 5 and z <= 5, "actual support bounds")
            if d <= 13:
                c.require(
                    (d, z)
                    in {
                        (dd, zz)
                        for dd in range(5, 14)
                        for zz in range(max(2, 10 - dd), 6)
                    },
                    "bridge class exhaustion",
                )
            else:
                c.require(d * c.D > 13 * c.D, "larger degrees use the ordinary tail")
            checks += 1
    print("PASS", checks, "support-degree cases", flush=True)


if __name__ == "__main__":
    controls()
    bridge()
    uniform_and_price()
    print(
        "PASS complete Ten component at A=213500000; no complete MCA threshold claimed",
        flush=True,
    )
