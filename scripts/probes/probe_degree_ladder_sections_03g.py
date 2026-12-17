#!/usr/bin/env python3
"""Exact proper sections on complete weighted-degree tails.
Imports the established rank kernel and retained-cap intersection checker.
No operational MCA threshold follows from these component certificates alone.
"""

from fractions import Fraction as F
from math import ceil

if __package__:
    from . import probe_sixteenth_separant_sections as c
    from .probe_multisection_prices_03f import price
else:
    import probe_sixteenth_separant_sections as c
    from probe_multisection_prices_03f import price


# w,d,z,last,hmax,H,V,W,L,U,q0,i. Each lower degree is d*(k-1).
ROWS = (
    (9, 18, 4, 1, 539, 2000000000, 157458, 56040, 13529, 27055, 60320, 1699),
    (8, 23, 4, 1, 524, 2000000000, 149324, 58087, 13529, 26389, 60320, 1683),
    (7, 27, 4, 1, 645, 2000000000, 154154, 59797, 12529, 25012, 60320, 1500),
    (6, 42, 3, 1, 664, 2000000000, 154154, 59797, 12529, 25012, 60320, 1300),
)


def verify(A=213590000, verbose=True):
    out = []
    for row in ROWS:
        w, d, z, last, hmax, H, V, W, L, U, q0, i = row
        c.require(last == 1 and d <= hmax and q0 > i > 0, "linear source conditions")
        c.require(
            H - hmax >= max(V, q0 + W) and max(H, q0 * A) < c.P,
            "affine and characteristic chamber",
        )
        N, J = c.population(H, V, W, L, U)
        margin = None
        need = None
        slope = None
        checks = 0
        stop = (q0 + i - 1) // i
        for h in (d, hmax):
            Np, Jp = c.population(H - h, V - d, W - w, L - last, U - z)
            E = N - Np
            S = Np - i * E
            c.require(E > 0 and S >= 0, "positive quotient and whole-tail degree slope")
            slope = S if slope is None else min(slope, S)
            for g in range(stop + 1):
                q = q0 - i * g
                R = c.rankj(q, W, L, H, U) - c.rankj(
                    q - g, W - w, L - last, H - h, U - z
                )
                c.require(
                    R >= 0 and (g < stop or R == 0),
                    "specified multiplication and full zero tail",
                )
                delta = d * c.D
                constant = E * ((q0 - i) * A + i * c.D) - c.D * (J - Jp) - c.n * R
                value = constant + S * delta
                c.require(value > 0, ("all-tail anchor", row, h, g, value))
                mm = F(value, (q0 - i) * E)
                margin = mm if margin is None else min(margin, mm)
                aa = F(c.D * (J - Jp) + c.n * R - S * delta - i * E * c.D, (q0 - i) * E)
                need = aa if need is None else max(need, aa)
                # Deliberately check an algebraic tail point with M<0.
                far = ((q0 - i) * A + i * c.D) // i + 1
                c.require(
                    (q0 - i) * A + i * c.D - i * far < 0 and constant + S * far > 0,
                    "negative intermediate marking is not an obstruction",
                )
                checks += 1
        fee = price(c.k, A, (hmax, d, w), (H, V, W), L)
        record = (w, d, z, hmax, fee, margin, ceil(need), checks)
        out.append(record)
        if verbose:
            print("ALL-TAIL", record, "minimum slope", slope, flush=True)
    return out


if __name__ == "__main__":
    result = verify()
    print(
        "PASS",
        len(result),
        "full degree tails and",
        sum(x[-1] for x in result),
        "contact/height comparisons",
        flush=True,
    )
