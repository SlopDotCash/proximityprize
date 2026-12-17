"""Repair the reserved weight-eight degree-22 coefficient comparison.

This checks the same written state inequalities as fibre_low_weight, with new
fixed support and prices. Geometry and retained-pattern interpretation remain
inherited. The complete low-weight replay must still verify all other cases.
"""

import argparse
import json
from pathlib import Path

if __package__:
    from . import affine_multigrade as a, fibre_low_weight as low
else:
    raise RuntimeError("Run this verifier as a package module")

SPEC = (263625, 230935, 357407, 48481, 792000)
PRICES = {50: (154686159, 4070689), 51: (154686324, 4070693), 52: (154686489, 4070697)}


def cutoff_at(hits):
    er, u, e = low.af.er, low.af.u, low.af.e
    m, W, V, c, j, price = e.AFFINE[22]
    p, q, z, y, C = u.supports(22, (m, W, V, c))
    L = m + price * j
    a.require(y > price * z, "positive cutoff excess coefficient")
    left = (
        (hits * L - price * (22 * a.D - 8 + hits - a.D + 4)) * z
        + C
        + (22 * a.D - 8) * y
    )
    worst = max(
        a.N * (er.rank(L - price * g, p) - er.rank(L - price * g - g, q))
        for g in range(31)
    )
    return (worst - left) // (y - price * z) + 1


def row(hits, cutoff, mu, states, k):
    m, W, V, c, H = SPEC
    d, w, q, j, M = 22, 8, 1, 17, 10**8
    cp, price = PRICES[mu]
    a.require(cp >= M and 0 <= 24 * price <= cp, "nonnegative height prices")
    a.require(
        W <= low.SOURCE8[1] and V <= low.SOURCE8[2], "already charged cofactor caps"
    )
    a.require(4 * c <= W <= V < a.D + 1 - 2600 and H >= 2 * V, "source caps")
    a.require(
        4 * (c - 1) <= W - w <= V - d and H - mu >= 2 * (V - d), "multiplier caps"
    )
    a.require(2 * m * a.N + 5 < a.BUDGET, "witness and characteristic")
    tilts = ((2, 1, H),)
    mt = ((2, 1, H - mu),)
    Z, T, U = a.moments(W, V, c, tilts, k)
    Y, t, b = a.moments(W - w, V - d, c - q, mt, k)
    R = a.rank(m, W, V, c, tilts, k)
    Rp = a.rank(m - j, W - w, V - d, c - q, mt, k)
    slope = Rp - a.rank(m - j - 1, W - w, V - d, c - q, mt, k)
    a.require(Z > Y > 0 and 0 <= slope <= Y, "dimensions and supporting slope")
    offset = R - Rp - j * slope
    debit = max(
        M * (offset + slope * g) - Y * (cp * h + price * cs[0]) for g, cs, h in states
    )
    left = m * hits * (Z - Y) - a.D * (T - t) + U - b + (21 * a.D - 8) * Y
    surplus = (
        M * left - Y * price * 156 * a.D - a.N * debit - Y * (cp - M) * (cutoff + a.D)
    )
    return {
        "mu": mu,
        "support": SPEC,
        "content_price": cp,
        "pair_price": price,
        "j": j,
        "M": M,
        "Z": Z,
        "T": T,
        "U": U,
        "Y": Y,
        "Tprime": t,
        "Uprime": b,
        "rank": R,
        "multiplier_rank": Rp,
        "slope": slope,
        "offset": offset,
        "debit": debit,
        "surplus": surplus,
        "floor": surplus // (M * Y),
        "states": len(states),
    }


def verify(hits=722293000, cutoff=None, report=None):
    a.require(__debug__, "Inherited state checks require assertions enabled")
    a.require(722000000 <= hits <= 722298000, "marking interval")
    actual = cutoff_at(hits)
    if cutoff is None:
        cutoff = actual
    a.require(cutoff == actual and cutoff >= 285294329, "complete degree-22 cutoff")
    a.require(low.af.u.M == 10**8, "price denominator")
    _, ds, _, states, _ = low.af.er.ceilings(8, (1,) * 13)
    a.require(ds == [13] and len(states) == 1992, "full Newton-state inventory")
    rows = []
    for mu in (50, 51, 52):
        r = row(hits, cutoff, mu, states, 101)
        a.require(
            r == row(hits, cutoff, mu, states, 100003), "two exact specializations"
        )
        a.require(
            r["surplus"] > 0, ("strict reserved comparison", hits, mu, r["floor"])
        )
        rows.append(r)
        if report is not None:
            report.setdefault("graded_reserved", []).append(
                [mu, r["floor"], len(states)]
            )
        print("PASS reserved-weight-eight", hits, mu, r["floor"], flush=True)
    return {
        "hits": hits,
        "cutoff": cutoff,
        "rows": rows,
        "scope": "Only weight 8, degree 22, r=8, pi=1^13; no complete list endpoint.",
    }


def main():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument("--hits", type=int, default=722293000)
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    r = verify(args.hits)
    if args.report:
        args.report.write_text(json.dumps(r, indent=2) + "\n")


if __name__ == "__main__":
    main()
