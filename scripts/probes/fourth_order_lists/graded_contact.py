"""Exact graded affine local comparisons; no list-bound assembly.

Run: python3 -B -m scripts.probes.fourth_order_lists.graded_contact
Uses only standard library and the repository's exact counting engines.
"""

import argparse
import json
from functools import cache
from math import ceil
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch
from . import combined_722349 as base

N, D = 2**30, 2**29 - 1
A = 722330000
require = base.require
ep = base.ep


@cache
def dimensions(W, v, c, H):
    return ep.hl.dimensions(SimpleNamespace(W=W, v=v, c=c), ((2, 1, H),))


@cache
def rank(order, W, v, c, H):
    return ep.hl.rank(order, W, v, c, ((2, 1, H),), k=100003)[2]


def comparison(q, w, d, mu, profile, hits=A, dual_count=False):
    b, W, v, c, rho_max, H = profile
    require(2 * d <= mu <= 2 * d + w, "grade range")
    require(4 * c <= W <= v < D + 1 - 2600 and H >= 2 * v, "source support")
    require(
        4 * (c - q) <= W - w <= v - d and H - mu >= 2 * (v - d), "multiplier support"
    )
    require(b * N + 5 < base.le.pr.B, "cofactor witness size")
    Z, T, U = dimensions(W, v, c, H)
    Y, t, u = dimensions(W - w, v - d, c - q, H - mu)
    z = Z - Y
    require(z > 0, "positive quotient width")
    rho = min(rho_max, (Y - 1) // z)
    require(
        0 < rho * z < Y and b > (rho + 1) * (d + w), "affine excess slope and orders"
    )
    gamma = hits - D + 4
    left = (
        (hits * b - rho * (d * D - w + gamma)) * z
        - D * (T - t)
        + U
        - u
        + (d * D - w) * Y
    )
    debits = []
    for g in range(d + w + 1):
        r = rank(b - rho * g, W, v, c, H)
        rr = rank(b - (rho + 1) * g, W - w, v - d, c - q, H - mu)
        if dual_count:
            require(
                r == ep.hl.rank(b - rho * g, W, v, c, ((2, 1, H),), k=101)[2],
                "source rank specializations",
            )
            require(
                rr
                == ep.hl.rank(
                    b - (rho + 1) * g, W - w, v - d, c - q, ((2, 1, H - mu),), k=101
                )[2],
                "multiplier rank specializations",
            )
        debits.append(N * (r - rr))
    worst = max(debits)
    surplus = left - worst
    margin = surplus // ((b - rho) * z)
    charge = ceil(q * (D + 1 + 80) ** 3 * ep.phi(d, w, v, W))
    require(charge < base.outer.old.ref.REMAINING, "actual cofactor cap")
    return {
        "q": q,
        "w": w,
        "d": d,
        "grade": mu,
        "profile": list(profile),
        "rho": rho,
        "Z": Z,
        "Y": Y,
        "quotient_width": z,
        "excess_slope": Y - rho * z,
        "surplus": surplus,
        "margin": margin,
        "worst_contacts": [g for g, x in enumerate(debits) if x == worst],
        "charge": charge,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--agreements", type=int, default=A)
    parser.add_argument("--report", type=Path)
    parser.add_argument("--dual-count", action="store_true")
    parser.add_argument("--include-nine", action="store_true")
    args = parser.parse_args()
    require(__debug__, "Imported exact engines require assertions enabled")
    require(722000000 <= args.agreements <= 722349000, "marking scope")
    require(
        6 * args.agreements >= N and 10 * (args.agreements - D - 1) >= N,
        "graph conditions",
    )
    rows = []
    with patch.object(ep.hl, "count", base.signed.dp.cached_counter()):
        cases = [
            (
                q,
                10,
                26,
                (
                    141150 + 20 * (1964 - 2 * q),
                    117000,
                    188700,
                    24700,
                    1964 - 2 * q,
                    429000,
                ),
            )
            for q in (1, 2)
        ]
        if args.include_nine:
            cases.append((1, 9, 25, (181706, 119992, 188109, 25321, 2149, 429000)))
        for q, w, d, profile in cases:
            here = []
            for mu in range(2 * d, 2 * d + w + 1):
                row = comparison(q, w, d, mu, profile, args.agreements, args.dual_count)
                rows.append(row)
                here.append(row["margin"])
                print(
                    "graded affine",
                    q,
                    w,
                    d,
                    mu,
                    "rho",
                    row["rho"],
                    "margin",
                    row["margin"],
                    flush=True,
                )
                require(
                    row["surplus"] > 0,
                    ("graded affine failure", q, w, d, mu, row["margin"]),
                )
            print(
                "ALL GRADES",
                q,
                w,
                d,
                "minimum",
                min(here),
                "charge",
                rows[-1]["charge"],
                flush=True,
            )
    if args.report:
        args.report.write_text(
            json.dumps({"agreements": args.agreements, "rows": rows}, indent=2) + "\n"
        )
    print(
        "VERIFIED GRADED AFFINE COMPARISONS",
        len(rows),
        "minimum",
        min(r["margin"] for r in rows),
        flush=True,
    )


if __name__ == "__main__":
    main()
