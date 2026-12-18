#!/usr/bin/env python3
"""Reproduce the four-rate, uniform-prime comparison in the progress report.

The two tables are snapshots of full-prize-review.md and grand-list-experiments.md.
The comparison checks conversions and external reference values. It does not
verify the underlying geometric arguments. Use --json to inspect unrounded data.
"""

from __future__ import annotations

import argparse
import json
import math
import re
import subprocess
from decimal import Decimal, localcontext
from pathlib import Path

N = 1 << 30
START = "34443ea761017949f698d4793aa3745423ee85aa"
END = "26417dee1900e8a6147c92b216705d99e27ec2a5"
# Each pair is an inclusive first-failure bracket. Rate order is 1/2, 1/4, 1/8, 1/16.
# The full field band uses the general ceiling, not the better BLS-only one.
BEFORE = {
    "list": [
        (351391825, 524287967),
        (599660971, 794820609),
        (763069667, 931135489),
        (869444372, 1002438657),
    ],
    "mca": [
        (344548886, 520093677),
        (588098623, 792723457),
        (751506825, 926941185),
        (859957825, 1000341505),
    ],
    "lean_list": [
        (344871287, 524287996),
        (591291302, 794820609),
        (753992956, 931135489),
        (860761349, 1002438657),
    ],
    "lean_mca": [
        (332964310, 520093680),
        (574553031, 792723457),
        (737616471, 926941185),
        (846304255, 1000341505),
    ],
}
AFTER = {
    "list": [
        (351491825, 524287967),
        (599662225, 794820609),
        (763069706, 931135489),
        (869444372, 1002438657),
    ],
    "mca": [
        (346051825, 520093677),
        (588218623, 792723457),
        (752041825, 926941185),
        (860170825, 1000341505),
    ],
    "lean_list": [
        (347782882, 524287996),
        (594662866, 794820609),
        (757021939, 931135489),
        (863267039, 1002438657),
    ],
    "lean_mca": [
        (339297732, 520093677),
        (582159339, 792723457),
        (744433327, 926941185),
        (852074256, 1000341505),
    ],
}
# Hertner v1 Table 14, highest quoted unconditional cards for each test, at 2^20.
# Only the displayed radii are compared. No length transfer is assumed.
SHORTER = {"list": [32092, 54984, 70063, 79939], "mca": [31600, 54300, 69250, 79400]}


def read_snapshot(commit):
    base = Path(__file__).resolve().parent

    def tables(name):
        raw = subprocess.check_output(
            ["git", "show", f"{commit}:docs/research/proximity-gap/{name}.md"], cwd=base, text=True
        )
        return [
            [int(c.strip().replace(",", "")) for c in l.split("|")[2:-1]]
            for l in raw.splitlines()
            if re.match(r"^\| 1/(?:2|4|8|16) \| [\d,]{9,} \|", l)
        ]

    combined = tables("full-prize-review")
    m = [r for r in combined if len(r) == 3][:4]
    formal = [r for r in combined if len(r) == 4][:4]
    written = tables("grand-list-experiments")[:4]
    return {
        "list": [tuple(r[:2]) for r in written],
        "mca": [tuple(r[:2]) for r in m],
        "lean_list": [tuple(r[2:]) for r in formal],
        "lean_mca": [tuple(r[:2]) for r in formal],
    }


def dkt(d):
    """Dao, Kominers & Thaler, firstOrderBranchThreshold. A positive slack is required."""
    with localcontext() as ctx:
        ctx.prec = 80
        rho = Decimal(1) / d
        if rho >= 11 - 3 * Decimal(13).sqrt():
            a = (3 * rho + 2 * (rho * (5 - rho) * (2 - rho)).sqrt()) / (8 - rho)
        else:
            x = (rho / 2).sqrt()
            lo, hi = Decimal(0), Decimal(1)
            for _ in range(220):
                u = (lo + hi) / 2
                if u * u * (u + 3) < x:
                    lo = u
                else:
                    hi = u
            assert hi - lo < Decimal("1e-65")
            a = x * (1 + (lo + hi) / 2)
        radius = 1 - a
        ref = int(radius * N)
        assert Decimal("1e-50") < radius * N - ref < 1 - Decimal("1e-25")

        # Verify the floor with exact integer comparisons as well.
        def above(t):
            # Is t/N strictly above the agreement threshold?
            if d <= 4:
                z = (8 * d - 1) * t - 3 * N
                return z > 0 and d * z * z > 4 * (5 * d - 1) * (2 * d - 1) * N * N
            # Put u=(t/N)*sqrt(2d)-1, so u^2(u+3) = x^3-3x+2, x=u+1.
            assert 2 * d * t * t > N * N
            z = N**3 + 6 * d * t * N**2 - 4 * d * d * t**3
            return z < 0 or 8 * d * N**6 > z * z

        assert above(N - ref) and not above(N - ref - 1)
        return ref, str(radius)


def al_kindi(d):
    """Al Kindi, ePrint 2026/2245. Uniform over all p below 2^256."""
    s = d
    while s < N:
        m = s // d
        if m <= s - 2 and math.comb(s - 1, m + 1) > s * (2**128 - 1):
            assert N % s == 0 and N // s >= 2
            return N - (m + 2) * (N // s) + 1, s
        s *= 2
    raise ArithmeticError("no qualifying quotient")


def results():
    for i, d in enumerate((2, 4, 8, 16)):
        j = N - 1 - math.isqrt(N * (N // d - 1))
        assert (N - j - 1) ** 2 < N * (N // d - 1) < (N - j) ** 2
        first, curve = dkt(d)
        upper, quotient = al_kindi(d)
        for challenge in ("list", "mca"):
            for level in ("written", "lean"):
                key = challenge if level == "written" else "lean_" + challenge
                a, b = AFTER[key][i]
                start_a, start_b = BEFORE[key][i]
                low, high = AFTER["lean_" + challenge][i]
                assert j < first < a <= b <= N and low <= a and b <= high
                safe = a - 1
                # U-L decisions are unresolved. There are U-L+1 possible first failures.
                yield dict(
                    rate=d,
                    challenge=challenge,
                    level=level,
                    johnson=j,
                    dkt=first,
                    dkt_radius=curve,
                    safe=safe,
                    lower=a,
                    upper=b,
                    open_tests=b - a,
                    johnson_gain=safe - j,
                    dkt_gain=safe - first,
                    initial_lower=start_a,
                    initial_upper=start_b,
                    run_gain=a - start_a,
                    run_tightening=start_b - b,
                    shorter=SHORTER[challenge][i],
                    al_kindi=upper if challenge == "list" else None,
                    quotient=quotient if challenge == "list" else None,
                )


class _SingleFlagAction(argparse.Action):
    """Store ``True``, refusing a repeated flag.

    Plain ``store_true`` silently accepts the flag twice, so a
    duplicated flag in a scripted invocation is indistinguishable
    from a single deliberate one. The flag names one switch, so a
    second spelling is ambiguous, not an override.
    """

    def __init__(self, option_strings, dest, default=False, required=False,
                 help=None):
        super().__init__(
            option_strings=option_strings, dest=dest, nargs=0,
            const=True, default=default, required=required, help=help,
        )

    def __call__(self, parser, namespace, values, option_string=None):
        if getattr(namespace, "_seen_single_flags", None) is None:
            namespace._seen_single_flags = set()
        if self.dest in namespace._seen_single_flags:
            parser.error(f"argument {option_string}: may only be given once")
        namespace._seen_single_flags.add(self.dest)
        setattr(namespace, self.dest, True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    arg = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    arg.add_argument("--json", action=_SingleFlagAction)
    arg.add_argument("--check-history", action=_SingleFlagAction, help="Requires both commits locally")
    args = arg.parse_args()
    if args.check_history:
        assert read_snapshot(START) == BEFORE
        assert read_snapshot(END) == AFTER
    rows = list(results())
    if args.json:
        print(json.dumps(dict(start=START, end=END, length=N, rows=rows), indent=2))
    else:
        print(
            "rate test proof last-safe first-failure-upper unknown gain-Johnson gain-DKT gain-run"
        )
        for r in rows:
            print(
                "1/{rate} {challenge} {level} {safe} {upper} {open_tests} {johnson_gain} {dkt_gain} {run_gain}".format(
                    **r
                )
            )
