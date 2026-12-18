#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Replay the p30R3 tile checks from nineteen KoalaBear lower submissions.

Source: https://github.com/proximity-prize/proximity-prize, commits in HEADS,
under ProximityPrize/SubmissionLower. Jet4_Subcase2bAncillaryDefsD.lean
defines the checks, groups and coverage. The arithmetic below independently
evaluates the relevant definitions in Jet4_Subcase2bBoxUb, Jet4_Case2C,
Jet4_Subcase2bBudgets and Jet4_Subcase2bAncillaryDefs.

Only Git blobs at pinned commits are read. A zero exit means the observed
tile outcomes match the historical results, including the #768 failures.
This checks arithmetic only. It does not build Lean or validate a prize score.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import lean_lexer  # noqa: E402

HEADS = {
    768: "68a9cdeb72795002b39968f0247c51170da4edac",
    769: "5076f4f44b0f2b5243ec4e39eeef26d7ead61bd3",
    770: "92c55a617d91c0de13f02a846e6afde960d4424b",
    771: "b48309039f9a82bd831516711f89ed1b9c1472b6",
    773: "283b2722b75230a1ecc9f828eeaa9b667171170b",
    775: "c109298498a435096982e80ea3a7ec3e61ae45d6",
    776: "6436eca2343b0ef947e2c96f313ab9cfc086a8d7",
    777: "2507c0a1a58bb4991860ab61d94fd3c1ff9f880e",
    778: "f8d1d8fc337763cacb742b567d6cbec2592fdf39",
    780: "3df71e1ae8bd08a9fa1e9b6dc2c2daeab3e1cb82",
    782: "95f5f4c28ff9f39b70ef3b2b9ec205225feae561",
    784: "aa139af1f6192630a004d5fe1846c6067a280aaa",
    785: "f95db2af0fcf578804f7e74a5f13be7367b7a988",
    787: "e3cdf02171fe2d11c6ef3fce5801bd989d929b80",
    789: "3d68bc716863ee57aab70f2840f801093ef4208e",
    791: "768a429e9031ae9c453c3316879c011e3bfe7e29",
    792: "b8ecdb5a186f0170265b73f3775e641465032e87",
    795: "823a8228eb17f62c17f22baa05b6323a282a0ef2",
    796: "3a002a1df96490e5f5429b11f9f104dddb0e3a29",
}
Cap = tuple[int, int, int]
Tile = tuple[int, ...]
BvpWeights = tuple[int, int]
INITIAL_WEIGHTS = (82482, 46221)
FULL_CAP = (32160, 13920, 0)
SMALL_CAP = (308, 129, 0)


def read_source(repo: Path, pr: int, stem: str) -> str:
    """Read a pinned blob without checking out or running submission code."""
    path = f"ProximityPrize/SubmissionLower/Jet4_{stem}.lean"
    spec = f"{HEADS[pr]}:{path}"
    result = subprocess.run(
        [
            "git",
            "--no-replace-objects",
            "-C",
            str(repo.resolve()),
            "cat-file",
            "blob",
            spec,
        ],
        check=False,
        capture_output=True,
        encoding="utf-8",
        env={**os.environ, "GIT_NO_LAZY_FETCH": "1"},
    )
    if result.returncode:
        raise ValueError(
            f"Cannot read #{pr} {spec} from {repo}. Check the local Git objects."
        )
    return result.stdout


def _live(text: str) -> str:
    live, exhausted = lean_lexer.live_text(text)
    if exhausted:
        raise ValueError("Cannot lex pinned source unambiguously")
    return live


def definition(text: str, name: str) -> str:
    """Extract a single unindented definition in the pinned sources."""
    pattern = rf"^(?:def|abbrev) {re.escape(name)}\b[^\n]*?(?:\s*:=|(?=\n +\|))([^\n]*(?:\n +[^\n]*)*)"
    match = re.search(pattern, _live(text), re.MULTILINE)
    if not match:
        raise ValueError(f"Missing definition {name}")
    return match[1].strip()


def parse_table(text: str, kind: str) -> tuple[list[Tile], int]:
    """The Np table uses only its m=1 branch. Ng has no layer condition."""
    text = _live(text)
    name = f"p30R3{kind}Tiles"
    table = re.search(
        rf"^def {name} : List \w+ := \[\n(.*?)^\]", text, re.MULTILINE | re.DOTALL
    )
    split = kind == "Ng" and definition(text, name) == f"{name}_part0"
    if split:
        table = re.search(
            rf"^private def {name}_part0 : List Pr0Tile := \[\n([^\]]+)\]$",
            text,
            re.MULTILINE,
        )
    if not table:
        raise ValueError(f"Missing table {name}")
    rows = []
    for line in table[1].splitlines():
        match = re.fullmatch(r"\s*⟨([0-9, ]+)⟩,?", line)
        if not match:
            raise ValueError(f"Malformed tile in {name}")
        row = tuple(map(int, match[1].split(",")))
        if kind == "Np":
            if len(row) != 8 or row[6] != 1 or not 23 < row[7] <= 500:
                raise ValueError(f"Unsupported tile branch in {name}")
        elif kind != "Ng" or len(row) != 6:
            raise ValueError(f"Unsupported tile format in {name}")
        if any(not 0 < lo <= hi for lo, hi in zip(row[:6:2], row[1:6:2])):
            raise ValueError(f"Invalid tile bounds in {name}")
        rows.append(row)
    if len(rows) != (17 if kind == "Np" else 3 if split else 2):
        raise ValueError(f"Wrong tile count in {name}")

    check = definition(text, f"checkP30R3{kind}Tile")
    first = f"{FULL_CAP} T.l1" if kind == "Np" else f"{SMALL_CAP} 1"
    formula = f"g230BvpOutCost T.b1 T.j1 T.t1 {first} {FULL_CAP} 2 {FULL_CAP} 2"
    factor = re.search(re.escape(formula) + r" ≤ (\d+) \* w0", check)
    if not factor or "let w0 := T.b0 + 7 * T.j0" not in check:
        raise ValueError(f"Unknown price formula for {name}")
    return rows, int(factor[1])


def power_sums(n: int) -> tuple[int, int, int, int]:
    """Sums of the zeroth through third powers from 0 to n inclusive."""
    if n < 0:
        return (0, 0, 0, 0)
    triangular = n * (n + 1) // 2
    return n + 1, triangular, triangular * (2 * n + 1) // 3, triangular**2


def box_bound(B: int, J: int, T: int) -> int:
    """Evaluate box4Ub in constant time with truncated natural subtraction."""
    top = min(T, B, J // 3)
    split = (max(J - B, 0) + 1) // 2
    first = 0
    if split:
        first = comb(B + 4, 4) - comb(B - min(top, split - 1) + 3, 4)
    if split > top:
        return first
    d, k = 2 * B - J + 2, J + 2
    # The second region sums (d+x)*(k-3*x)^2 before dividing by eight.
    coefficients = (d * k * k, k * k - 6 * d * k, 9 * d - 6 * k, 9)
    numerator = sum(
        c * (upper - lower)
        for c, upper, lower in zip(coefficients, power_sums(top), power_sums(split - 1))
    )
    return first + max((numerator + 7) // 8, 0)


@cache
def layer_tail(b: int, j: int, t: int, symbols: int) -> int:
    """For M=1, rReq(k)=k+L. Each positive layer contributes once."""
    B, J, T = 32160, 13920, 4320
    last = min(B // b, J // j, T // t)
    return sum(
        min(symbols, box_bound(B - k * b, J - k * j, T - k * t))
        for k in range(1, last + 1)
    )


def volume(b: int, j: int, h: int) -> int:
    """The signed numerator bjhVolNumZ, scaled by 13824."""
    u = j - 4 * h
    return (24 * b - 6 * j) * (j**4 - u**4) - 4 * (j**5 - u**5)


@cache
def mixed_volume(*caps: Cap) -> int:
    """Use the full inclusion-exclusion formula, even for optimized snapshots."""
    if len(caps) != 5:
        raise ValueError("The mixed volume requires five caps")
    # The empty subset has volume zero. Repeated caps still have distinct indices.
    signed_sum = sum(
        (-1) ** (5 - size) * volume(*(sum(axis) for axis in zip(*block)))
        for size in range(1, 6)
        for block in combinations(caps, size)
    )
    return max(signed_sum, 0)


def lift_scale(text: str) -> int:
    """Read the main and both singular lifts, rejecting a mismatched scale."""
    text = _live(text)
    scales = []
    for name in ("g230BvpOutCost", "pureSingCostGen"):
        block = re.search(rf"^def {name}\b.*?(?=^\S|\Z)", text, re.MULTILINE | re.DOTALL)
        if not block:
            raise ValueError(f"Missing {name}")
        values = re.findall(r"bjhLiftedCap ⟨[^⟩\n]+⟩ (\d+)\b", block[0])
        if len(values) != (1 if name == "g230BvpOutCost" else 2):
            raise ValueError(f"Unexpected lifts in {name}")
        scales.extend(map(int, values))
    if len(set(scales)) != 1 or scales[0] <= 0:
        raise ValueError("Inconsistent lift scale")
    return scales[0]


def lift(b: int, j: int, t: int, k: int) -> Cap:
    """The bjhLiftedCap specialization used by all five BVP formulas."""
    J = 4 + k * max(0, j - 2)
    return max(1 + k * max(0, b - 1), J), J, min(1 + k, (2 + k * t) // 2, J // 4)


def ceil_div(a: int, d: int) -> int:
    return (a + d - 1) // d


def bvp_weights(text: str) -> BvpWeights:
    """Check the complete expression, including the repeated denominator weight."""
    body = " ".join(definition(text, "bvpTerm").split())
    match = re.fullmatch(
        r"cdivNat \(([1-9]\d*) \* bjhMixFast c0 c1 c2 c3 c4 \+ "
        r"([1-9]\d*) \* bjhMixFast c0 c1 c2 c3 \(4, 4, 1\)\) \(13824 \* w \* \2\)",
        body,
    )
    if not match:
        raise ValueError("Unsupported bvpTerm expression")
    return int(match[1]), int(match[2])


def bvp_term(caps: tuple[Cap, ...], last: Cap, weight: int, rates: BvpWeights) -> int:
    """Round the combined numerator once, following bvpTerm."""
    base, scale = rates
    numerator = base * mixed_volume(*caps, last) + scale * mixed_volume(
        *caps, (4, 4, 1)
    )
    return ceil_div(numerator, 13824 * weight * scale)


def tile_cost(b: int, j: int, t: int, length: int, rates: BvpWeights, k: int) -> int:
    """g230BvpOutCost with output and singular lengths both fixed at two."""
    pb = max(b, j)
    bf, jf = max(pb, j + 1, 5), max(j, 4)
    c0 = (bf, jf, 0)
    c1 = SMALL_CAP if length == 1 else FULL_CAP
    c2 = (max(bf, jf + 1), jf + 1, 1)
    # Ng has length one. In Np, c1 equals the output cap.
    main_weight = 2 if length == 1 else length - 1
    main = bvp_term((c0, c1, c2, FULL_CAP), lift(pb, j, t, k), main_weight, rates)
    if length >= 2:
        main += ceil_div(mixed_volume(c0, c1, c2, c1, c1), 13824 * max(1, length - 2))
    main += ceil_div(mixed_volume(c0, c1, c2, FULL_CAP, FULL_CAP), 13824 * length)

    # pureSingCostGen with multW = 1 and l_cut = 2.
    sep = (max(pb - 1, j - 3, 4), max(j - 3, 4), 0)
    singular = (c0, sep, (max(bf, jf + 2), jf + 2, 1), FULL_CAP)
    left = lift(sep[0], sep[1], t - 1, k) if t >= 2 else (4, 4, 1)
    right = lift(max(pb, j + 1), j + 1, 1, k)
    merged = tuple(map(max, zip(left, right)))
    return (
        main
        + bvp_term(singular, merged, 2, rates)
        + ceil_div(mixed_volume(*singular, c0), 13824 * 2)
        + ceil_div(mixed_volume(*singular, FULL_CAP), 13824)
    )


def check_tile(
    row: Tile, need: int, symbols: int, multiplier: int, rates: BvpWeights = INITIAL_WEIGHTS,
    k: int = 133437,
) -> dict:
    """The layer inequality is strict. Equality is allowed in the cost test."""
    b, B, j, J, t, T = row[:6]
    length = row[7] if len(row) == 8 else 1
    lhs = None
    if length > 1:
        lhs = (length - 1) * symbols + layer_tail(b, j, t, symbols)
    payment = tile_cost(B, J, T, length, rates, k)
    limit = (b + 7 * j) * multiplier
    return {
        "tile": row,
        "layer_lhs": lhs,
        "layer_margin": None if lhs is None else need - lhs,
        "layer_ok": lhs is None or lhs < need,
        "cost": payment,
        "cost_margin": limit - payment,
        "cost_ok": payment <= limit,
    }


def required_shapes(max_b: list[int], persistent: dict[int, int]) -> list[Cap]:
    """Enumerate nonpersistent shapes from the cover and isPers24BShape2b."""
    return [
        (b, j, t)
        for j in range(3, len(max_b))
        for t in range(1, j // 3 + 1)
        for b in range(max(1, (j - t + 1) // 2), max_b[j] + 1)
        if not (t <= 3 and j <= 10 and b <= persistent[j])
    ]


def persistent_thresholds(body: str) -> dict[int, int]:
    body = re.sub(r"--[^\n]*", "", body)
    thresholds: dict[int, int] = {}
    wildcard = False
    pos = 0
    for match in re.finditer(r"\|\s*(\d+|_)\s*=>\s*(\d+)", body):
        if body[pos:match.start()].strip() or wildcard:
            raise ValueError("Unsupported persistent shape thresholds")
        if match[1] == "_":
            wildcard = True
        else:
            key = int(match[1])
            if key in thresholds:
                raise ValueError("Unsupported persistent shape thresholds")
            thresholds[key] = int(match[2])
        pos = match.end()
    if body[pos:].strip() or not thresholds:
        raise ValueError("Unsupported persistent shape thresholds")
    return thresholds


def replay(repo: Path, pr: int) -> dict:
    source = read_source(repo, pr, "Subcase2bAncillaryDefsD")
    primary = read_source(repo, pr, "PrimaryRow4_24000_6976")
    symbols = int(
        definition(read_source(repo, pr, "PrimaryRow4_24000"), "symCount24000")
    )
    need = int(definition(primary, "layerNeed24000_6976"))
    rates = bvp_weights(read_source(repo, pr, "Subcase2bBudgets"))
    k = lift_scale(read_source(repo, pr, "Subcase2bAncillaryDefs"))
    kind = "Ng" if pr == 770 or pr >= 775 else "Np"
    rows, multiplier = parse_table(source, kind)
    persistent = definition(
        read_source(repo, pr, "Subcase2bPers24BDefs"), "maxPersistentB24B"
    )
    thresholds = persistent_thresholds(persistent)
    max_b = json.loads(definition(source, "p8k30MaxBList"))
    wide = pr in (787, 789, 795)
    if len(max_b) != (15 if wide else 14) or set(thresholds) != set(range(3, 11)):
        raise ValueError(f"Unexpected shape bounds for #{pr}")
    shapes = required_shapes(max_b, thresholds)
    uncovered = [
        (b, j, t)
        for b, j, t in shapes
        if not any(
            lo <= b <= hi and jl <= j <= jh and tl <= t <= th
            for lo, hi, jl, jh, tl, th, *_ in rows
        )
    ]
    checks = [check_tile(row, need, symbols, multiplier, rates, k) for row in rows]
    layer_failures = [i for i, c in enumerate(checks) if not c["layer_ok"]]
    cost_failures = [i for i, c in enumerate(checks) if not c["cost_ok"]]
    groups = [
        all(c["layer_ok"] and c["cost_ok"] for c in checks[i : i + 6])
        for i in range(0, len(checks), 6)
    ]
    expected_failures = list(range(17)) if pr == 768 else []
    return {
        "pr": pr,
        "head": HEADS[pr],
        "table": f"p30R3{kind}Tiles",
        "layer_need": need,
        "symbols": symbols,
        "multiplier": multiplier,
        "bvp_weights": rates,
        "lift_scale": k,
        "groups": groups,
        "layer_failures": layer_failures,
        "cost_failures": cost_failures,
        "shape_count": len(shapes),
        "uncovered": uncovered,
        "tiles": checks,
        "passed": all(groups) and not uncovered,
        "matches_expected": (
            len(shapes) == (318 if wide else 232)
            and not uncovered
            and not cost_failures
            and layer_failures == expected_failures
        ),
    }



class _SingleValueAction(argparse.Action):
    """Store one value, refusing a repeated scalar option.

    Plain ``store`` is last-wins, so a repeated scalar option silently
    re-aims the run at the second value and drops the first. Each such
    option names one value, so a second spelling is ambiguous, not an
    override.
    """

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(namespace, "_seen_single_options", None)
        if seen is None:
            seen = set()
            namespace._seen_single_options = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, values)



class _SingleFlagAction(argparse.Action):
    """Store ``True``, refusing a repeated flag.

    Plain ``store_true`` silently accepts a duplicated flag, so a
    duplicated flag in a scripted invocation is indistinguishable from
    a single deliberate one. The flag names one switch, so a second
    spelling is ambiguous, not an override.
    """

    def __init__(self, option_strings, dest, default=False, required=False,
                 help=None):
        super().__init__(
            option_strings=option_strings, dest=dest, nargs=0,
            const=True, default=default, required=required, help=help,
        )

    def __call__(self, parser, namespace, values, option_string=None):
        seen = getattr(namespace, "_seen_single_flags", None)
        if seen is None:
            seen = set()
            namespace._seen_single_flags = seen
        if self.dest in seen:
            parser.error(f"argument {option_string}: may only be given once")
        seen.add(self.dest)
        setattr(namespace, self.dest, True)

def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "repo",
        type=Path,
        help="Local proximity-prize Git repository with the pinned objects",
    )
    parser.add_argument(
        "--pr", action=_SingleValueAction, type=int, choices=sorted(HEADS), help="Replay just this submission"
    )
    parser.add_argument(
        "--json", action=_SingleFlagAction, help="Print per-tile arithmetic as JSON"
    )
    args = parser.parse_args(argv)
    try:
        reports = [replay(args.repo, i) for i in ([args.pr] if args.pr else HEADS)]
    except (ValueError, OSError) as error:
        print(f"Tile replay failed: {error}", file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps(reports, indent=2))
    else:
        for r in reports:
            status = "PASS" if r["passed"] else "FAIL"
            expectation = "expected" if r["matches_expected"] else "unexpected"
            print(
                f"#{r['pr']} {r['table']} {status} ({expectation})  "
                f"layer failures {len(r['layer_failures'])}/{len(r['tiles'])}  "
                f"price failures {len(r['cost_failures'])}/{len(r['tiles'])}  "
                f"uncovered {len(r['uncovered'])}/{r['shape_count']}"
            )
    return 0 if all(r["matches_expected"] for r in reports) else 1


if __name__ == "__main__":
    raise SystemExit(main())
