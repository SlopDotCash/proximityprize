#!/usr/bin/env python3
"""Reproduce the README gap chart and check the four-rate comparisons.

Run from the repository root with Python 3.12 and a checkout containing
the two snapshots. Pass --write to regenerate the chart, or --compare REV
to report a local revision without writing files.
"""
from __future__ import annotations

import argparse
import math
import subprocess
from pathlib import Path

from probe_prize_comparison import N, dkt, read_snapshot

ROOT = Path(__file__).resolve().parents[2]
CHART = ROOT / "docs/research/proximity-gap/prize-gaps-2026-12-17.svg"
START = "ba61d48da9204a869ffad3d4d20d8e8d58d082c0"
END = "8b0cc0c63e507a4e3975d74260d3500c55faced9"
RATES = (2, 4, 8, 16)
WIDTHS = [N * (math.sqrt(1 / d) - 1 / d) for d in RATES]


def compare(revision=None):
    if revision is None:
        start, end = START, END
        readme = (ROOT / "README.md").read_text()
    else:
        start = END
        end = subprocess.check_output(
            ["git", "rev-parse", "--verify", "--end-of-options", f"{revision}^{{commit}}"],
            cwd=ROOT, text=True,
        ).strip()
        readme = None
        print(f"README snapshot {start}  compared with  {end}")
        print("Rate | First-order reference | MCA safe (gain) | MCA open | List safe (gain) | List open")

    def check(text):
        if readme is None:
            print(text)
        elif " ".join(text.split()) not in " ".join(readme.split()):
            raise ValueError(f"Missing README figure or row: {text}")

    old, new = read_snapshot(start), read_snapshot(end)
    for data in (old, new):
        for key in ("mca", "list"):
            if len(data[key]) != len(RATES) or len(data["lean_" + key]) != len(RATES):
                raise ValueError(f"Expected four {key} rows in each ledger")
            for (lower, upper), (a, b) in zip(data[key], data["lean_" + key], strict=True):
                if not 0 < a <= lower <= upper <= b <= N:
                    raise ValueError(f"Unexpected {key} intervals: {(lower, upper)} and {(a, b)}")
    intervals = []
    for i, d in enumerate(RATES):
        reference = float(dkt(d)[1])
        line = f"| 1/{d} | {reference:.3%} |"
        raw = f"| 1/{d} |"
        for key in ("mca", "list"):
            lower, upper = new[key][i]
            safe = (lower - 1) / N
            line += f" {safe:.3%} ({safe/reference-1:+.2%}) | {(upper-lower)/WIDTHS[i]:.2%} |"
            raw += f" {lower:,}–{upper:,} | {upper-lower:,} |"
        check(line)
        intervals.append(raw)
    if readme is None:
        print("Rate | MCA first failure | Undecided | List first failure | Undecided")
    for raw in intervals:
        check(raw)
    # Check the surrounding prose as well as the rate rows. A new
    # snapshot can change the half-rate gain without changing two-decimal totals.
    for key, name in (("mca", "MCA"), ("list", "lists")):
        extra = [
            lower - 1 - N * float(dkt(rate)[1])
            for rate, (lower, _) in zip(RATES, new[key], strict=True)
        ]
        unit = "percentage points" if key == "mca" else "points"
        where = "percentage points " if key == "mca" else ""
        if readme is not None:
            check(f"**{100 * extra[0] / N:.3f} {unit} for {name}**")
            check(f"**{100 * sum(extra) / sum(WIDTHS):.2f} {where}for {name}**")
            check(f"**{new[key][0][1] - new[key][0][0]:,}**")
    widths = {}
    for key in new:
        widths[key] = sum(upper - lower for lower, upper in new[key])
        gain = sum(upper - lower for lower, upper in old[key]) - widths[key]
        if readme is not None:
            check(f"**{gain:,}**")
        direction = "narrowed" if gain >= 0 else "widened"
        print(f"{key:<10}   {direction} by {abs(gain):>10,}   remaining {widths[key]:,}")
    summary = []
    for key, label in (("mca", "MCA"), ("list", "List decoding")):
        formal = 1 - widths["lean_" + key] / sum(WIDTHS)
        unknown = widths[key] / sum(WIDTHS)
        row = f"| {formal:.2%} | {1-unknown:.2%} | **{unknown:.2%}** |"
        if readme is None:
            print(f"{label}: {formal:.2%} closed in Lean, {1-unknown:.2%} written, {unknown:.2%} open")
        else:
            check(row)
        summary.append((label, formal, unknown, widths[key]))
    return summary


def chart():
    items = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="362" '
        'viewBox="0 0 1000 362" role="img" aria-labelledby="title desc">',
        '<title id="title">How much of the Johnson-to-capacity interval is open?</title>',
        '<desc id="desc">The chart compares four rates by total interval width. '
        'The middle segment is additional progress in written proofs.</desc>',
        '<rect width="1000" height="362" rx="16" fill="#f5f7fa"/>',
        '<g font-family="Arial, Helvetica, sans-serif" fill="#142e42">',
    ]

    def label(x, y, text, size=18, attrs=""):
        items.append(f'<text x="{x}" y="{y}" font-size="{size}" {attrs}>{text}</text>')

    def rect(x, y, w, h, color):
        items.append(f'<rect x="{x:.2f}" y="{y}" width="{w:.2f}" height="{h}" fill="{color}"/>')

    bold = 'font-weight="bold"'
    right = 'text-anchor="end"'
    teal, blue, gray = "#006861", "#4e83c7", "#dce4ed"
    label(32, 42, "How much of the interval is still open?", 28, bold)
    label(968, 40, "17 December 2026", 17, right)
    for x, c, name in [(32, teal, "Closed in Lean"), (257, blue, "Additional written bounds"),
                       (599, gray, "Open after written bounds")]:
        rect(x, 66, 19, 19, c)
        label(x + 28, 82, name)
    for i, (name, formal, unknown, count) in enumerate(compare()):
        y = 134 + 106 * i
        label(32, y, name, 22, bold)
        label(968, y, f"{count:,} unresolved tests", 19, right)
        x = 32
        for fraction, color in [(formal, teal), (1 - formal - unknown, blue), (unknown, gray)]:
            rect(x, y + 13, 936 * fraction, 46, color)
            x += 936 * fraction
        label(48, y + 44, f"{formal:.2%}", 21, bold + ' fill="white"')
        label(951, y + 44, f"{unknown:.2%} open", 21, bold + " " + right)
    label(32, 337, "Four rates combined, weighted by the width from the Johnson radius to capacity.", 18)
    return "\n".join(items + ["</g>", "</svg>", ""])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="regenerate the pinned SVG")
    mode.add_argument("--compare", metavar="REV", help="compare a local Git revision to the README")
    args = parser.parse_args()
    if args.compare is not None:
        try:
            compare(args.compare)
        except (subprocess.CalledProcessError, ValueError) as error:
            parser.error(f"Cannot compare {args.compare!r}. {error}")
        raise SystemExit(0)
    rendered = chart()
    if args.write:
        CHART.write_text(rendered)
    elif rendered != CHART.read_text():
        raise SystemExit("Chart differs. Review the inputs before using --write.")
