#!/usr/bin/env python3
"""Reproduce the README gap chart and check the four-rate comparisons.

Run from the repository root with Python 3.12 and a checkout containing
the two snapshots. Pass --write to regenerate the chart.
"""
from __future__ import annotations

import argparse
import math
from pathlib import Path

from probe_prize_comparison import N, dkt, read_snapshot

ROOT = Path(__file__).resolve().parents[2]
CHART = ROOT / "docs/research/proximity-gap/prize-gaps-2026-12-17.svg"
START = "ba61d48da9204a869ffad3d4d20d8e8d58d082c0"
END = "e1f96cbc5c20191913a6166ec8782615544bb047"
RATES = (2, 4, 8, 16)
WIDTHS = [N * (math.sqrt(1 / d) - 1 / d) for d in RATES]


def compare():
    old, new = read_snapshot(START), read_snapshot(END)
    readme = (ROOT / "README.md").read_text()
    for data in (old, new):
        for key in ("mca", "list"):
            assert len(data[key]) == len(data["lean_" + key]) == len(RATES)
            for (l, u), (a, b) in zip(data[key], data["lean_" + key], strict=True):
                assert 0 <= a <= l <= u <= b <= N
    for i, d in enumerate(RATES):
        reference = float(dkt(d)[1])
        line = f"| 1/{d} | {reference:.3%} |"
        raw = f"| 1/{d} |"
        for key in ("mca", "list"):
            l, u = new[key][i]
            safe = (l - 1) / N
            line += f" {safe:.3%} ({safe/reference-1:+.2%}) | {(u-l)/WIDTHS[i]:.2%} |"
            raw += f" {l:,}–{u:,} | {u-l:,} |"
        assert line in readme, line
        assert raw in readme, raw
    widths = {}
    for key in new:
        widths[key] = sum(u - l for l, u in new[key])
        gain = sum(u - l for l, u in old[key]) - widths[key]
        assert f"**{gain:,}**" in readme
        print(f"{key:<10}   narrowed by {gain:>10,}   remaining {widths[key]:,}")
    for key, label in (("mca", "MCA"), ("list", "List decoding")):
        formal = 1 - widths["lean_" + key] / sum(WIDTHS)
        unknown = widths[key] / sum(WIDTHS)
        row = f"| {formal:.2%} | {1-unknown:.2%} | **{unknown:.2%}** |"
        assert row in readme, row
        yield label, formal, unknown, widths[key]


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
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    rendered = chart()
    if args.write:
        CHART.write_text(rendered)
    elif rendered != CHART.read_text():
        raise SystemExit("Chart differs. Review the inputs before using --write.")
