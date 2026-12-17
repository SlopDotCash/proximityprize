"""Joint half-rate LIST certificate at 722,278,000 agreements.

Run as a module from the repository root with assertions enabled.
See graded-source-half.md for the mathematical argument.
"""

import argparse
import json
from multiprocessing import get_context
from pathlib import Path
from unittest.mock import patch

from . import degree25_weighted as weighted
from . import graded_source_low as low
from . import switching_contact as sc
from .graded_source_half import A, N, check, initial

old_schedule = weighted.schedule
REPLACEMENTS = {
    (1, 87): (579060, 979569, 116644, 907876, 3448417, 68),
    (1, 88): (579933, 981212, 116827, 909201, 3437412, 47),
    (2, 86): (580471, 980494, 111996, 908404, 3435336, 75),
    (2, 87): (580471, 980494, 111996, 908404, 3435336, 60),
    (2, 88): (580471, 980494, 111996, 908404, 3435336, 48),
    (2, 89): (580471, 980494, 111996, 908404, 3435336, 75),
}


def schedule(q, mu):
    if (q, mu) not in REPLACEMENTS:
        return old_schedule(q, mu)
    W, V, c, b, h, j = REPLACEMENTS[q, mu]
    tilts = ((3, 2, h),)
    Z = weighted.a.moments(W, V, c, tilts, 101)[0]
    Y = weighted.a.moments(W - 11, V - 25, c - q, ((3, 2, h - mu),), 101)[0]
    rho = Y // (Z - Y) - j
    return W, V, c, b, rho, tilts


def worker(piece):
    sc.HITS = A
    if piece == "initial":
        return initial()
    if piece == "low":
        return low.run()
    if piece == 25:
        with patch.object(weighted, "schedule", schedule):
            return sc.degree25()
    return sc.part(piece)


def main():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument("--jobs", type=int, choices=range(1, 9), default=3)
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    check(__debug__, "inherited checks require assertions enabled")
    sc.histogram.controls()
    pieces = sc.base.PIECES
    with get_context("spawn").Pool(args.jobs, maxtasksperchild=1) as pool:
        records = pool.map(worker, pieces, chunksize=1)
    result = sc.base.combine(dict(zip(pieces, records, strict=True)), A, N - A + 1)
    if args.report:
        args.report.write_text(
            json.dumps(result, indent=2, default=sc.cone.json_default) + "\n"
        )


if __name__ == "__main__":
    main()
