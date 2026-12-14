#!/usr/bin/env python3
"""Check optimal gains within the fixed adjacent-anchor dictionary.

See docs/research/proximity-gap/adjacent-anchor-limits.md. The graph pass
uses two workers and assigns fractional weights to entire support orbits.
"""
# SPDX-License-Identifier: MIT OR Apache-2.0

from argparse import ArgumentParser
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

if __package__:
    from .probe_adjacent_anchors import CASES, controls, write_pool
else:
    from probe_adjacent_anchors import CASES, controls, write_pool


def main():
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise SystemExit("Use Python without -O for the certificate checks.")
    controls("first")
    controls("second")
    _, _, _, cutoff, sizes, _, _, _, _, _, _ = CASES["second"]
    with TemporaryDirectory(prefix="adjacent-capacity-") as directory:
        prefix = Path(directory)
        verifier = prefix / "capacity"
        run(["c++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror", "-pthread",
             str(Path(__file__).with_suffix(".cpp")), "-o", str(verifier)], check=True)
        for anchor in (0, 1):
            write_pool(prefix / f"pool{anchor}.dat", anchor, cutoff, sizes)
        run([str(verifier), str(prefix / "pool")], check=True)


if __name__ == "__main__":
    main()
