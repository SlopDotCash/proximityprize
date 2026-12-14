"""Deterministic full-tail plane bounds; no saved ranks are trusted.

This module imports the existing filtered-incidence substrate. The stride selects
blocks for an additional *proved bound*, never a statistical estimate. Other
blocks retain the adaptive bound, and competing savings are combined by maximum.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: full_planes.py")


import os
import subprocess
from contextlib import contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import filtered_incidence as fi
else:
    import filtered_incidence as fi


@contextmanager
def compile_counter(work_dir=None):
    if not __debug__:
        raise RuntimeError(
            "Run without python -O: certificate assertions are required."
        )
    with TemporaryDirectory(prefix="full-planes-", dir=work_dir) as tmp:
        exe = Path(tmp) / "counter"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-O3",
                "-std=c++17",
                str(Path(__file__).with_suffix(".cpp")),
                "-o",
                str(exe),
            ],
            check=True,
        )
        yield exe


def savings(exe, m, W, c, rows, stride):
    if not isinstance(stride, int) or stride <= 0:
        raise ValueError("stride must be a positive integer")
    rows = list(rows)
    data = f"{m} {W} {c}\n" + "".join(f"{t} {a} {b}\n" for t, a, b in rows)
    output = subprocess.check_output([str(exe), str(stride)], input=data, text=True)
    records = [tuple(map(int, line.split())) for line in output.splitlines()]
    if len(records) != len(rows) or any(len(r) != 4 or min(r) < 0 for r in records):
        raise RuntimeError("Malformed counter output")
    for (_, a, b), (_, _, selected, improved) in zip(rows, records):
        assert 0 <= improved <= selected <= max(0, b - a)
    return records


class FullPlaneBoard(fi.ap.PlaneBoard):
    def recompute(self, exe, stride=32):
        self.rows = []
        fi.ap.Slab.make(self)
        rectangle = self.r
        records = savings(exe, self.m, self.W, self.c, self.rows, stride)
        old, extra, selected, improved = (
            map(sum, zip(*records)) if records else (0, 0, 0, 0)
        )
        self.r -= old + extra
        assert self.r >= 0
        self.audit = {
            "m": self.m,
            "W": self.W,
            "v": self.v,
            "c": self.c,
            "stride": stride,
            "rectangle_rank": rectangle,
            "adaptive_saving": old,
            "extra_saving": extra,
            "rank_bound": self.r,
            "selected": selected,
            "improved": improved,
            "row_blocks": sum(max(0, b - a) for _, a, b in self.rows),
            "jet_count": self.z,
            "degree_moment": self.moment,
        }
        return self
