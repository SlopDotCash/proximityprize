"""Bound the two-fibre allocation, including arbitrary split demands.

The C++17 helper accelerates only the opposite-sign root join. No third
party packages, generated inputs or cached histograms are required.
"""

import argparse
import struct
import subprocess
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from named_pole_transport import tables, direct

PHASES = (0, 2, 4, 8, 16, 32, 64)
LIMIT = 130000
H = 2**23


def opposite():
    """Stream both five-level subtrees from the existing full-phase counter."""
    source = Path(__file__).with_name("two_fibre_join.cpp")
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "join"
        subprocess.run(
            ["c++", "-std=c++17", "-O3", str(source), "-o", str(exe)], check=True
        )
        path = Path(tmp) / "tables"
        with path.open("wb") as stream:
            # All fifteen internal nodes can cost at most two each.
            for _, _, tab, m in tables(6, 3, 68, 30):
                stream.write(struct.pack("=II", m, len(tab)))
                stream.write(
                    b"".join(struct.pack("=6BI", *key, n) for key, n in tab.items())
                )
        hist = defaultdict(Counter)
        with path.open("rb") as stream:
            out = subprocess.run(
                [str(exe)], stdin=stream, capture_output=True, text=True, check=True
            )
        for line in out.stdout.splitlines():
            phase, mass, copies = map(int, line.split())
            assert phase in PHASES and mass >= LIMIT and copies > 0
            hist[phase][mass] += copies
        assert set(hist) == set(PHASES)
        return hist


def pole_tables():
    a = {((0, 0, 0, 1),): Counter({0: 1})}
    for level in range(1, 6):
        b = defaultdict(Counter)
        for (l, f), (r, g) in product(a.items(), repeat=2):
            out = [Counter() for _ in range(3)]
            for u, v, s, n in l:
                for x, y, t, m in r:
                    if u == x and v == y and t + s <= 68:
                        for i, j in ((1, 0), (0, 1), (1, 1), (0, 0)):
                            if (
                                u + i <= 3
                                and v + j <= 3
                                and s + t + i + j <= 68
                                and min(u + i, v + j) + 6 - level >= 2
                            ):
                                out[1 + i - j][u + i, v + j, t + s + i + j] += n * m
            for di, z in enumerate(out, -1):
                if z:
                    cnt = b[tuple(sorted((*k, n) for k, n in z.items()))]
                    for x, h in f.items():
                        for y, j in g.items():
                            w = (
                                0
                                if level == 1
                                else 64
                                if level % 2
                                else 2 ** (level - 1)
                            )
                            cnt[(di * w - x + ((1 << (8 - level)) - 1) * y) % 128] += (
                                h * j
                            )
        a = b
        assert (
            sum(sum(q.values()) for q in b.values())
            == (3, 9, 57, 2197, 3150371)[level - 1]
        )
    return sorted(
        ((sum(row[-1] ** 2 for row in t), t, q) for t, q in a.items()), reverse=True
    )


def pole(limit=LIMIT):
    """Join the differentiated classes, with and without the exponent 64."""
    children = pole_tables()
    hist = defaultdict(Counter)
    for d, l, f in children:
        for e, r, g in children:
            if d * e < limit**2:
                break
            R = {(x, y, t): m for x, y, t, m in r}
            z = Counter()
            # use=1 spends one of the three hits on every path at exponent 64.
            for u, v, s, n in l:
                for use in (0, 1):
                    a, b = 3 - u - use, 3 - v - use
                    if 0 <= a <= 1 and 0 <= b <= 1:
                        z[a - b, use] += n * R.get((u, v, 68 - use - s - a - b), 0)
            for (diff, use), mass in z.items():
                if mass >= limit:
                    for x, h in f.items():
                        for y, j in g.items():
                            hist[(32 * diff + 64 * use - x + 3 * y) % 128][mass] += (
                                h * j
                            )
    return hist


def report(opp, deriv):
    assert deriv[8][248937] == 16 and deriv[64][299786] == 16
    for phase in PHASES:
        combined = sorted((opp[phase] + deriv[phase]).elements(), reverse=True)
        print("phase", phase)
        for budget, gain in ((2**30, 2294), (2**31, 820)):
            take = (H + 1) // (gain + 1)
            assert len(combined) >= take and combined[take - 1] >= LIMIT
            upper = sum(combined[:take])
            print(
                "budget",
                budget,
                "labels",
                take,
                "upper",
                upper,
                "margin",
                budget - upper,
            )
            assert upper <= budget


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    if not __debug__:
        raise RuntimeError("Enable assertions")
    direct()
    report(opposite(), pole())
