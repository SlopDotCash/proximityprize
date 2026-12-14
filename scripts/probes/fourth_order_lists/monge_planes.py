"""Recompute eight rank bounds and four GRAND certificates from board parameters.

Run with Python 3 and a C++17 compiler. The positive bands use exact tail counts.
See docs/research/proximity-gap/monge-planes.md for the rank and list arguments.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: monge_planes.py")


import json
import os
import subprocess
from contextlib import contextmanager
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import coupled_incidence as ci
    from . import telescoping_quotient as tq
else:
    import coupled_incidence as ci
    import telescoping_quotient as tq


@contextmanager
def compile_counter():
    if not __debug__:
        raise RuntimeError("Certificate checks require assertions")
    with TemporaryDirectory(prefix="monge-planes-") as tmp:
        exe = Path(tmp) / "counter"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                str(Path(__file__).with_suffix(".cpp")),
                "-o",
                str(exe),
            ],
            check=True,
        )
        yield exe


def base_layers(board):
    """Sum C_c(t,min(M,W+1))-C_c(t,y) on all y with t-m<y<=W."""
    m, W, v, c = board.m, board.W, board.v, board.c

    def uncapped(t, h, table):
        if t < 0 or h <= 0:
            return 0
        return sum(s * table[h - i - j * t] for i, s, j in tq.shifts if i + j * t < h)

    for t in range(min(v + 1, m + W)):

        def cap(h, table=board.P, t=t):
            return uncapped(t, h, table) - uncapped(t - c - 1, h - 4 * (c + 1), table)

        yield (
            cap(min(m + W - t, W) + 1)
            + max(0, m - t) * cap(W + 1, board.F)
            - cap(W + 1)
            + cap(t - m + 1)
        )


def compute(exe, support):
    m, W, v, c = support
    board = tq.Board(*support)
    data = subprocess.check_output([str(exe)], input=f"{m} {W} {v} {c}\n", text=True)
    rows = [tuple(map(int, row.split())) for row in data.splitlines()]
    assert len(rows) == W
    for i, (M, blocks, value) in enumerate(rows, 1):
        assert i == M and blocks == max(0, min(W, v + M - m) - max(1, M - m) + 1)
        assert 0 <= value <= blocks * board.F[W]
    base = sum(base_layers(board))
    positive = sum(row[2] for row in rows)
    board.r = base + positive
    assert board.r >= 0
    board.audit = {
        "support": support,
        "base": base,
        "positive": positive,
        "rank": board.r,
        "blocks": sum(row[1] for row in rows),
    }
    return board


# Denominator, agreement, primary ell, linear and quadratic residual caps.
PROFILES = (
    (2, 724378508, 39, (20, 18, 14, 8), ()),
    (4, 475931503, 44, (26, 24, 22, 18, 14, 8), (0, 4)),
    (8, 313291913, 62, (33, 31, 28, 25, 22, 17, 10), (0, 5)),
    (16, 207197844, 64, (41, 39, 36, 32, 29, 24, 17, 9), (21, 14, 7)),
)


class Certificate(ci.Certificate):
    def __init__(self, index, exe):
        self.index = index
        self.den, self.A, l, self.one, self.two = PROFILES[index]
        assert self.den == 2 ** (index + 1)
        self.k = ci.fi.N // self.den
        self.D = self.k - 1
        _, (m, W, v, _, _), self.aux, _, _ = ci.fi.PROFILES[index]
        b = ci.PARAMETERS[index][1]
        self.cuts = ci.cuts_for(self.one, self.two)
        self.first = compute(exe, (m, W, v, W // 4))
        self.board = compute(exe, self.aux)
        self.moments = lru_cache(maxsize=4)(self.moments)
        # Truncate any terminal nonpositive widths. The rank on the larger
        # support still bounds this subspace. Recompute both source moments.
        while True:
            z = self.first.count(v, W, W // 4)
            moment = v * z - sum(self.first.count(t, W, W // 4) for t in range(v))
            target = self.D * moment + ci.fi.N * self.first.r
            self.L = target // (z - 1) + 1
            if self.D * v < self.L:
                break
            v = (self.L - 1) // self.D
        self.primary = m, W, v, l, b
        self.first.audit.update(jets=z, moment=moment, source_degree=v)
        assert self.D * v < self.L and target + self.L < z * self.L
        assert 4 <= l <= m and l**3 <= 108 * (l - 3) ** 2
        assert (
            b >= 10 and 2 * v // l >= 2 and 10 * (v // l) + b * (W // l) >= 10 + 4 * b
        )
        assert (
            max(
                l * (10 * v + b * W),
                2 * W + v + 1,
                2 * self.aux[1] + self.aux[2] + 1,
                ci.fi.N,
            )
            < tq.base.BLS
        )

    def certify(self):
        row = self.evaluate(self.A)
        assert row["valid"] and row["total_charge_ceiling"] < row["budget"]
        row.update(primary_rank=self.first.audit, auxiliary_rank=self.board.audit)
        return row


if __name__ == "__main__":
    with compile_counter() as exe:
        for index in range(len(PROFILES)):
            print(json.dumps(Certificate(index, exe).certify()), flush=True)
