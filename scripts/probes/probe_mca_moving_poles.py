#!/usr/bin/env python3
"""Exact counts and lattice tests in mca-moving-poles.md.

Run with uv run --python 3.12 --with python-flint python <this script>.
"""

import json
import subprocess
from collections import Counter, defaultdict
from fractions import Fraction
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import fmpz_mat
from probe_mca_fiber_values import M, P, path, verify
from probe_mu64_unit_lattice import lattice_coordinates, orthogonal_lengths, require

HERE = Path(__file__).resolve().parent


def paths():
    # Classes modulo translating all the leaf values by a common integer.
    # The key is the width of the available translation interval.
    table = Counter({4: 1})
    for _ in range(5):
        new = Counter()
        for u, count in table.items():
            for v, other in table.items():
                for t in range(-v, u+1):
                    w = min(u, t+v) - max(0, t)
                    new[4+w] += count * other
        table = new
    size = sum((w+5)*count for w, count in table.items())
    require(size == 2155615762788610795634894015020657, "path count")
    print("Path vectors at most", size)
    return size


def central():
    # A subtree with path target u and total exponent v is a term (u,v).
    table = {(0, 0): 1}
    for _ in range(6):
        new = defaultdict(int)
        for (u, v), a in table.items():
            for (u2, v2), b in table.items():
                if u != u2:
                    continue
                for j, w in ((-1, 1), (0, 4), (1, 1)):
                    new[u+j, v+v2+j] += a*b*w
        table = new
    c = table[0, 0]
    require(c == 106673471897867527514560635575389998208, "central coefficient")
    print("Balanced central coefficient", c)
    return c


def lattice_checks():
    tables = json.loads((HERE / "mca_fiber_value_bases.json").read_text())
    with TemporaryDirectory() as folder:
        executable = Path(folder) / "enclosure"
        subprocess.run(["c++", "-O3", "-std=c++17", HERE / "probe_lattice_enclosure.cpp",
                        "-o", executable], check=True)
        for j, table in enumerate(tables):
            verify(executable, table, bool(j))
    t = fmpz_mat([[int(j in path(r)) for j in range(1, 64)] + [2]
                  for r in range(1, 64, 2)])
    b = fmpz_mat(tables[0]["basis"])
    gram = b * (t * t.transpose()).inv() * b.transpose()
    gram = [[Fraction(int(x.p), int(x.q)) for x in row] for row in gram.tolist()]
    mu, lengths = orthogonal_lengths(gram)
    require(63*4**2 + 4 == 1012, "preimage norm")
    require(list(lattice_coordinates(mu, lengths, 1012)) == [(0,)*32], "ellipsoid")
    c = fmpz_mat(tables[1]["basis"])
    gram = (c * c.transpose()).tolist()
    _, lengths = orthogonal_lengths([[int(x) for x in row] for row in gram])
    bound = prod(1 + Fraction(2, 2**(x//8)-1) for x in lengths)
    require(bound < 4, "translated Gaussian")
    print("Path ellipsoid contains only zero, theta bound below 4")


def arithmetic(size, c):
    budget = P // 2**128
    patterns = 2*3**31
    derivative = 2**85
    locators = 2**120
    require(4*2**32*patterns < derivative, "derivative fiber")
    require(2*c//512 + 2**64*patterns + 8*c//2**24 < locators, "fixed poles")
    basic = 4*256*size
    canceled = basic + M*M + 4*size*(M//240) + 4
    crossed = 4*5**31*3**32
    aligned = 4*locators + 8*derivative*256*M
    moving = basic + 2*(crossed + aligned) + 260
    require(max(canceled, moving) < budget, "safety")
    require(127*M + 127*99079 + 2*M + 1 < 132*M+240, "folding")
    print("Canceled bound", canceled, "other bound", moving, "budget", budget)


if __name__ == "__main__":
    arithmetic(paths(), central())
    lattice_checks()
