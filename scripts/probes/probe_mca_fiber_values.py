#!/usr/bin/env python3
"""Exact lattice and population certificates for mca-fiber-values.md.

Run with uv run --python 3.12 --with python-flint python <this script>.
No lattice-reduction library or choice of reduction quality is trusted.
"""

import json
import subprocess
from math import gcd, prod
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import fmpz_mat
from probe_mu64_unit_lattice import orthogonal_lengths, prime_factor, require
from probe_mu128_balanced_weight import enclosed_coordinates
from probe_padded_deep_mca import BLS as P

HERE = Path(__file__).resolve().parent
M = 2**22
Z = pow(7, (P - 1) // 256, P)
FACTORS = (3, 11, 19, 10177, 125527, 859267, 2529403, 906349, 2508409, 52437899, 254760293)


def path(r):
    return [min((r << h) % 128, (-r << h) % 128) for h in range(6)]


def verify(binary, table, opposite):
    basis, logs, q = table["basis"], table["logs"], table["q"]
    n = 63 if opposite else 32
    require(len(logs) == n and len(basis) == n and all(len(row) == n for row in basis),
            "dimensions")
    require(q == prod(FACTORS) * 2**(31 if opposite else 25), "modulus")
    require((P-1) % q == 0 and ((P-1)//q) % (2 if opposite else 128) == 0, "torsion")
    for prime in (2,) + FACTORS:
        require(prime_factor(prime) and pow(7, (P-1)//prime, P) != 1, "order")
    if opposite:
        values = [pow(Z, 64, P) * (1-pow(Z, j, P)) * pow(1+pow(Z, j, P), -1, P) % P
                  for j in range(1, 64)]
    else:
        values = [(1-pow(Z, 2*j, P)) % P for j in range(1, 64, 2)]
    require(all(pow(x, (P-1)//q, P) == pow(7, a*((P-1)//q), P)
                for x, a in zip(values, logs)), "logs")
    require(all(sum(x*a for x, a in zip(row, logs)) % q == 0 for row in basis), "kernel")
    transform = [[int(i == j) for i in range(n)] for j in range(n)]
    if opposite:
        for r in range(1, 64, 2):
            indices = [j-1 for j in path(r)]
            require(all(sum(row[j] for j in indices) % 2 == 0 for row in basis), "parity")
            transform[r-1][r-1] = 2
            for j in indices[1:]:
                transform[j][r-1] = 1
    images = [sum(x*a for x, a in zip(row, logs)) for row in transform]
    index = (2**32 if opposite else 1) * (q // gcd(q, *images))
    mat = fmpz_mat(basis)
    require(abs(mat.det()) == index, "index")
    gram = (mat * mat.transpose()).tolist()
    mu, lengths = orthogonal_lengths([[int(x) for x in row] for row in gram])
    radius = 257 if opposite else 8192
    require(list(enclosed_coordinates(binary, mu, lengths, radius)) == [(0,)*n], "short vector")
    print("Dimension", n, "index", index, "squared radius", radius, "only zero", flush=True)


def population():
    line = 2003302677179528193446423423
    require(2 * 5**16 * 3**31 < line and 4*3**31 < line, "line estimates")
    for g, cap in [(2291, 42097396258767114614912533350218219),
                   (2453, 45083227533264090948046736858154119)]:
        w, r = divmod(M, g)
        require(127*M + 127*99096 + 2*M + 1 < 132*M+g-1, "constant fibers")
        require(32*16**2 == 8192 and 62*4 + 9 == 257, "square sums")
        require((cap-2**111)*(g-2) > 4*M*g*line, "monotonicity")
        require(w - 1 - M//(2*g) >= 800 and M//(g-1) < 2000, "large group")
        regular = 1 + 2*w*cap + (4*r*r*line)//(g-2)
        extra = M*M + 4000 * 255 * line
        heavy = 1 + (2*w-800)*cap + 2**111*800 + (2*r+800*g)**2*line//(g-2) + extra
        require(max(regular + M*M, heavy) < P // 2**128, "capacity")
        print("Required extras", g, "regular", regular + M*M, "heavy", heavy)


if __name__ == "__main__":
    require(pow(Z, 128, P) == P-1, "primitive root")
    tables = json.loads((HERE / "mca_fiber_value_bases.json").read_text())
    with TemporaryDirectory() as folder:
        executable = Path(folder) / "enclosure"
        subprocess.run(["c++", "-O3", "-std=c++17", HERE / "probe_lattice_enclosure.cpp",
                        "-o", executable], check=True)
        for i in (0, 1):
            verify(executable, tables[i], bool(i))
    population()
