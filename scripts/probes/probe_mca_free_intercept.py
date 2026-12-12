#!/usr/bin/env python3
"""Exact arithmetic for mca-free-intercept.md. Requires python-flint."""

import json
import subprocess
from itertools import product
from math import gcd, prod
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import fmpz_mat
from probe_mca_fiber_values import FACTORS, M, P, Z, verify
from probe_mca_transverse_lines import counts
from probe_mu64_unit_lattice import orthogonal_lengths, prime_factor, require
from probe_mu128_balanced_weight import enclosed_coordinates

HERE = Path(__file__).resolve().parent
J = {j for j in range(1, 128) if j % 8} | {112}
PADDING = {j for j in range(256) if j % 16 == 8} | {16, 48, 80}


def check_ratios(binary):
    table = json.loads((HERE / "mca_opposite_ratio_basis.json").read_text())
    basis, logs, q = table["basis"], table["logs"], table["q"]
    require(len(logs) == len(basis) == 63 and all(len(row) == 63 for row in basis), "dimension")
    require(q == prod(FACTORS) * 2**30 and (P-1) % (4*q) == 0, "projection")
    for prime in (2,) + FACTORS:
        require(prime_factor(prime) and pow(7, (P-1)//prime, P) != 1, "order")
    for j, a in enumerate(logs, start=1):
        x = pow(Z, j, P)
        v = (1-x) * pow(1+x, -1, P)
        require(pow(v, (P-1)//q, P) == pow(7, a*((P-1)//q), P), "projected log")
    require(all(sum(x*a for x, a in zip(row, logs)) % q == 0 for row in basis), "kernel")
    mat = fmpz_mat(basis)
    require(abs(mat.det()) == q // gcd(q, *logs), "kernel index")
    gram = (mat * mat.transpose()).tolist()
    mu, lengths = orthogonal_lengths([[int(x) for x in row] for row in gram])
    require(list(enclosed_coordinates(binary, mu, lengths, 128)) == [(0,)*63], "short vector")
    print("Dimension 63, fourth-root torsion, squared radius 128, only zero")


def alternatives():
    patterns = total = 0
    for t in product((-1, 0, 1), repeat=7):
        d = {2*j: t[j-1] for j in range(1, 8)}
        for j in range(1, 16, 2):
            d[j] = -sum(d[min((j << h) % 32, (-j << h) % 32)] for h in range(1, 4))
        if d[1] or max(map(abs, d.values())) > 1 or sum(d.values()):
            continue
        patterns += 1
        if any(d.values()):
            singles = [j for j in range(2, 32) if d.get(min(j, 32-j), 0) == 0]
            total += max(map(max, counts(singles, 64)))
    require(patterns == 35 and total == 41798, "alternative occupancy bound")
    print("Patterns", patterns, "other locators at most", total)
    return total


def orientation(indices, mod, residue):
    minimum = 2**len(indices)
    for j in indices:
        others = counts(sorted(indices - {j}), mod)
        minimum = min(minimum, others[0][residue], others[1][(residue-j) % mod])
    return minimum


def basis_coordinates(rows, available):
    """Give the coordinates in one greedy basis, removing the chosen rows."""
    pivots = {}
    chosen = []
    for index in sorted(available):
        work = rows[index][:]
        for j, pivot in pivots.items():
            work = [(x-work[j]*y) % P for x, y in zip(work, pivot)]
        first = next((j for j, x in enumerate(work) if x), None)
        if first is None:
            continue
        inv = pow(work[first], -1, P)
        pivots[first] = [inv*x % P for x in work]
        chosen.append(index)
        if len(chosen) == 9:
            break
    require(len(chosen) == 9, "disjoint basis")
    available.difference_update(chosen)
    # Column operations turn the nine chosen rows into the identity.
    mat = [row[:] for row in rows]
    for j, index in enumerate(chosen):
        pivot = mat[index]
        k = next(k for k in range(j, 9) if pivot[k])
        for row in mat:
            row[j], row[k] = row[k], row[j]
        inv = pow(pivot[j], -1, P)
        old = pivot[:]
        for row in mat:
            row[j] = row[j]*inv % P
            for k in range(9):
                if k != j:
                    row[k] = (row[k] - row[j]*old[k]) % P
    require(all(mat[i] == [int(j == k) for k in range(9)] for j, i in enumerate(chosen)),
            "coordinate check")
    return mat


def transverse_distance():
    seed = [2, 5, 11, 13, 15, 21, 24, 27, 28, 29, 30, 31]
    classes = {(p, s): [] for p in range(2) for s in range(64)}
    for mask in sorted(range(4096), key=lambda b: 1583*b % 4096):
        minus = {j for k, j in enumerate(seed) if (mask >> k) & 1}
        poly = [1]
        for j in seed:
            root = pow(Z, -4*j if j in minus else 4*j, P)
            poly = [(y-root*x) % P for x, y in zip(poly+[0], [0]+poly)]
        classes[len(minus) % 2, sum(minus) % 64].append(poly[1:9]+[1])
    minimum = 4096
    for rows in classes.values():
        require(30 <= len(rows) <= 34, "seed class size")
        available = set(range(len(rows)))
        for _ in range(3):
            mat = basis_coordinates(rows, available)
            for i in range(9):
                for j in range(i):
                    ratios = {}
                    zeros = 0
                    for row in mat:
                        if row[i] == row[j] == 0:
                            zeros += 1
                            continue
                        ratio = row[i]*pow(row[j], -1, P) % P if row[j] else None
                        ratios[ratio] = ratios.get(ratio, 0) + 1
                    minimum = min(minimum, len(rows) - zeros - max(ratios.values()))
    require(minimum >= 9, "two-coordinate functional")
    print("Minimum weight in 384 coordinate checks", minimum)


def check_counts():
    blocks = set(range(2, 32))
    variable = {x for x in range(256) if x % 64 in blocks or -x % 64 in blocks}
    fixed = {x for x in range(256) if x % 64 in (1, 63)}
    primary = J | {256-j for j in J}
    require(len(J) == 113 and len(fixed) == 8 and fixed <= primary, "fixed fibers")
    require(len(variable-primary) == 22 and len(variable) == 240, "padding fibers")
    require(len(PADDING) == 19 and PADDING <= variable-primary, "strategic padding")
    reference = J | PADDING
    for j in range(1, 128):
        occupancy = int(j in reference) + int(256-j in reference)
        expected = 0 if j % 32 == 0 else 2 if j % 16 == 8 else 1
        require(occupancy == expected, "primary occupancy")
    flip = {1, 6, 125, 124}
    quartets = [{j, 128-j, 64-j, 64+j} for j in range(1, 32) if j % 8]
    require(sum(flip) == 256 and len(quartets) == 28, "second family")
    require(set.union(*quartets) == J-{112} and
            all(len(flip & q) <= 1 for q in quartets), "one flip per quartet")
    require(not ((variable | fixed | primary) & set(range(0, 256, 32))), "reserved")
    c = counts(sorted(J), 256)[0][0]
    b = counts(sorted(blocks), 64)[0][22]
    deletion = 2**44
    lost = deletion // (2*M-1)
    require(c == 20282409603651670423947251810570 and b == 8388607, "phase")
    require(c*2*M > P // 2**128 + deletion, "primary")
    require(56*lost < 2**51 and (106-47)*2 > 110, "primary dimensions")
    other = alternatives()
    require(orientation(blocks, 64, 22) == 4194296 > lost + other, "transverse signs")
    require(lost + other < 9*2**18 and 2*27 > 53, "rigid lines")
    print("Forced repeated lines at least", b-lost-other)
    n = 256*M
    require(127*M + 129*162569 + 3 < 132*M, "forcing quadratic")
    require(128*M + 128*131071 + 1 < 132*M, "multiplier cutoff")
    require(131*M + 254*2 + 3 + 6 < 132*M, "identity count")
    require((133*(M-3)+128)//129 - M == 130053, "dispersion")
    candidates = 6**30 * 4**32 + 2**126
    labels = 2*M*(c+b)
    slopes = 1 + (2**126+1)*2*M
    bad = 1 + candidates + 3*labels*(labels-1)//2 + 3*candidates*(n+2)**2
    require(slopes < P and 6*P//7 > bad, "forbidden sets")
    targets = 2*M*(b+2**55+2**51)
    comparisons = 3*candidates*(n+2)*targets
    require(comparisons < P-bad, "exceptional labels")
    print("Forbidden parameter count at most", bad + comparisons)


if __name__ == "__main__":
    require(pow(Z, 128, P) == P-1, "primitive root")
    with TemporaryDirectory() as folder:
        executable = Path(folder) / "enclosure"
        subprocess.run(["c++", "-O3", "-std=c++17", HERE / "probe_lattice_enclosure.cpp",
                        "-o", executable], check=True)
        tables = json.loads((HERE / "mca_fiber_value_bases.json").read_text())
        for j, table in enumerate(tables):
            verify(executable, table, bool(j))
        check_ratios(executable)
    check_counts()
    transverse_distance()
