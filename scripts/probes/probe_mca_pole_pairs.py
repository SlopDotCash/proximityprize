#!/usr/bin/env python3
"""Check the BLS pole-pair exclusion in mca-pole-pairs.md.

Run with uv run --no-project --python 3.12 --with python-flint python <this file>.
LLL only proposes a basis. The kernel index and enumeration are checked separately.
"""
import subprocess
from functools import cache
from math import isqrt, prod
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import fmpz_mat

from probe_mca_fiber_values import FACTORS, P
from probe_mu64_unit_lattice import orthogonal_lengths, prime_factor, require
from probe_mu128_balanced_weight import enclosed_coordinates

HERE = Path(__file__).resolve().parent
WIDTH = 51
RADIUS_SQ = 4 * WIDTH
Q = P-1
Z = pow(7, Q//512, P)


def small_logs(generator, values, order):
    """Baby-step giant-step, on a known smooth projection only."""
    step = isqrt(order) + 1
    baby = {pow(generator, i, P): i for i in range(step)}
    giant = pow(generator, -step, P)
    for value in values:
        for j in range(step):
            if value in baby:
                yield baby[value] + step*j
                break
            value = value*giant % P
        else:
            raise ArithmeticError("projected logarithm missing")


def unit_logs():
    require(pow(Z, 256, P) == P-1 and Q % 512 == 0, "grid order")
    require(all(prime_factor(r) and pow(7, (P-1)//r, P) != 1
                for r in (2,) + FACTORS), "projected order")
    units = [(1-pow(Z, j, P)) % P for j in range(1, 512)]
    logs, q = [0]*511, 1
    for r in (2**32,) + FACTORS:
        power = Q//r
        gamma = pow(7, power, P)
        partial = small_logs(gamma, [pow(u, power, P) for u in units], r)
        if r in (906349, 254760293):
            # One further base-r digit.
            digit = list(partial)
            vals = [pow(u*pow(7, -a, P), power//r, P) for u, a in zip(units, digit)]
            high = small_logs(gamma, vals, r)
            partial = [a+r*b for a, b in zip(digit, high, strict=True)]
            r *= r
        logs = [(a+(b-a)*q*pow(q, -1, r)) % (q*r) for a, b in zip(logs, partial, strict=True)]
        q *= r
    require(q == Q and len(set(FACTORS)) == len(FACTORS), "factors")
    require(all(pow(7, a, P) == u
                for a, u in zip(logs, units)), "projected logarithms")
    return [None] + logs


@cache
def formal(j):
    """Heuristic site selection from 1-X² = (1-X)(1+X), ignoring torsion."""
    j %= 512
    if j > 256:
        return formal(512-j)
    if j % 2:
        return [int(i == j//2) for i in range(128)]
    require(j > 0, "singular site")
    return [x+y for x, y in zip(formal(j//2), formal(256-j//2))]


def select(a, b):
    # Only the resulting number of distinct admissible sites matters to the proof.
    base, sites = {}, []
    for j in range(0, 512, 2):
        if j in (a, b):
            continue
        row = formal(j-a) if b is None else [x-y for x, y in zip(formal(j-a), formal(j-b))]
        for pivot, basis_row in base.items():
            row = [(entry-row[pivot]*c) % 101 for entry, c in zip(row, basis_row)]
        if any(row):
            pivot = next(i for i, a in enumerate(row) if a)
            base[pivot] = [x*pow(row[pivot], -1, 101) % 101 for x in row]
            sites.append(j)
            if len(sites) == WIDTH:
                break
    require(len(sites) == len(set(sites)) == WIDTH and
            all(0 <= j < 512 and j % 2 == 0 and j not in (a, b) for j in sites), "site selection")
    return sites


def verify(binary, weights, modulus):
    """Prove no nonzero solution of squared norm at most RADIUS_SQ."""
    require(len(weights) == WIDTH, "dimension")
    n = WIDTH+1
    rows = [[int(i == j) for j in range(WIDTH)] + [16*(weights[i] % modulus)]
            for i in range(WIDTH)] + [[0]*WIDTH + [16*modulus]]
    mat = fmpz_mat(rows).lll(delta=0.995)
    require(mat.nrows() == mat.ncols() == n and abs(int(mat.det())) == 16*modulus, "index")
    require(all((16*sum(int(x)*w for x, w in zip(row[:-1], weights))-int(row[-1]))
                % (16*modulus) == 0 for row in mat.tolist()), "kernel")
    gram = mat * mat.transpose()
    perm, _, _, upper = gram.fflu()
    require(perm == fmpz_mat([[int(i == j) for i in range(n)] for j in range(n)]), "pivot")
    last, bound = 1, 10**12
    for i in range(n):
        det = int(upper[i, i])
        require(det > 0, "Gram minor")
        bound = min(bound, det//last)
        last = det
    require(last == (16*modulus)**2, "Gram determinant")
    if bound <= RADIUS_SQ:
        mu, lengths = orthogonal_lengths([[int(x) for x in row] for row in gram.tolist()])
        require(list(enclosed_coordinates(binary, mu, lengths, RADIUS_SQ)) == [(0,)*n],
                "short vector")
    return bound


def main(binary):
    size = P//2**128 - 40
    require(125 + 80 + WIDTH == 256 and size**2 > 2**125*(size + 3**80), "census")
    logs = unit_logs()
    grid = [pow(Z, 2*j, P) for j in range(1, WIDTH+1)]
    bounds = [verify(binary, grid, P)]
    for a in (0, 1):
        bounds.append(verify(binary, [pow(pow(Z, a, P)-x, -1, P) for x in grid], P))
    print("Stationary cases passed", bounds, flush=True)
    pairs = [(0, None), (1, None)]
    pairs += [(a, a+2*t) for a in (0, 1) for t in range(1, 129)]
    pairs += [(0, 2*t+1) for t in range(128)]
    for a, b in pairs:
        sites = select(a, b)
        weights = [logs[(j-a) % 512] - (0 if b is None else logs[(j-b) % 512])
                   for j in sites]
        bounds.append(verify(binary, weights, Q))
        if len(bounds) % 50 == 0:
            print("Verified", len(bounds), "minimum", min(bounds), flush=True)
    print("Kernels", len(bounds), "width", WIDTH, "squared radius", RADIUS_SQ, "only zero")
    print("Minimum GS floor", min(bounds), "enumerations", sum(x <= RADIUS_SQ for x in bounds))


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        executable = Path(folder) / "enclosure"
        subprocess.run(["c++", "-O3", "-std=c++17", HERE / "probe_lattice_enclosure.cpp",
                        "-o", executable], check=True)
        main(executable)
