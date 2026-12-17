#!/usr/bin/env python3
"""Exact finite certificates for mca-chord-matching.md.

Run with uv run --no-project --python 3.12 --with python-flint --with fpylll
--with cysignals python scripts/probes/probe_mca_chord_matching.py
"""
import subprocess
from fractions import Fraction
from functools import cache
from math import comb, gcd, prod, sqrt
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import fmpz_mat, nmod_mat
from fpylll import BKZ, IntegerMatrix

from probe_mca_derivative_pole import cube_radius, kernel_basis, separation, tree_rows
from probe_mca_pole_pairs import HERE, P, unit_logs
from probe_mu64_unit_lattice import require
from probe_mu128_balanced_weight import enclosure_parameters

ORDER = (P-1)//256
BUDGET = P//2**128


@cache
def col(j):
    """The chord at j, modulo roots of unity, in the odd chord generators."""
    a = j % 256
    if a > 128:
        return col(256-a)
    if a % 2:
        return [int(i == a//2) for i in range(64)]
    require(a != 0, "singular chord")
    return [x+y for x, y in zip(col(a//2), col(128-a//2))]


def partition(rows):
    """A nonzero maximal minor admits a nonzero term in the two-block Laplace expansion."""
    for base in (2, 3, 5, 7):
        weighted = [row + [pow(base, i, 1009)*v for v in row] for i, row in enumerate(rows)]
        if nmod_mat(weighted, 1009).rank() == len(rows):
            return
    raise ArithmeticError("missing partition")


def differences(j, t):
    return [x-y for x, y in zip(col(j), col(j-t))] if t else col(j)


def triples():
    count = 0
    for v in range(7):
        s = 2**v
        for k in range(2, 256//s):
            if k > 1+256//s-k:
                continue
            t = s*k
            rows = [differences(i, s)+differences(i, t)
                    for i in range(1, 256) if i not in (s, t)]
            partition(rows)
            count += 1
        print("Triple cases verified", count, flush=True)


def metric(t, logs):
    """Return a full kernel basis and the rational quotient metric."""
    matrix = fmpz_mat([differences(i, t) for i in range(1, 256) if i != t])
    n = matrix.rank()
    require(n == (63 if t == 128 else 64), "unexpected dimension")
    image = fmpz_mat(matrix.hnf().tolist()[:n])
    coeff = [sum(int(x)*a for x, a in zip(row, logs)) % ORDER for row in image.tolist()]
    _, transform = fmpz_mat([[a] for a in coeff+[ORDER]]).hnf(transform=True)
    kernel = fmpz_mat([row[:-1] for row in transform.tolist()[1:]]) * image
    if n == 63:
        # The last coordinate is redundant on this row span.
        matrix, image, kernel = (fmpz_mat([row[:-1] for row in a.tolist()])
                                 for a in (matrix, image, kernel))
    require(image.det() != 0, "projection must be injective")
    basis = kernel.lll()
    coords, denom = (basis*image.inv()).numer_denom()
    require(denom == 1 and abs(coords.det()) == ORDER//gcd(ORDER, *coeff), "kernel index")
    require(all(sum(int(x)*a for x, a in zip(row, coeff)) % ORDER == 0
                for row in coords.tolist()), "congruence kernel")
    gram, denom = (matrix.transpose()*matrix).inv().numer_denom()
    return basis, gram, int(denom)


def orthogonal(gram, denominator):
    """Recover exact Gram-Schmidt coefficients by fraction-free elimination."""
    n = gram.nrows()
    perm, _, _, upper = gram.fflu()
    dets = [int(upper[i, i]) for i in range(n)]
    require(all(perm[i, i] == 1 for i in range(n)) and min(dets) > 0, "Gram pivots")
    lengths = [Fraction(v, denominator*k) for v, k in zip(dets, [1]+dets)]
    mu = [[Fraction(int(upper[j, i]), dets[j]) if j < i else Fraction(0)
           for j in range(n)] for i in range(n)]
    return mu, lengths


def reduce_metric(basis, gram, denom):
    """Floating point is confined to suggesting a unimodular change of basis."""
    n = basis.nrows()
    mu, lengths = orthogonal(basis*gram*basis.transpose(), denom)
    approximate = IntegerMatrix.from_matrix(
        [[round((int(i == j)+float(mu[i][j]))*sqrt(float(lengths[j]))*2**34)
          for j in range(n)] for i in range(n)])
    change = IntegerMatrix.identity(n)
    BKZ.reduction(approximate, BKZ.Param(block_size=20, max_loops=4), U=change)
    transform = fmpz_mat([[int(e) for e in row] for row in change])
    require(abs(transform.det()) == 1, "not unimodular")
    return transform*basis


def exp_lower(x):
    """Round down and truncate on the nonnegative real axis."""
    require(x > 0, "exponential input")
    x = Fraction(int(x*2**20), 2**20)
    value = Fraction(1)
    for j in range(32, 0, -1):
        value = 1+x*value/j
    return value


def theta(binary, t, logs):
    basis, gram, denom = metric(t, logs)
    basis = reduce_metric(basis, gram, denom)
    mu, lengths = orthogonal(basis*gram*basis.transpose(), denom)
    # Geometric upper bounds on both tails of each one-dimensional sum.
    factors = [1+2/(exp_lower(x/4)-1) for x in lengths]
    total = prod(Fraction(1+int(a*2**24), 2**24) for a in factors)
    radius = 1
    while exp_lower(Fraction(radius, 4)) <= 10*total:
        radius += 1
    _, _, payload = enclosure_parameters(mu, lengths, radius, False)
    run = subprocess.run([binary], input='\n'.join(payload)+'\n', text=True,
                         capture_output=True, check=True)
    leaves = [list(map(int, line.split())) for line in run.stdout.splitlines()]
    require(leaves == [[0]*len(lengths)], "nonzero candidate at displacement "+str(t))
    return radius


def main():
    full = unit_logs()
    logs = [full[2*i] for i in range(1, 128, 2)]
    require(all((sum(x*a for x, a in zip(col(i), logs))-full[2*i]) % ORDER == 0
                for i in range(1, 256)), "formal logarithms")
    largest = 0
    with TemporaryDirectory() as folder:
        binary = Path(folder)/"enclosure"
        subprocess.run(["c++", "-O3", "-std=c++17", HERE/"probe_lattice_enclosure.cpp",
                        "-o", binary], check=True)
        for t in range(1, 129):
            largest = max(largest, theta(binary, t, logs))
            if t % 8 == 0:
                print("Verified ratio displacements", t, "max radius", largest, flush=True)
    require(2**253 * 11**4 < (BUDGET-40)**2 * 10**4, "triple bound")
    triples()
    separation(kernel_basis(tree_rows()), cube_radius())
    top = max(2**r*comb(127-r, (123-r)//2) for r in range(124))
    require(top == 20789956621573449824636107302197264384 < BUDGET-40, "stationary bound")
    print("Stationary and three-pole tests passed")


if __name__ == "__main__":
    main()
