#!/usr/bin/env python3
"""Check every cyclic correlation and every four-site determinant on small boards."""
import argparse
import os
from itertools import combinations, permutations
from fractions import Fraction
from math import comb, prod
from pathlib import Path
import struct
import subprocess
import tempfile

from check_sponsor_paley_full_spectrum import CASES, require

# Exact production receipts (docs/research/proximity-gap/
# paley-production-rank-counts.md): every head field the C++ program prints,
# plus its independent popcount correlation line. The identity checks below
# alone would accept a receipt whose gamma, row_sum, sum_correlations,
# max_offdiag or popcount values are wrong, since none of them enter the
# rank identity.
RECEIPTS = (
    ({"field": "first", "n": 1073741824, "gamma": 1, "row_sum": -30929,
      "sum_correlations": 956603041, "sum_squares": 3458971314238109437,
      "max_offdiag": 284174, "energy": 3714042168113704797195993088,
      "singular": 13846124917414186831211638091153408,
      "four_subsets": 55384499514886485411402581463269376},
     {1: -66650, 2: 29798, 63: 113066, 64: 27550, 65: -11378,
      153391689: 4882, 536870911: 62030, 536870912: -65858}),
    ({"field": "second", "n": 1073741824, "gamma": -1, "row_sum": -1441,
      "sum_correlations": 2076481, "sum_squares": 2305707917040268541,
      "max_offdiag": 267550, "energy": 2475735024454058624663158784,
      "singular": 13846124878717088591847695199502336,
      "four_subsets": 55384499514886485411402581463269376},
     {1: 0, 2: 55318, 63: 0, 64: -52042, 65: 0,
      153391689: 0, 536870911: -2882, 536870912: 0}),
)


def check_receipts(paths):
    for (field, p, _, n, _), path, chebyshev, lower_z, side, receipt in zip(
        CASES[-2:], paths, (Fraction(7, 10**18), Fraction(51, 10**11)),
        (379693158, 44480), (1, -1), RECEIPTS,
    ):
        expected, expected_popcount = receipt
        lines = path.read_text().splitlines()
        require(len(lines) == 2, (path, "receipt lines"))
        head, popcount_line = lines
        words = head.split()
        data = dict(word.split("=", 1) for word in words)
        require(len(data) == len(words) and
                data == {key: str(value) for key, value in expected.items()},
                (path, "receipt head"))
        popcount_words = popcount_line.split()
        require(popcount_words[:1] == ["popcount"], (path, "popcount"))
        popcount = dict(word.split("=", 1) for word in popcount_words[1:])
        require(len(popcount) == len(popcount_words) - 1 and
                popcount == {str(key): str(value)
                             for key, value in expected_popcount.items()},
                (path, "popcount values"))
        require(data["field"] == field and int(data["n"]) == n, (path, "input"))
        count, energy = int(data["singular"]), int(data["energy"])
        blocks = comb(n, 4)
        require(int(data["four_subsets"]) == blocks and
                energy == n*int(data["sum_squares"]) and
                energy == n*(n-1)*(2*n-3) + 8*(4*count-blocks), (path, "count"))
        v = p+1
        theta = Fraction(p-5, 4*(p-2))
        variance = theta*(1-theta)*blocks*Fraction(comb(v-n, 4), comb(v-4, 4))
        delta = count-theta*blocks
        require(side*delta > 0 and variance/delta**2 < chebyshev, (path, "Chebyshev"))
        require(lower_z**2 < delta**2/variance < (lower_z+1)**2, (path, "deviation"))
        print(f"{field}: exact rank identity, deviation and Chebyshev bound verified")


def check(rank_bin):
    checks = correlations = determinants = 0
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp, "row.bits")
        for name, p, generator, order, _ in (*CASES, ("asymmetric-control", 113, 35, 16, 16)):
            n = min(16, order)
            sites = [pow(generator, (order//n)*i, p) for i in range(n)]

            def chi(x):
                k = pow(x, (p-1)//2, p)
                return -1 if k == p-1 else k

            row = [chi(1-x) for x in sites]
            path.write_bytes(struct.pack("=Q", sum((x < 0) << j for j, x in enumerate(row))))
            corr = [sum(row[j]*row[(j+h) % n] for j in range(n)) for h in range(n)]
            if name == "asymmetric-control":
                require(chi(sites[1]) == -1 and [corr[2], corr[4], corr[6]] == [-2, 6, -10],
                        (name, "distinct twisted even offsets"))
            matrix = [[chi(x-y) for y in sites] for x in sites]
            signed_perms = [(perm, (-1)**sum(perm[i] > perm[j] for i, j in combinations(range(4), 2)))
                            for perm in permutations(range(4))]
            singular = 0
            for t in combinations(range(n), 4):
                det = sum(sign*prod(matrix[t[i]][t[j]] for i, j in enumerate(perm))
                          for perm, sign in signed_perms)
                singular += int(det % 3 == 0)
                determinants += 1
            for blocks in (2, 4, 8):
                out = subprocess.check_output([rank_bin, name, path, str(blocks), "2", str(n)], text=True)
                head, *detail = out.splitlines()
                fields = dict(word.split("=", 1) for word in head.split())
                require(len(detail) == n and [list(map(int, line.split())) for line in detail]
                        == [[h, x] for h, x in enumerate(corr)], (name, blocks, "correlations"))
                expected = dict(n=n, gamma=chi(sites[1]), row_sum=sum(row),
                                sum_correlations=sum(corr), sum_squares=sum(x*x for x in corr),
                                max_offdiag=max(map(abs, corr[1:])), energy=n*sum(x*x for x in corr),
                                singular=singular, four_subsets=comb(n, 4))
                require(all(int(fields[key]) == val for key, val in expected.items()),
                        (name, blocks, fields, expected))
                correlations += n
                checks += 1
    print(f"{checks} transform controls, {correlations} cyclic correlations, "
          f"{determinants} independently expanded four-site determinants")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("rank_bin", type=Path)
    parser.add_argument("--receipts", nargs=2, type=Path, metavar=("FIRST", "SECOND"))
    args = parser.parse_args()
    # Validate every input before the transform checks: a missing
    # binary trace-backed from subprocess, and receipt paths were
    # only read after all the expensive checking had run.
    if not args.rank_bin.is_file() or not os.access(args.rank_bin, os.X_OK):
        parser.error(f"rank_bin is not an executable file: {args.rank_bin}")
    if args.receipts:
        for path in args.receipts:
            if not path.is_file() or not os.access(path, os.R_OK):
                parser.error(f"--receipts file is not readable: {path}")
        if args.receipts[0].samefile(args.receipts[1]):
            parser.error("--receipts must name two different files")
    check(args.rank_bin.resolve())
    if args.receipts:
        check_receipts(args.receipts)
