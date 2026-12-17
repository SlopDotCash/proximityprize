#!/usr/bin/env python3
"""Verify the three short-vector exclusions in mca-half-turn.md.

Needs python-flint and a C++17 compiler. The input contains untrusted
discrete logs and short bases. No lattice reduction library is needed.
"""
import json
import os
import subprocess
from functools import cache
from math import gcd, prod
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import fmpz_mat
from probe_mu64_unit_lattice import prime_factor, require
from probe_mu256_joint_transfer import outer_bound

P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
MOD = (P - 1) // 4
STEP = (P - 1) // 512


def field_rows(logs):
    """Lucas test with generator 7, followed by direct checks of every unit log."""
    factors = {2: 32, 3: 1, 11: 1, 19: 1, 10177: 1, 125527: 1,
               859267: 1, 906349: 2, 52437899: 1, 254760293: 2,
               2508409: 1, 2529403: 1}
    require(prod(q**e for q, e in factors.items()) == P - 1, "factorization")
    require(pow(7, P - 1, P) == 1, "Fermat test")
    for q in factors:
        require(prime_factor(q) and gcd(pow(7, (P - 1) // q, P) - 1, P) == 1,
                "Lucas witness")
    w = pow(7, STEP, P)
    require(len(logs) == 128 and pow(w, 256, P) == P - 1, "field data")

    @cache
    def ell(j):
        if j > 256:
            return (ell(512 - j) + (j - 256) * STEP) % (P - 1)
        if j % 2:
            return logs[j // 2]
        return (ell(j // 2) + ell(j // 2 + 256)) % (P - 1)

    for j in range(1, 512):
        require(pow(7, ell(j), P) == (1 - pow(w, j, P)) % P, f"logarithm {j}")
    a = [(pow(w, j, P) + pow(w, -j, P)) % P for j in range(1, 128)]
    b = [(ell(j) - ell(j + 256)) % (P - 1) for j in range(1, 128)]
    require(a[0] != 0 and gcd(P, MOD) == 1, "additive row")
    return a, b


def parity(row):
    """Pack the 63 differences under j <-> 128-j into a binary integer."""
    return sum(((row[j] - row[126 - j]) % 2) << j for j in range(63))


def rank(masks):
    pivots = {}
    for x in masks:
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return len(pivots)


def bases(cert):
    a, b = field_rows(cert["logs"])
    require(rank(map(parity, cert["joint"])) == 63, "parity index")
    for key in ("squares", "joint", "parity"):
        rows = cert[key]
        chars = b[1::2] if key == "squares" else b
        n = len(chars)
        require(len(rows) == n and all(len(r) == n for r in rows), "shape")
        require(all(type(z) is int for r in rows for z in r), "noninteger")
        index = MOD // gcd(MOD, *chars)
        if key != "squares":
            index *= P
        if key == "parity":
            index *= 2**63
        for r in rows:
            require(sum(x*y for x, y in zip(r, chars)) % MOD == 0, "log row")
            if key != "squares":
                require(sum(x*y for x, y in zip(r, a)) % P == 0, "trace row")
            if key == "parity":
                require(parity(r) == 0, "parity row")
        basis = fmpz_mat(rows)
        require(abs(int(basis.det())) == index, f"{key} incomplete lattice")
        print(key, "basis verified", flush=True)
        yield key, basis


def main():
    here = Path(__file__).resolve()
    matrices = dict(bases(json.loads(here.with_suffix(".json").read_text())))
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / "enumerate"
        source = here.with_name("probe_mu256_joint_transfer.cpp")
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17", str(source),
                        "-o", binary], check=True)
        for key, bound in [("squares", 524), ("joint", 127), ("parity", 254)]:
            basis = matrices[key]
            data = outer_bound(basis * basis.transpose(), 1, bound)
            result = subprocess.run([binary], input=" ".join(map(str, data)),
                                    text=True, capture_output=True, check=True)
            nodes, hit = map(int, result.stdout.split())
            require(nodes > 0 and hit == 0, f"{key} candidate found")
            print(key, "squared radius", bound, "nodes", nodes, "nonzero", hit, flush=True)


if __name__ == "__main__":
    main()
