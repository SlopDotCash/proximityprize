"""Exact BLS order-256 locator counts, including arbitrary extra agreements.

Run with uv run --with python-flint python -B scripts/probes/bls_laurent_256.py.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: bls_laurent_256.py")


import json
from math import comb, isqrt, prod
from pathlib import Path

if __package__:
    from . import probe_mu256_joint_transfer as lattice
else:
    import probe_mu256_joint_transfer as lattice

P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
N = 2**30
H = N // 256
BUDGET = P // 2**128


def projected_logs():
    """Authenticate the supplied logarithms and all phase identities."""
    mod, logs = json.loads(Path(__file__).with_suffix(".json").read_text())
    factors = {
        2: 32,
        3: 1,
        11: 1,
        19: 1,
        10177: 1,
        125527: 1,
        859267: 1,
        906349: 2,
        52437899: 1,
        254760293: 2,
    }
    assert mod * 6344777249827 == P - 1
    assert prod(q**e for q, e in factors.items()) == mod and mod % 256 == 0
    for q in factors:
        assert all(q % t for t in range(2, isqrt(q) + 1))
        assert pow(7, (P - 1) // q, P) != 1
    z = pow(7, (P - 1) // 256, P)
    assert pow(z, 128, P) == P - 1 and pow(7, P - 1, P) == 1
    cofactor = (P - 1) // mod
    assert len(logs) == 64
    for j, val in zip(range(1, 128, 2), logs, strict=True):
        assert pow(7, val * cofactor, P) == pow(1 - pow(z, j, P), cofactor, P)
    rows = lattice.exponent_rows(256)
    for j in range(1, 256):
        e = sum(row[j] * a for row, a in zip(rows, logs, strict=True))
        e += lattice.phase(j) * ((P - 1) // 256)
        assert pow(7, e * cofactor, P) == pow(1 - pow(z, j, P), cofactor, P)
    return rows, logs, mod // 256


def exhaust(data):
    """Enumerate an outer ellipsoid using integers without a word-size limit."""
    n, budget, unit, *rest = data
    weights = rest[:n]
    caps = rest[n : 2 * n]
    matrix = rest[2 * n :]
    assert len(matrix) == n * n
    centers = [0] * n
    visited = 0

    def visit(i, remaining, error):
        nonlocal visited
        visited += 1
        if i < 0:
            # The accumulated absolute value of the coordinates must be zero.
            assert error == 0
            return
        c = centers[i]
        width = isqrt(remaining // weights[i]) + error
        low = max(-caps[i], -((c + width) // unit))
        if not error:
            low = max(0, low)
        for z in range(low, min(caps[i], (width - c) // unit) + 1):
            distance = max(0, abs(unit * z + c) - error)
            cost = weights[i] * distance**2
            assert cost <= remaining
            if z:
                for j in range(i):
                    centers[j] += z * matrix[i * n + j]
            visit(i - 1, remaining - cost, error + abs(z))
            if z:
                for j in range(i):
                    centers[j] -= z * matrix[i * n + j]

    visit(n - 1, budget, 0)
    return visited


def forests():
    from flint import fmpz_mat

    rows, logs, mod = projected_logs()
    covered = set()
    for omit in (1, 3, 5, 7):
        keep = [i for i in range(64) if (2 * i + 1) % 16 not in (omit, 16 - omit)]
        cols = [j for j in range(1, 256) if j % 32 and any(rows[i][j] for i in keep)]
        assert len(keep) == 48 and len(cols) == 186
        assert all(rows[i][j] == 0 for i in range(64) if i not in keep for j in cols)
        branch = {j for j in range(1, 256) if j % 32 and j not in cols}
        assert len(branch) == 62 and not branch & covered
        covered.update(branch)
        a = fmpz_mat([[rows[i][j] for j in cols] for i in keep])
        k = lattice.kernel_basis([logs[i] for i in keep], mod)
        gram, scale = (k * (a * a.transpose()).inv() * k.transpose()).numer_denom()
        reduced = lattice.short_basis(gram, 0)
        nodes = exhaust(lattice.outer_bound(reduced, scale, 66))
        print("omitted", omit, "nodes", nodes, flush=True)
    assert len(covered) == 248


def anchors():
    # Integer numerator of the uniform path count at activity 3/10.
    a, b = 3, 10
    values = [1]
    for _ in range(5):
        w = [0, 0, *values, 0, 0]
        values = [
            b * b * w[j] ** 2 + 2 * a * b * w[j - 1] ** 2 + a * a * w[j - 2] ** 2
            for j in range(2, len(w))
        ]
    sparse = sum(comb(62, j) * a**j * b ** (62 - j) for j in range(9))
    return 4 * sparse * (a + b) ** 7 * max(values) ** 3 // (b**222 * a**33)


def parity(m):
    return sum(
        comb(128 - w, (m - w) // 2)
        * sum(
            min(comb(64, i) * 2**i, comb(64, w - i) * 2 ** (w - i))
            for i in range(w + 1)
        )
        for w in range(m % 2, m + 1, 2)
    )


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    forests()
    assert 156**32 < P and 512**64 < P**4 and 256**32 < P**2
    for m in range(40, 257):
        for a in range(m + 1):
            indices = range(1 - a, m - 32 - a + 1)
            assert len({j % 256 for j in indices if j % 2}) >= 4
            assert len({j % 256 for j in indices if j % 4 == 2}) >= 2
    c = anchors()
    assert c == 1440048147220151788279383836
    assert max(map(parity, range(34))) < N * c
    upper = 34 * N * c + sum(map(parity, range(34, 40))) + 217 * comb(64, 32)
    assert upper == 52572157437349170201508822962495789718
    assert 2 * upper < BUDGET and 99 * N * c < BUDGET
    lower = (comb(255, 33) + 255) // 256
    assert lower > 2**128 and N - 34 * H + 1 == 931135489
    print("anchor, union, attained", c, upper, lower)


if __name__ == "__main__":
    verify()
