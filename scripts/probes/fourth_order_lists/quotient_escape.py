"""Half-rate quotient-message ceilings and order-512 obstruction. See quotient-escape.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: quotient_escape.py")


import json
import os
import subprocess
import sys
from math import comb, gcd, isqrt, prod
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from flint import fmpz_mat
from fpylll import FPLLL

PROBES = Path(__file__).resolve().parents[1]
POLES = PROBES / "sponsor_ceilings"
# The palette tail imports pole_palette as a standalone script.
with patch.object(sys, "path", [str(PROBES), str(POLES), *sys.path]):
    import bls_laurent_512 as field
    import pole_derivative
    import pole_palette
    import pole_palette_tail
    import probe_bls_opposite_separation as opposite
    import probe_mu256_joint_transfer as lattice

P, H = field.P, 2**22
PRIMES = ((65497, 240), (118897, 238))


def compile_checker(source, directory):
    binary = Path(directory) / source.stem
    subprocess.run(
        [os.environ.get("CXX", "c++"), "-O3", "-std=c++17", source, "-o", binary],
        check=True,
    )
    return binary


def bls_logs():
    logs = json.loads((PROBES / "bls_laurent_512.json").read_text())["logs"]
    field.field(logs)
    ell = [
        (logs[i] + logs[-1 - i] + (2 * i + 1) * ((P - 1) // 512)) % (P - 1)
        for i in range(64)
    ]
    return ell


def smooth_logs(a, e):
    """Extract the binary digits of each logarithm and look up its odd part."""
    p = (a << e) + 1
    assert P < p < 2**256 and e >= 30 and all(a % i for i in range(2, isqrt(a) + 1))
    assert pow(3, p - 1, p) == 1 and all(
        gcd(pow(3, (p - 1) // q, p) - 1, p) == 1 for q in (2, a)
    )
    table = {pow(3, j << e, p): j for j in range(a)}
    inverses = [pow(3, -(1 << j), p) for j in range(e)]
    z = pow(3, (p - 1) // 256, p)
    logs = []
    for i in range(1, 128, 2):
        x = (1 - pow(z, i, p)) % p
        u = 0
        for j, v in enumerate(inverses):
            bit = pow(x, (p - 1) >> (j + 1), p)
            assert bit in (1, p - 1)
            if bit == p - 1:
                x = x * v % p
                u += 1 << j
        logs.append(u + (table[x] << e))
    return logs


def profile(binary, p, g, ell):
    z = pow(g, (p - 1) // 256, p)
    leaves = range(1, 128, 2)
    assert all(
        pow(g, e, p) == (1 - pow(z, j, p)) % p for j, e in zip(leaves, ell, strict=True)
    )
    rows = [row[1:128] for row in lattice.exponent_rows(256)]
    for j, row in zip(leaves, rows, strict=True):
        assert sum(row) == 7 and row[j - 1] == 1
        assert all(
            row[a - 1] == row[a // 2 - 1] + row[127 - a // 2] for a in range(2, 128, 2)
        )
    logs = [0]
    for j, col in enumerate(zip(*rows, strict=True), 1):
        e = sum(a * x for a, x in zip(ell, col, strict=True))
        assert pow(g, 256 * e, p) == pow(1 - pow(z, j, p), 256, p)
        logs.append(e)
    a = fmpz_mat(rows)
    basis = lattice.kernel_basis(ell, (p - 1) // 256)
    gram, scale = (basis * (a * a.transpose()).inv() * basis.transpose()).numer_denom()
    exclude(binary, gram, scale, 135)
    if p != P:
        values = [logs[128 - j] - logs[j] for j in range(2, 64, 2)]
        b = lattice.kernel_basis(values, (p - 1) // 256)
        exclude(binary, b * b.transpose(), 1, 31 * 4**2, 20)
        derivative(binary, p, z)


def derivative(binary, p, z):
    def vector(j):
        if j % 2:
            return [64 * int(j == r) for r in range(1, 128, 2)]
        diff = [
            x - y for x, y in zip(vector(j // 2), vector(128 - j // 2), strict=True)
        ]
        assert all(x % 2 == 0 for x in diff)
        return [x // 2 for x in diff]

    roots = [pow(z, j, p) for j in range(1, 128)]
    cot = [(1 + x) * pow(1 - x, -1, p) % p for x in roots]

    def evaluate(row):
        return sum(int(v) * u for v, u in zip(row, cot[::2], strict=True)) % p

    matrix = fmpz_mat([vector(j) for j in range(1, 128)])
    assert all(
        evaluate(row) == 64 * u % p for row, u in zip(matrix.tolist(), cot, strict=True)
    )
    span = fmpz_mat(matrix.hnf().tolist()[:64])
    assert (matrix * span.inv()).numer_denom()[1] == 1
    basis = lattice.kernel_basis([evaluate(row) for row in span.tolist()], p) * span
    exclude(binary, basis * basis.transpose(), 64**2, 128)


def exclude(binary, gram, scale, radius, block=32):
    assert scale > 0
    with FPLLL.precision(512):
        reduced = lattice.short_basis(gram, block)
    data = lattice.outer_bound(reduced, scale, radius)
    least = min(data[3 : 3 + gram.nrows()])
    if least > radius * 1024:
        print("Gram floor", least // 1024, "radius squared", radius, flush=True)
        return
    proc = subprocess.run(
        [binary],
        input=" ".join(map(str, data)),
        text=True,
        capture_output=True,
        check=True,
    )
    nodes, hit = map(int, proc.stdout.split())
    assert nodes > 0 and hit == 0
    print("squared radius, nodes, hits", radius, nodes, hit, flush=True)


def masks():
    f = {0: 1}
    for level in range(1, 8):
        f = {
            a: sum(f.get(a - i, 0) ** 2 for i in range(3)) for a in range(2 * level + 1)
        }
    assert max(f.values()) == 10206486516250019296066673
    assert 127**2 * 65 < 256 * 64 * 64
    return max(f.values())


def fourier():
    """Round upward in the product at each nontrivial character."""
    unit = 2**64

    def root(x):
        v = isqrt(x)
        return v + (v * v < x)

    def cosine(j):
        if j > 128:
            return cosine(256 - j)
        if j > 64:
            lo, hi = cosine(128 - j)
            return -hi, -lo
        if j == 0:
            return unit, unit
        if j == 64:
            return 0, 0
        lo, hi = cosine(2 * j)
        return isqrt((unit + lo) * unit // 2), root((unit + hi) * unit // 2)

    factors = [max(unit, root(2 * (unit + cosine(j)[1]) * unit)) for j in range(256)]
    total = sum(
        prod(factors[(b * j + 128 * c) % 256] for j in range(1, 128))
        for b in range(256)
        for c in range(2)
        if b or c
    )
    denom = 512 * unit**127
    error = (total + denom - 1) // denom
    assert error == 827888100757795642
    return error


def population():
    caps = pole_palette_tail.population_caps(6, 130, 7)
    tail = max(caps[i] for i in (6, 7, 8))
    patterns = max(
        pole_palette_tail.population_caps(6, 130, 7, oriented=False).values()
    )
    hist = pole_palette.histogram(6, 5, 130, 7)
    err = fourier()
    m = masks()
    assert tail == 372530555104058235897641154300542976 and patterns == 159868837758

    def bounds(budget, orientations, reserve):
        k, n = pole_palette.best(hist, 256 * budget)
        gain = H // (2 * k)
        labels = H // (gain + 1)
        assert n > 256 * budget and labels < 2 * k
        left, mass = labels, 0
        for w, count in sorted(hist.items(), reverse=True):
            assert w > tail
            use = min(2 * count, left)
            mass += use * w
            left -= use
            if not left:
                break
        assert left == 0
        upper = (
            mass // 512
            + labels * patterns * err
            + orientations * m * (H + 255 * labels)
            + reserve
        )
        return gain, 125 * H + 1 - gain, upper, (n - 1) // 256, k, labels

    for p in [P, *[(a << e) + 1 for a, e in PRIMES]]:
        budget = p // 2**128
        row = bounds(budget, 64, 0)
        print("explicit", budget, row, flush=True)
        assert row[2] <= budget <= row[3]
    for budget in (2**128 - 1, 2**127 - 1, 118897 << 110, P // 2**128):
        row = bounds(budget, 1, 2**110)
        print("generic", row, flush=True)
        assert row[2] <= budget <= row[3]


def exceptions():
    # Odd cotangents in the power basis, reduced using zeta^128 = -1.
    powers = []
    for j in range(1, 128, 2):
        row = [0] * 128
        for t in range(1, 128):
            q, r = divmod(t * j, 128)
            row[r] += (-1) ** q
        powers.append(row)
    assert pole_derivative.positive_minors(pole_derivative.gram(powers)) > 0

    # Formal chord profiles and cotangent sums.
    u, c, v, i = 3, 3, 2, 2
    for _ in range(6):
        u, v = 3 * u * u - 2 * v * v, 2 * u * u - v * v
        c, i = 3 * c * c - i * i, 2 * c * c
    assert 2 ** (259 * 128) < 2 ** (131 * 254) and 2 ** (497 * 128) < 2 ** (251 * 254)
    assert (127**2) ** 128 < 2 ** (8 * 254)
    simple = (130 * 129 * u + 250 * 9**31 + 7 * c) // 128
    assert simple < 2**179

    # All real projections through cost 88, both parities.
    counts = [1] + [0] * 88
    for _ in range(127):
        counts = [
            sum(
                counts[t - j * j] * (1 if j == 0 else 2) for j in range(4) if j * j <= t
            )
            for t in range(89)
        ]

    def prefix(t):
        return sum(sum(counts[: t + 1 - 2 * j * j]) * (2 if j else 1) for j in range(3))

    assert 176**64 < 2**508 and 88**128 < 2 ** (4 * 254)
    symmetric = 3 * 512 * 25 * sum(comb(128, j) * 2**j for j in range(45))
    projected = (prefix(88) + prefix(87) - 2) // (128 * 512)
    wide = sum(
        comb(254, w) * 2**w * comb(254 - w, (t - w) // 2) * (512 if t == 259 else 1)
        for t in (259, 260)
        for w in range(243, 255)
        if (t - w) % 2 == 0
    )
    assert 260**128 < 2 ** (5 * 254)
    many = 4 * wide // (256 * 2**110)
    print("exceptions", simple, symmetric, projected, many, flush=True)
    assert many < 2**206 and simple + symmetric + projected + many < 2**208


def replay():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert P == pole_derivative.P == opposite.P == pole_palette.BLS
    assert 126 + (4 - 1) ** 2 == 135
    assert 15**128 < P**2 and 5 * 2 * 126**127 < 4 * 127**127 and 16**128 < 5 * P**2
    exceptions()
    with TemporaryDirectory() as tmp:
        binary = compile_checker(PROBES / "probe_mu256_joint_transfer.cpp", tmp)
        profile(binary, P, 7, bls_logs())
        pole_derivative.check_kernel(
            compile_checker(POLES / "pole_derivative.cpp", tmp)
        )
        data = json.loads((PROBES / "bls_opposite_units.json").read_text())
        opposite.check_logs(data["logs"])
        opposite.check_basis(31, data["basis31"], data["logs"])
        for a, e in PRIMES:
            print("smooth", a, e, flush=True)
            profile(binary, (a << e) + 1, 3, smooth_logs(a, e))
    population()


if __name__ == "__main__":
    replay()
