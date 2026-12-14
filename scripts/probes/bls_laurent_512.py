"""Verify the BLS order-512 Laurent cutoff with python-flint and a C++17 compiler."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: bls_laurent_512.py")


import json
import os
import subprocess
from fractions import Fraction as F
from math import comb, gcd, isqrt, prod
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import acb, arb, ctx, fmpz_mat

if __package__:
    from . import probe_mu256_joint_transfer as lattice
    from .bls_laurent_256 import BUDGET, N, P
    from .fourth_order_lists.sixteenth_coset_moments import moments
else:
    import probe_mu256_joint_transfer as lattice
    from bls_laurent_256 import BUDGET, N, P
    from fourth_order_lists.sixteenth_coset_moments import moments

H = N // 512
T = F(41, 250)
ENERGY = 12709
BASE = F(10133, 10000)


def field(logs):
    """Check primality, primitive generator, logarithms and unit expansions."""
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
        2508409: 1,
        2529403: 1,
    }
    assert prod(q**e for q, e in factors.items()) == P - 1 and pow(7, P - 1, P) == 1
    for q in factors:
        assert all(q % i for i in range(2, isqrt(q) + 1))
        assert gcd(pow(7, (P - 1) // q, P) - 1, P) == 1
    mod = (P - 1) // 512
    z = pow(7, mod, P)
    assert P % N == 1 and pow(z, 256, P) == P - 1
    assert len(logs) == 128
    for j, e in zip(range(1, 256, 2), logs, strict=True):
        assert pow(7, e, P) == (1 - pow(z, j, P)) % P
    rows = lattice.exponent_rows(512)
    for j in range(1, 512):
        exponent = sum(a * r[j] for a, r in zip(logs, rows, strict=True))
        assert pow(7, 512 * exponent, P) == pow(1 - pow(z, j, P), 512, P)
    return rows


def forests(binary):
    """Verify both complete kernel bases by their indices and exhaust radius squared 80."""
    cert = json.loads(Path(__file__).with_suffix(".json").read_text())
    logs = cert["logs"]
    rows = field(logs)
    mod = (P - 1) // 512
    covered = set()
    for a in (1, 3):
        keep = [i for i in range(128) if (2 * i + 1) % 8 in (a, 8 - a)]
        cols = [j for j in range(1, 512) if j % 128 and any(rows[i][j] for i in keep)]
        assert len(keep) == 64 and len(cols) == 254 and not covered.intersection(cols)
        covered.update(cols)
        assert all(not r[j] for i, r in enumerate(rows) if i not in keep for j in cols)
        mat = fmpz_mat([[rows[i][j] for j in cols] for i in keep])
        chars = [logs[i] for i in keep]
        basis = fmpz_mat(cert[str(a)])
        assert basis.ncols() == basis.nrows() == 64
        assert abs(int(basis.det())) == mod // gcd(mod, *chars)
        for row in basis.tolist():
            assert sum(x * int(v) for x, v in zip(chars, row, strict=True)) % mod == 0
        metric = (mat * mat.transpose()).inv()
        gram, scale = (basis * metric * basis.transpose()).numer_denom()
        assert scale > 0
        data = lattice.outer_bound(gram, scale, 80)
        result = subprocess.run(
            [binary],
            input=" ".join(map(str, data)),
            text=True,
            capture_output=True,
            check=True,
        )
        nodes, hit = map(int, result.stdout.split())
        assert nodes > 0 and hit == 0
        print("tree", a, "nodes", nodes, "nonzero", hit, flush=True)
    assert covered == set(range(1, 512)) - {128, 256, 384}


def energy():
    """Enclose the weighted collision mass for one full tree by character averaging."""
    with ctx.workprec(120):
        t = arb(T.numerator) / T.denominator
        roots = [acb(0, arb.pi() * j / 256).exp() for j in range(512)]
        total = acb(0)
        for s in range(16):
            x = t * roots[32 * s]
            values = [{0: acb(1)} for _ in range(512)]
            for depth in range(1, 8):
                a = 1 << (depth - 1)
                bound = 2 * min(depth, 7 - depth)
                new = []
                for j, left in enumerate(values):
                    u = roots[j * (256 - a) % 512]
                    occ = [acb(1), x * (1 + u), x * x * u]
                    pairs = {
                        d: sum(
                            occ[i] * occ[i - d].conjugate()
                            for i in range(3)
                            if 0 <= i - d <= 2
                        )
                        for d in range(-2, 3)
                    }
                    right = values[j * (1 + 512 // a) % 512]
                    children = {i: y * right[i] for i, y in left.items()}
                    new.append(
                        {
                            v: sum(
                                pairs[d] * children[v - d]
                                for d in pairs
                                if v - d in children
                            )
                            for v in range(-bound, bound + 1)
                        }
                    )
                values = new
            total += sum(col[0] for col in values)
        mass = total / (16 * 512)
        assert 12708 < mass.real < ENERGY and mass.imag.contains(0)
        print("collision energy", mass, flush=True)


def anchor(m):
    assert 0 <= m <= 40
    return ENERGY * (1 + T) ** 3 / T**m


def population():
    assert 1 < BASE and BASE**2 < 1 + T * T
    best, j = max((i / BASE ** max(0, i - 1), i) for i in range(513))
    price = 512 * 1024 + H * best + F(N, 1025)
    assert j == 76 and int(price) == 60740305 and 512 * N // H < price
    low = [int(price * anchor(m)) for m in range(34)]
    assert low[33] == 98992048248566922863413026673020892086
    assert sum(low) == 118411540967185314429919888126029732758
    assert 249**32 < P < 250**32 and 512**16 < P
    plain = moments(144, 1000)[0] + 1
    square = moments(141, 1000)[2] + 1
    assert all(plain * F(144, 1000) ** (34 - m) < low[m] for m in range(34))
    mid = [
        int((plain if m < 36 else square) * F(1000, 144 if m < 36 else 141) ** (m - 34))
        for m in range(34, 38)
    ]
    assert 188**64 < P**2 and 94**32 < P
    y = F(7, 25)
    pair = (1 + y * y) ** 4 + 2 * y**4
    high = [int(pair**64 / y**m) for m in range(38, 48)]
    for a in range(16):
        for i in range(4):
            assert sum(j % (2 << i) == 1 << i for j in range(a, a + 16)) == 8 >> i
            assert (1024 >> i) ** (128 >> i) < P ** (8 >> i)
    sizes = low + mid + high + [2**32] * 465
    assert len(sizes) == 513 and min(sizes) > 1
    upper = sum(sizes)
    assert upper == 128142144397587821924948779967390922412 < BUDGET
    assert int(512 * anchor(34)) == 5088027477196955106491947729353815
    extra = sum(int((512 if m <= 38 else 1) * anchor(m)) for m in range(41))
    assert upper + extra == 137149995563929156756913504417277443111 < BUDGET
    lower = (comb(511, 33) + 511) // 512
    assert lower == 18679422690717907147973692250371285634721582691282 > BUDGET
    assert N - 34 * H + 1 == 1002438657
    print("anchor 33, price, size 33", int(anchor(33)), int(price), low[33])
    print("Laurent, with extra grid poles, attained", upper, upper + extra, lower)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    with TemporaryDirectory() as tmp:
        source = Path(lattice.__file__).with_suffix(".cpp")
        binary = Path(tmp) / "search"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-O3",
                "-std=c++17",
                str(source),
                "-o",
                binary,
            ],
            check=True,
        )
        forests(binary)
    energy()
    population()


if __name__ == "__main__":
    verify()
