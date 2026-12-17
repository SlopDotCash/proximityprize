"""Verify the named cubic inverse and the order-256 projection.

See docs/research/proximity-gap/named-cubic-inverse.md. Requires python-flint,
fpylll, cysignals and a C++17 compiler. Use assertions.
"""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: named_cubic_inverse.py")


import json
import os
import subprocess
import sys
import tempfile
from math import isqrt, prod
from pathlib import Path

from flint import fmpz_mat

if __package__:
    from .. import probe_mu128_unit_ellipsoid as anchor
    from .. import probe_mu256_joint_transfer as joint
else:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
    import probe_mu128_unit_ellipsoid as anchor
    import probe_mu256_joint_transfer as joint

PROBES = Path(__file__).resolve().parents[1]
ODDS = range(1, 64, 2)


class Cubic:
    """Use pairs representing a+bω in the inert case, scalars (a,0) otherwise."""

    one = (1, 0)

    def __init__(self, field):
        p = self.p = field["prime"]
        if p % 3 == 2:
            self.omega = (0, 1)
            self.generator = self.power((11, 1), p - 1)
            self.order = p + 1
            self.small = (2, 3**5, 29, 543539, 1302163)
            self.large = 314389970096827
        else:
            g = field["generator"]
            self.omega = (pow(g, (p - 1) // 3, p), 0)
            self.generator = (g, 0)
            self.order = p - 1
            self.small = (2**30, 3, 5**2, 7, 71)
            self.large = 202172094073993
        assert self.omega != self.one and self.power(self.omega, 3) == self.one
        self.modulus = prod(self.small) * self.large
        assert (
            self.order % self.modulus == 0
            and self.power(self.generator, self.order) == self.one
        )
        primes = (
            (2, 3, 29, 543539, 1302163, self.large)
            if p % 3 == 2
            else (2, 3, 5, 7, 71, self.large)
        )
        remaining = self.modulus
        for q in primes:
            if q in anchor.FACTOR_TABLE:
                anchor.certify_prime(q)
            else:
                assert all(q % i for i in range(2, isqrt(q) + 1))
            assert self.power(self.generator, self.order // q) != self.one
            while remaining % q == 0:
                remaining //= q
        assert remaining == 1

    def mul(self, x, y):
        a, b = x
        c, d = y
        return ((a * c - b * d) % self.p, (a * d + b * c - b * d) % self.p)

    def power(self, x, e):
        if e < 0:
            a, b = x
            d = pow(a * a - a * b + b * b, -1, self.p)
            x = ((a - b) * d % self.p, -b * d % self.p)
            e = -e
        out = self.one
        while e:
            if e & 1:
                out = self.mul(out, x)
            x = self.mul(x, x)
            e //= 2
        return out

    def ratio(self, x, paths):
        a, b = self.omega
        den = (1 - a * x, -b * x) if paths else (a + x, b)
        return self.mul((a - x, b), self.power(den, -1))

    def check_logs(self, values, logs, modulus):
        assert self.modulus % modulus == 0
        scale = self.order // modulus
        for x, e in zip(values, logs, strict=True):
            assert self.power(x, scale) == self.power(self.generator, e * scale)


def integer_coordinates(mu, lengths, radius):
    """Gram determinants clear the denominators in exact backward enumeration."""
    n = len(lengths)
    det = [1]
    for length in lengths:
        d = det[-1] * length
        assert d.denominator == 1 and d > 0
        det.append(d.numerator)
    weights = [[int(mu[j][i] * det[i + 1]) for j in range(i + 1, n)] for i in range(n)]
    assert all(
        w == mu[j][i] * det[i + 1]
        for i, row in enumerate(weights)
        for j, w in enumerate(row, i + 1)
    )
    x = [0] * n

    def visit(i, budget):
        if i < 0:
            yield tuple(x)
            return
        offset = sum(a * b for a, b in zip(weights[i], x[i + 1 :], strict=True) if b)
        divisor = det[i + 1]
        scaled = budget * det[i]
        span = isqrt(scaled)
        for value in range(
            -((span + offset) // divisor), (span - offset) // divisor + 1
        ):
            x[i] = value
            rest = scaled - (value * divisor + offset) ** 2
            assert rest >= 0 and rest % divisor == 0
            yield from visit(i - 1, rest // divisor)

    # D w = 2d. The radius supplied by check_ellipsoid is for w.
    assert radius % 4 == 0
    yield from visit(n - 1, radius // 4 * det[n])


def verify_paths(field, cubic, logs):
    p, z = field["prime"], field["root"]
    ratios = [cubic.ratio(pow(z, r, p), True) for r in ODDS]
    cubic.check_logs(ratios, logs, cubic.modulus)
    matrix = fmpz_mat(
        [
            [
                sum(
                    int(((-2) ** i * r) % 128 == j) - int((-((-2) ** i) * r) % 128 == j)
                    for i in range(6)
                )
                for j in range(1, 128)
            ]
            for r in ODDS
        ]
    )
    assert all(matrix[i, 2 * j] == int(i == j) for i in range(32) for j in range(32))

    def reject(candidate):
        result = cubic.one
        for value, power in zip(ratios, candidate, strict=True):
            result = cubic.mul(result, cubic.power(value, power))
        return result != cubic.one

    counts = []
    for reverse in (False, True):
        assert anchor.run_field(field, [], 127, reverse, True) == [1]
        for radius in (72, 126):
            counts.append(
                anchor.check_ellipsoid(
                    matrix,
                    logs,
                    cubic.modulus,
                    radius,
                    reverse,
                    "signed paths",
                    reject_candidate=reject,
                    enumerate_coordinates=integer_coordinates,
                )
            )
    assert counts[:2] == counts[2:]
    return counts[:2]


def verify_ball(binary, additive, prime, logs, modulus, radius):
    basis = anchor.kernel_basis(additive, prime)
    transformed = [
        sum(int(x) * y for x, y in zip(row, logs, strict=True))
        for row in basis.tolist()
    ]
    basis = anchor.kernel_basis(transformed, modulus) * basis
    gram = joint.short_basis(basis * basis.transpose(), 24)
    data = " ".join(map(str, joint.outer_bound(gram, 1, radius)))
    nodes, hit = map(
        int, subprocess.check_output([binary], input=data, text=True).split()
    )
    assert nodes > 0 and hit == 0
    return nodes


def verify_projection(field, cubic, certificate, binary):
    p, g, z = field["prime"], field["generator"], field["root"]
    modulus = p - 1 if p % 3 == 2 else cubic.modulus
    logs = certificate["u"]
    assert len(logs) == 64 and modulus % 2 == 0
    scale = (p - 1) // modulus
    for j, e in enumerate(logs):
        x = pow(z, j, p)
        value = (1 + x + x * x) * pow(1 - x + x * x, -1, p) % p
        assert pow(g, e * scale, p) == pow(value, scale, p)
    additive = [pow(z, j, p) + pow(z, -j, p) for j in range(64)]
    # The omitted fixed-class factor is (-1)^sum(u).
    corrected = [e + modulus // 2 for e in logs]
    u = verify_ball(binary, additive, p, corrected, modulus, 576)

    def c(j):
        return cubic.ratio(pow(z, j, p), False)

    sites = range(1, 65)
    values = [cubic.mul(c(j), cubic.power(c(-j), -1)) for j in sites]
    assert values[-1] == cubic.power(c(64), 2)
    logs = certificate["v"]
    modulus = prod(cubic.small)
    cubic.check_logs(values, logs, modulus)
    additive = [pow(z, j, p) - pow(z, -j, p) for j in sites]
    v = verify_ball(binary, additive, p, logs, modulus, 144)
    return u, v


def check_example(field):
    """The projected constraints alone admit this order-512 pattern."""
    a, b = {2, 6, 10, 38, 42, 46}, {14, 18, 22, 26, 30, 34}

    def children(nodes):
        return {j for j in range(1, 128) if -2 * j % 128 in nodes}

    common = set(sorted(set(range(1, 128)) - a - b - children(a) - children(b))[:18])
    u = common | a | children(b)
    v = common | b | children(a)
    assert sum(a) == sum(b) and len(u) == len(v) == 36 and u & v == common
    sites = {j + 128 * k for j in common for k in range(4)}
    sites.update(j + 128 * k for j in u ^ v for k in range(2))
    assert len(sites) == 144 and sum(sites) % 512 == 4 * sum(u) % 512 == 400
    assert [len(sites - {(j + 128 * k) % 512 for j in sites}) for k in range(1, 4)] == [
        36,
        72,
        36,
    ]
    for j in range(128):
        assert sum(j + 256 * k in sites for k in range(2)) == sum(
            j + 128 + 256 * k in sites for k in range(2)
        )
        assert sum(j + 128 * k in sites for k in range(4)) == 2 * ((j in u) + (j in v))
    p = field["prime"]
    z = pow(field["generator"], (p - 1) // 512, p)
    assert pow(z, 4, p) == field["root"]

    def remainder(points):
        # Multiply modulo Y^4-Y, with coefficients in ascending order.
        a, b, c, d = 1, 0, 0, 0
        for j in points:
            x = pow(z, 4 * j, p)
            a, b, c, d = (
                -x * a % p,
                (a + d - x * b) % p,
                (b - x * c) % p,
                (c - x * d) % p,
            )
        return a, b, c, d

    assert remainder(u) == remainder(v)
    assert remainder(sites) == remainder(list(u) * 4)
    moment = sum(pow(z, j, p) for j in sites) % p
    assert moment
    return moment


def main():
    h = 2**23
    agreements = 37 * h - 1
    assert agreements == 310378495 and 128 * h - agreements == 763363329
    certs = json.loads(Path(__file__).with_suffix(".json").read_text())
    fields = json.loads((PROBES / "mu128_unit_logs.json").read_text())
    bigger = joint.verify_fields(PROBES / "mu256_unit_logs.json")
    source = Path(joint.__file__).with_suffix(".cpp")
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "enumerate"
        subprocess.run(
            [os.environ.get("CXX", "c++"), "-O3", "-std=c++17", source, "-o", binary],
            check=True,
        )
        for field, large, cert in zip(fields, bigger, certs, strict=True):
            p = field["prime"]
            assert p == large["prime"] and large["root"] ** 2 % p == field["root"]
            assert 30**128 < p**4 < 32**128
            print("example first moment", check_example(field), flush=True)
            cubic = Cubic(field)
            print("prime", p, "modulus", cubic.modulus, flush=True)
            print("signed paths", verify_paths(field, cubic, cert["paths"]), flush=True)
            print(
                "projection nodes",
                verify_projection(large, cubic, cert, binary),
                flush=True,
            )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
