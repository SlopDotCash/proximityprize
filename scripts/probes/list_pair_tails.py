"""Exact jet collision and translation bounds for list-pair-tails.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: list_pair_tails.py")

from fractions import Fraction as F
from itertools import pairwise

if __package__:
    from . import list_pair_products as base
else:
    import list_pair_products as base

# General and squarefree losses, with and without opposite-side selection.
GENERAL = (base.GAMMA, F("0.1777"), F("0.1557"))
SIMPLE = (F(1), F("0.1349"), F("0.1135"))
# Uniform factor, expansion bits, small-product threshold, perturbation
# degree and caps for constant shifts and for the indicated degree.
CASES = {
    2: ("0.19309", 124, "0.21", 629400, 41, 81),
    4: ("0.09197", 123, "0.15", 786480, 26, 51),
    8: ("0.02655", 121, "0.08", 387496, 26, 51),
    16: ("0.00027820", 114, "0.04", 73800, 42, 84),
}


def collisions(gamma, full, selected):
    base.certify("all jets", [full, -gamma, 2 + full, -gamma], 0, 1)
    base.certify("selected jets", [selected, selected - gamma, 3 - gamma, -1], 0, 1)


def factor(params, degree, union, credit, endpoints):
    """Final bin keeps all messages. Each earlier bin keeps at least half."""
    gamma, full, selected = params
    assert endpoints[0] == 0 and endpoints[-1] == 1000
    reciprocal = 0
    for lo, hi in pairwise(endpoints):
        assert lo < hi
        lower, upper = F(lo * degree, 1000), F(hi * degree, 1000)
        eta = full if hi == 1000 else selected
        c = (credit - (gamma - 1) * lower - eta * (upper - lower)) / (upper + union)
        assert c > 0
        reciprocal += (1 if hi == 1000 else 4) / c
    return 1 / reciprocal


def check(q, agreements):
    claim, bits, threshold, perturbation, constant_cap, cap = CASES[q]
    n = base.N
    degree = n // q - 1
    union = min(n, 2 * agreements)
    z = F(agreements, n)
    r = base.R
    assert (1 - r * (1 + z)) ** 2 >= 2 * r * z * (1 - r * z)
    credit = 2 * n * (z - r * z**2) ** 2
    endpoints = (0, 531, 821, 948, 1000) if q == 16 else (0, 1000)
    bound = factor(GENERAL, degree, union, credit, endpoints)
    remaining = base.B + 1 - n // agreements
    assert bound > F(claim) and F(claim) * remaining > 2**bits
    if q == 16:
        assert factor(SIMPLE, degree, union, credit, (0, 364, 1000)) > F("0.005946")

    t = min(z, F("0.1835"))
    assert 0 < t <= z < 1 and 1 - 6 * t + 3 * t**2 >= 0
    tangent = n * ((2 * t - t**2) ** 2 + 4 * (1 - t) * (2 * t - t**2) * (z - t))
    minimum = (tangent - 2 * union * F(threshold)) / 2
    assert 0 < minimum <= 2 * degree and 2 * degree // minimum == constant_cap
    mass = minimum * F(remaining, base.B + 1) ** 2
    overlap = F(perturbation, 2)
    assert 0 < perturbation <= degree and mass**2 > 2 * degree * overlap
    assert 2 * degree * (mass - overlap) // (mass**2 - 2 * degree * overlap) == cap
    print(q, agreements, "factor above", claim, "bits", bits, "caps", constant_cap, cap)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    assert base.N == 2**30 and base.B == 154095187621958656428822154526901524485
    assert base.GAMMA == F("1.13096") and base.R == F("0.2929")
    assert set(CASES) == {q for q, *_ in base.ROWS}
    base.scalar()
    collisions(*GENERAL)
    collisions(*SIMPLE)
    for q, errors, *_ in base.ROWS:
        check(q, base.N - errors)


if __name__ == "__main__":
    verify()
