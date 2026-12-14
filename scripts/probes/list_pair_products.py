"""Rational interval and population checks for list-pair-products.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: list_pair_products.py")


from fractions import Fraction as F
from math import comb, isqrt

if __package__:
    from .fourth_order_lists.list_power_classes import ROWS, B, N
else:
    from fourth_order_lists.list_power_classes import ROWS, B, N

R = F(2929, 10000)
EPS = F(13096, 100000)
GAMMA = 1 + EPS
ALL = F(2995, 10000)
SELECTED = F(2324, 10000)
# Right endpoints in thousandths of D, product factor and expansion bits.
CASES = {
    2: ((1000,), "0.15249", 124),
    4: ((1000,), "0.05240", 122),
    8: ((578, 1000), "0.006049", 119),
    16: ((279, 506, 673, 790, 870, 924, 960, 984, 1000), "0.000081", 113),
}


def certify(name, coefficients, left, right):
    """Lower bound a power-basis polynomial by Bernstein coefficients on each panel."""
    degree = len(coefficients) - 1
    width = F(right - left, 128)
    least = None
    for panel in range(128):
        origin = left + panel * width
        powers = [
            width**j
            * sum(
                coefficients[k] * comb(k, j) * origin ** (k - j)
                for k in range(j, degree + 1)
            )
            for j in range(degree + 1)
        ]
        for i in range(degree + 1):
            value = sum(
                powers[j] * F(comb(i, j), comb(degree, j)) for j in range(i + 1)
            )
            assert value >= 0, (name, panel, i, value)
            least = value if least is None else min(least, value)
    print(name, "least Bernstein coefficient", least)


def scalar():
    a, b, theta, k = F(282, 1000), F(1, 20), F(182, 1000), F(26, 10000)
    c = (a + b) ** 2 - a * a
    C = (1 - a * a - 2 * a + c / 2) / 2
    assert 2 * a - c / 2 > a * a
    upper = F(3900, 10**6)
    lower = F(4130, 10**6)
    assert lower - upper >= k * k / c
    certify("first half", [upper, EPS - a * a + k, -C, 0, F(1, 4)], theta, 1)
    certify("second half", [-lower, EPS - a * a - k, b - C, 0, F(1, 4)], theta, 1)
    certify("tail", [EPS - a * a - c, b + c / 2 - C, 0, F(1, 4)], 0, theta)


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            result[i + j] += x * y
    return result


def degree_tails():
    third = F(1, 3)
    base = [ALL, -GAMMA, 1]
    certify("small tails", base, 0, third)
    p = [F(1, 2), -1, F(3, 2)]
    complement = [1 - p[0], -p[1], -p[2]]
    delta = [0, -p[0], 1 - p[1], -p[2]]
    first = multiply(base, multiply(p, complement))
    second = multiply(delta, delta)
    certify(
        "large tails", [x + y for x, y in zip(first, second, strict=True)], third, 1
    )
    certify("no cancellation", [SELECTED, SELECTED - GAMMA, 2 - GAMMA], 0, 1)


def without_selection(coefficients):
    scale = 10**12
    roots = [F(1 + isqrt(scale**2 // c), scale) for c in coefficients]
    assert all(r * r * c > 1 for r, c in zip(roots, coefficients, strict=True))
    return 1 / sum(roots) ** 2


def check(q, agreements):
    ends, claim, bits = CASES[q]
    d = N // q - 1
    z = F(agreements, N)
    assert 0 < z < 1 and 1 - 2 * R > 0
    assert (1 - R * (1 + z)) ** 2 >= 2 * R * z * (1 - R * z)
    credit = 2 * N * (z - R * z * z) ** 2
    eta = SELECTED if q == 16 else ALL
    coefficients = []
    assert ends[-1] == 1000
    for lo, hi in zip((0, *ends[:-1]), ends, strict=True):
        assert lo < hi
        lower, upper = F(lo * d, 1000), F(hi * d, 1000)
        coeff = (credit - EPS * lower - eta * (upper - lower)) / (
            upper + min(N, 2 * agreements)
        )
        assert coeff > 0
        coefficients.append(coeff)
    if q == 16:
        bound = 1 / (4 * sum(1 / c for c in coefficients))
        simple = [
            (credit - F((hi - lo) * d, 400)) / (F(hi * d, 100) + min(N, 2 * agreements))
            for lo, hi in ((0, 33), (33, 66), (66, 100))
        ]
        assert without_selection(simple) > F("0.002087")
    else:
        bound = without_selection(coefficients)
    assert bound > F(claim) and F(claim) * (B + 1 - N // agreements) > 2**bits
    union = 2 * agreements - d
    limit = (union**2 - 1) // N
    assert 0 < union < N and N * limit < union**2 <= N * (limit + 1)
    print(
        q,
        agreements,
        "factor above",
        claim,
        "bits",
        bits,
        "union",
        union,
        "degree ceiling",
        limit,
    )


def scalar_example(weights):
    """Direct conditional resampling and an independent overlap identity check."""
    law = {i - len(weights) // 2: p for i, p in enumerate(weights)}
    mean = sum(abs(i) * p for i, p in law.items())
    groups = {}
    for x, p in law.items():
        for y, q in law.items():
            overlap = min(abs(x), abs(y))
            groups.setdefault(x + y, []).append(
                (x, p * q, overlap if x * y > 0 else 0, overlap if x * y < 0 else 0)
            )
    distance = F(0)
    for pairs in groups.values():
        direct = identity = 0
        for x, p, l1, r1 in pairs:
            for y, q, l2, r2 in pairs:
                direct += p * q * abs(x - y)
                identity += p * q * (abs(x) + r1 - min(l1, l2) - min(r1, r2))
        assert direct == identity
        distance += F(direct, sum(p for _, p, _, _ in pairs))
    return distance / (mean * sum(weights))


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    assert N == 2**30 and B == 154095187621958656428822154526901524485
    assert 0 < R < 1 and 2 * (1 - R) ** 2 < 1
    scalar()
    degree_tails()
    assert {q for q, *_ in ROWS} == CASES.keys()
    for q, errors, *_ in ROWS:
        check(q, N - errors)
    assert scalar_example([1, 2, 8, 2, 1]) == F(48329, 46620)
    weights = [
        14536,
        3517,
        2227,
        1416,
        913,
        600,
        402,
        274,
        188,
        131,
        92,
        65,
        46,
        33,
        23,
        17,
        12,
        9,
        6,
        4,
        4,
        2,
        1,
        2,
        2,
    ]
    law = weights[:0:-1] + weights
    assert sum(law) == 34508
    ratio = scalar_example(law)
    assert F("1.095856") < ratio < F("1.095857") < GAMMA
    print("scalar example ratio above 1.095856")


if __name__ == "__main__":
    verify()
