#!/usr/bin/env python3
"""All-center list safety using individual contacts and a symmetric contact matrix."""
# SPDX-License-Identifier: MIT OR Apache-2.0
from argparse import ArgumentParser
from fractions import Fraction as F

N = 1 << 30
# Agreement numerator over 100,000, primary order, primary derivative cap,
# population divisor, first total degree requiring a linear-factor check,
# and upper bound on excess times 10,000.
CONFIG = {
    2: (70053, 17, 5, 400, 2, 9750),
    4: (48674, 12, 5, 128, 3, 9300),
    8: (33791, 10, 5, 64, 5, 8500),
    16: (23534, 9, 5, 32, 7, 7000),
}

# Each tuple contains (site price square root, derivative cap, base order,
# derivative penalty, leading coefficient penalty, inclusive upper weight).
BOARDS = {
    2: {
        2: [
            (150000, 20035, 157662, 8350, 657, 2634675658),
            (150000, 20035, 156348, 8350, 0, 2801631567),
            (150000, 20544, 154413, 7852, 0, 3655968271),
            (150000, 21053, 151719, 7322, 0, 4527531130),
            (20000, 2875, 19769, 902, 0, 5418017256),
            (150000, 25633, 136211, 5813, 0, 7276442259),
            (10000, 2251, 7258, 254, 0, 10574089885),
            (150000, 33267, 93375, 2521, 0, 12787202119),
        ],
        3: [
            (10000, 792, 8591, 237, 0, 5138524561),
            (10000, 894, 8326, 213, 0, 8952793194),
            (10000, 1335, 7283, 185, 0, 12787202119),
        ],
        4: [
            (40000, 2628, 29786, 572, 0, 8622706996),
            (40000, 3850, 28195, 582, 0, 12787202119),
        ],
        5: [
            (10000, 555, 6663, 96, 0, 11542179117),
            (40000, 4800, 24877, 501, 0, 12787202119),
        ],
    },
    4: {
        2: [
            (300000, 75696, 346879, 0, 56586, 1356497490),
            (300000, 68571, 320367, 24583, 3726, 1610318085),
            (300000, 69589, 312789, 24804, 0, 1839870232),
            (300000, 73660, 300726, 21825, 0, 2605039354),
            (10000, 2964, 8645, 515, 0, 4257969101),
            (10000, 2998, 6911, 278, 0, 6271597151),
        ],
        3: [
            (40000, 5750, 35192, 1577, 0, 3362096356),
            (10000, 1674, 7918, 285, 0, 6271597151),
        ],
        4: [
            (10000, 1030, 7609, 214, 0, 5246420830),
            (40000, 9278, 25773, 842, 0, 6271597151),
        ],
        5: [
            (10000, 1030, 6869, 166, 0, 6271597151),
        ],
    },
    8: {
        2: [
            (300000, 94017, 349403, 0, 64516, 784102513),
            (300000, 89946, 320759, 28389, 6172, 994794041),
            (300000, 93000, 307452, 28789, 0, 1291743697),
            (300000, 107250, 282112, 23589, 0, 1956811029),
            (10000, 3066, 8070, 432, 0, 3628280999),
        ],
        3: [
            (10000, 1844, 8992, 519, 0, 1870776673),
            (10000, 2794, 7669, 379, 0, 3628280999),
        ],
        4: [
            (10000, 1403, 7777, 288, 0, 3167819466),
            (40000, 11450, 26287, 1051, 0, 3628280999),
        ],
        5: [
            (40000, 6292, 28450, 1002, 0, 3628280999),
        ],
    },
    16: {
        2: [
            (300000, 104196, 349264, 0, 67940, 462721350),
            (300000, 104196, 319304, 29960, 8020, 640923377),
            (300000, 109285, 301015, 30338, 0, 963106451),
            (20000, 7489, 17314, 1256, 0, 1841770403),
            (300000, 126589, 202341, 10522, 0, 2274249608),
        ],
        3: [
            (10000, 2217, 9058, 600, 0, 1280865626),
            (10000, 3439, 7266, 382, 0, 2274249608),
        ],
        4: [
            (10000, 1878, 7857, 357, 0, 2189495187),
            (40000, 13757, 24896, 1049, 0, 2274249608),
        ],
        5: [
            (10000, 1810, 7150, 277, 0, 2274249608),
        ],
    },
}


def require(test, reason):
    if not test:
        raise AssertionError(reason)


def contact(r, h):
    """Local image dimension, independently summing the rank savings."""
    if r <= 0:
        return 0
    a = min(r // 2, h)
    savings = (a * (r - 1) * h - (r - 1 + 2 * h) * a * (a - 1) // 2
               + a * (a - 1) * (2 * a - 1) // 3)
    return (h + 1) * r * (r + 1) // 2 - savings


def primary(w, h, d):
    total = 0
    for i in range(h + 1):
        z = w - i * (d - 1)
        if z > 0:
            count = (z + d - 1) // d
            total += count * z - d * count * (count - 1) // 2
    return total


def smooth(w, h, d):
    """2d times the sum of the degree-row parabolas."""
    count = h + 1
    require(w >= h * (d - 1), "nonnegative rows")
    return (count * w * (w + d) - (d - 1) * (2 * w + d) * h * count // 2
            + (d - 1)**2 * h * count * (2 * h + 1) // 6)


def source(d, w, h, D, v):
    """8d times a lower bound on the source after subtracting multiples."""
    return 4 * (smooth(w, h, d) - smooth(w - D, h - v, d)) - (h - v + 1) * d * d


def nonlinear(q, v, d, t, P, degree, stock):
    lo = v * (d - 1)
    least = None
    for r, h, a, b, c, hi in BOARDS[q][v]:
        require(h >= v and min(a, b, c) >= 0 and lo <= hi < P, "board range")
        require(v * (b + c)**2 <= (h - v + 1) * (2 * (b + c) + 1), "concavity")
        for o in range(degree + v + 1):
            charge = max((o + 1) // 2, o - v)
            m = max(0, a - b * max(0, o - 1) - c * charge)
            require(contact(m, h) - contact(m - o, h - v) <= r * r, "site charge")
        for D in (lo, hi):
            w = a * t - b * (D - d + 1) - c * (D - v * (d - 1))
            require(w - D >= h * (d - 1), "global weight range")
            require(stock - degree * degree - degree > v * ((w - 1) // d) + h * degree,
                    "surviving population exceeds mixed resultant degree")
            surplus = source(d, w, h, D, v) - 8 * d * N * r * r
            require(surplus > 0, "secondary quotient source")
            least = surplus if least is None else min(least, surplus)
        lo = hi + 1
    require(lo == P and least is not None, "all nonlinear weights covered")
    return least


def mean_floor(d, t, D, r, h):
    base = contact(r, h) - contact(r, h - 1)
    jump = contact(r, h - 1) - contact(r - 1, h - 1)
    require(jump > 0, "positive order increment")
    return F(source(d, r * t, h, D, 1) - 8 * d * N * base, 8 * d * N * jump)


def plane(d, D, b):
    return F((b - 1) * D + b * (D - d + 1) - b * (b - 1) * d, N)


def linear(q, d, t, P, degree, b, M, limit):
    r = 200000
    lo, hi = b * d - 1, min(P - 1, (b + 1) * d - 2)
    if q == 4 and b == 3:
        lo = 57 * d // 16
        # At weight below lo, the number of exceptional base sites is at
        # most max(D-d+1,2D-4d+2). All others have at most three slopes.
        alpha = F(max(lo - d + 1, 2 * lo - 4 * d + 2), N)
        s, R = F(t, N), F(d, N)
        require(s * s > (R + (2 * s - R) / M) * (alpha + (1 - alpha) * F(3, 4)),
                "low cubic exceptional abscissas")
    require(lo <= hi, "valid linear weight range")
    require(M > (r * t - 1) // d + b * r, "linear quotient resultant")
    # Choose a single cap and integer tangent per closed weight interval.
    mid = (lo + hi) // 2
    h = max((r * i // 80 for i in range(1, 81)), key=lambda H: mean_floor(d, t, mid, r, H))
    ends = [(plane(d, D, b), mean_floor(d, t, D, r, h)) for D in (lo, hi)]
    excess, j = min((max(K + J * (J + 1) + 1 - 2 * J * z for K, z in ends), J)
                    for J in range(1, degree + 3))
    require(excess <= limit, f"linear excess at rate 1/{q} and degree {b}")
    return excess, b, j, h


def verify(q):
    s, r0, h0, divisor, first, scale = CONFIG[q]
    t, d = (N * s + 99999) // 100000, N // q - 1
    P = r0 * t
    degree = (P - 1) // (d - 1)
    stock = N // divisor
    gain = primary(P, h0, d) - N * contact(r0, h0)
    require(gain > 0 and h0 * stock + degree <= N, "primary and small factors")
    require(set(BOARDS[q]) == set(range(2, h0 + 1)), "every nonlinear degree checked")
    tests = [nonlinear(q, v, d, t, P, degree, stock) for v in BOARDS[q]]
    M = N - (h0 - 1) * stock - degree
    require(M > degree, "evaluation injectivity")
    B = first - 1
    require(M > max(B + (2 * B - 2) * d, F(N - d, t - d)), "small linear groups")
    J = F(scale, 10000)
    worst = max(linear(q, d, t, P, degree, b, M, J) for b in range(first, degree + 1))
    dim = (int(N * (1 + J)) + degree) // 2
    nullity = M - dim
    require(nullity > 1, "cofactor kernel")
    m = (M - 1) // (nullity - 1)
    split = 2 * m + 5 + 12 * m * degree
    require(nullity + 1 > split and 6 * d * M * M < 2**157, "moving branch and characteristic")
    require(t > F(N, M) + F(M - 1, M - 2) * d, "stationary branch")
    rows = sum(map(len, BOARDS[q].values()))
    print(f"1/{q} safe through {N - t:,} errors. Primary surplus {gain:,}, "
          f"{rows} nonlinear intervals, least scaled surplus {min(tests):,}.")
    print(f"  Linear degree {worst[1]} gives largest tested excess. "
          f"Rank <= {dim:,}, kernel >= {nullity:,}, degree <= {m:,}, split <= {split:,}.")


if __name__ == "__main__":
    ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    for rate in (2, 4, 8, 16):
        verify(rate)
