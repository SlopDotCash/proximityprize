"""Check the thresholds and small-field multiplier counts in puncture-transfer.md."""

import argparse
from fractions import Fraction
from itertools import product
from math import comb

P, N = 2**128, 2**30
BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
RATES = (2, 4, 8, 16)
FAILURES = (520093693, 792723457, 926941185, 1000341505)
# Each entry gives deletion and higher dimension constants, respectively.
EXPECTED = {
    "smooth": [
        (125698046, 125698046),
        (97443840, 97443841),
        (57073664, 57073665),
        (31045632, 31045633),
    ],
    "all": [
        (134217728, 134217728),
        (100663296, 100663296),
        (58720256, 58720256),
        (31457280, 31457280),
    ],
}


def check(condition, context):
    if not condition:
        raise ArithmeticError(context)


def thresholds():
    """Verify every rational inequality used by the two transfer cases."""
    for pos, (rate, fail) in enumerate(zip(RATES, FAILURES)):
        k = N // rate
        check(k >= 128 and N - 1 - k >= 128 and comb(256, 128) > P + N, rate)
        for tag, t in [("smooth", N - fail + 1), ("all", k + 1)]:
            check(k < t <= N, (rate, t))
            for h in (1, 0):
                d = k + 1 - h
                alpha = Fraction(d - 1, 2) - Fraction((t - h) ** 2, 2 * (N - h))
                c = 1 + alpha // 1
                case = tag, rate, h, c
                check(0 < alpha < c <= N // 8, case)
                check(c == EXPECTED[tag][pos][1 - h], case)
                check(
                    alpha * (Fraction(P, c) + 2 * c + c * c) + Fraction(N * (1 + c), 2)
                    < P - N,
                    case,
                )
                check(P + 2 * c + c * c < 2 * P, case)
                check(c * ((2**229) // P) <= P, case)
                a = (c * (BLS // P) + P - 1) // P
                print(
                    tag,
                    rate,
                    "deletions",
                    h,
                    "c",
                    c,
                    "BLS excess",
                    a - 1,
                    "q_max",
                    P * (P // c + 1) - 1,
                )


def classify():
    """Enumerate all 7^5 multipliers for each of the four source dimensions."""
    q, n, k = 7, 5, 2
    domain = range(n)
    weights = []
    for x in domain:
        w = 1
        for a in domain:
            if a != x:
                w = w * (x - a) % q
        weights.append(pow(w, -1, q))
    for d in range(2, 6):
        length = n - k + d - 1
        count = 0
        for m in product(range(q), repeat=n):
            moments = [
                sum(m[x] * weights[x] * pow(x, power, q) for x in domain) % q
                for power in range(length)
            ]
            if not any(moments):
                continue
            rows = [moments[i : i + d] for i in range(n - k)]
            i, j = next(
                (i, j) for i, row in enumerate(rows) for j, v in enumerate(row) if v
            )
            if any(
                (rows[a][b] * rows[i][j] - rows[a][j] * rows[i][b]) % q
                for a in range(n - k)
                for b in range(d)
            ):
                continue
            count += 1
            if moments[0]:
                z = moments[1] * pow(moments[0], -1, q) % q
                check(
                    all(
                        s == moments[0] * pow(z, power, q) % q
                        for power, s in enumerate(moments)
                    ),
                    (d, m),
                )
                if z in domain and all(not m[x] for x in domain if x != z):
                    continue
            else:
                check(not any(moments[:-1]), (d, m))
            check(m.count(0) <= k - d + 1, (d, m))
        expected = (q + 1) * (q - 1) * q ** (n - length) if length <= n else n * (q - 1)
        check(count == expected, (d, count))
        print("rank-one count for d", d, count)


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    thresholds()
    classify()
