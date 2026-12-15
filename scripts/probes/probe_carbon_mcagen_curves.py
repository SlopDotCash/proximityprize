#!/usr/bin/env python3
"""Lightweight (<1s) integer verification probe for CarbonMCAGenCurveIntervals."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
from fractions import Fraction
import math


def _require(condition: bool, detail: str) -> None:
    if not condition:
        raise AssertionError(detail)


def capped_tent(L: int, w: int) -> int:
    if 2 * w <= L + 1:
        return w * (L + 1 - w)
    return (L + 1) ** 2 // 4


def row_slots(n: int, m: int, M: int, mu: int, h: int) -> int:
    total = 0
    for t in range(mu + 1):
        L = max(0, m - max(0, t - M))
        w = min(t, M) + 1
        total += n * capped_tent(L, w) * (h + 1 - t)
    return total


def col_slots(k: int, A: int, m: int, M: int, mu: int, h: int) -> int:
    total = 0
    for t in range(mu + 1):
        if m * A > k * t:
            total += (min(t, M) + 1) * (m * A - k * t) * (h + 1 - t)
    return total


def stage_staircase(mu: int, M: int) -> int:
    return (mu - M) * M * (M + 1) + M * (M + 1) * (2 * M + 1) // 6


def closed_N(D: int, A: int, m: int, B: int) -> int:
    return (B + 1) * (m * A) - D * (B * (B + 1) // 2)


def closed_W(D: int, A: int, m: int, B: int) -> int:
    return (m * A) * (B * (B + 1) // 2) - D * (B * (B + 1) * (2 * B + 1) // 6)


def closed_R(m: int, B: int) -> int:
    u = min(B, m - 1)
    return (u + 1) * m - u * (u + 1) // 2


def closed_T(m: int, B: int) -> int:
    u = min(B, m - 1)
    return m * (u * (u + 1) // 2) - u * (u + 1) * (2 * u + 1) // 6


def check_rung(n: int, k: int, A: int, m: int, B: int, H: int, beta: int) -> bool:
    D = k - 1
    if not (2 <= k <= A <= n and 1 <= m and 1 <= B <= 2 * D + 1):
        return False
    if not (D * B < m * A):
        return False
    N = closed_N(D, A, m, B)
    R = closed_R(m, B)
    if not (n * R < N):
        return False
    W = closed_W(D, A, m, B)
    T = closed_T(m, B)
    H_expected = max(B, max(0, W - n * T) // (N - n * R))
    if H != H_expected:
        return False
    lhs = ((2 * B - 1) * H + (n - D - 1) * B) * (A - D) + (n - D) * (
        H + B + (2 * D - 1) * H * (2 * B - 1)
    )
    rhs = (1 << beta) * (A - D)
    return lhs <= rhs


EXTENDED_RUNGS = [
    (536870912, 858993459, 1, 1, 2, 32),
    (268435456, 728610524, 1, 1, 3, 32),
    (134217728, 640115318, 1, 1, 6, 32),
    (67108864, 581610155, 1, 2, 2, 32),
    (536870912, 843611250, 1, 1, 4, 34),
    (268435456, 671088640, 1, 2, 4, 34),
    (134217728, 529806818, 1, 2, 8, 34),
    (67108864, 418139844, 1, 3, 7, 34),
    (536870912, 759250137, 11944379, 16891900, 183913844561528, 104),
    (268435456, 536870927, 11744051, 23488099, 229871500543297, 104),
    (134217728, 379625077, 10136240, 28669613, 307632666451301, 104),
    (67108864, 268435468, 9586980, 38347917, 367641060734727, 104),
    (536870912, 759250127, 55969312, 79152557, 4038186263487913, 112),
    (268435456, 536870914, 49213166, 98426329, 16146257277589092, 112),
    (134217728, 379625064, 55306542, 156430521, 9158643373662578, 112),
    (67108864, 268435458, 28521267, 114085066, 8134629332056527, 112),
    (536870912, 759250125, 212945207, 301149997, 58455031724584469, 120),
    (268435456, 536870912, 147639500, 295278998, 145316183311550258, 120),
    (134217728, 379625063, 69303286, 196019292, 54660965653084350, 120),
    (67108864, 268435458, 28521267, 114085066, 8134629332056527, 120),
]


def main() -> None:
    n = 1 << 30
    for r in EXTENDED_RUNGS:
        _require(check_rung(n, *r), f"Invalid rung: {r}")

    # Johnson comparison at beta=120.  The finite-length Johnson radius is
    # 1 - sqrt((k - 1) / n), so the largest safe error count below it is
    # n - (isqrt(n * (k - 1)) + 1).
    # Rate 1/2: the rung agreement 759250125 equals isqrt + 1, so the rung attains the
    # finite-length Johnson floor of 314491699 errors.
    _require(n - 759250125 == 314491699, "rate-1/2 Johnson floor mismatch")
    _require(math.isqrt(n * (536870912 - 1)) == 759250124, "rate-1/2 isqrt mismatch")
    # Rate 1/4: the rung agreement 536870912 = sqrt(n * k) gives radius exactly 1/2.
    # isqrt(n * (k - 1)) is 536870910, so the finite-length floor is 536870913 errors and
    # the rung stops one error short of it.  (As delivered this line asserted 536870911,
    # which is false; the probe therefore failed before reaching the later checks.)
    _require(n - 536870912 == 536870912, "rate-1/4 radius mismatch")
    _require(math.isqrt(n * (268435456 - 1)) == 536870910, "rate-1/4 isqrt mismatch")
    _require(n - (math.isqrt(n * (268435456 - 1)) + 1) == 536870913,
             "rate-1/4 Johnson floor mismatch")

    # Check moderate-field smooth DEEP failure inequalities (U = 2^53 - 1)
    U = (1 << 53) - 1
    for h, d in [(64, 32), (128, 32), (128, 16), (256, 16)]:
        _require(h * (2 * U + 1) < math.comb(h, d + 2), f"DEEP ceiling failed for h={h}, d={d}")

    # Check N = 8192 first-order slot certificates and normalized exception bounds
    certs = [
        (8192, 2048, 3843, 780, 359, 1463, 1066918, Fraction(1, 4), 1 << 52),
        (8192, 512, 1789, 640, 416, 2235, 1755813, Fraction(1, 16), 1 << 52),
        (8192, 4096, 5653, 1250, 388, 1724, 3005835, Fraction(1, 2), 1 << 55),
        (8192, 2048, 3842, 1250, 575, 2344, 2923538, Fraction(1, 4), 1 << 55),
    ]
    for N_ref, k, A, m, M, mu, h, rho, K_cap in certs:
        _require(row_slots(N_ref, m, M, mu, h) < col_slots(k, A, m, M, mu, h),
                 f"slot certificate failed for k={k}, A={A}")
        Th = Fraction(N_ref - k, A - k)
        T = stage_staircase(mu, M)
        val = (
            (2 * mu - 1) * h
            + Th * (h + mu)
            + (4 * Th * rho * mu * h + mu + 8 * rho * Th**2 * T)
            + (24 * rho**2 * h * Th**2 * T + 4 * rho * Th * T)
        )
        _require(val <= K_cap, f"exception bound failed for k={k}, A={A}")

    print("probe_carbon_mcagen_curves: ALL 20 rungs, DEEP ceilings, and 4 N=8192 certs OK.")


if __name__ == "__main__":
    main()
