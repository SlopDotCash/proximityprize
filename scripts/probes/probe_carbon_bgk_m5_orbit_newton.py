#!/usr/bin/env python3
"""Lightweight (<0.2s) verification probe for CarbonBGKM5DepthSevenOrbitAndNewton."""

from __future__ import annotations

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
import cmath
import itertools
import math
import re
from pathlib import Path


def check(cond: bool, msg: str = "check failed") -> None:
    if not cond:
        raise AssertionError(msg)


def check_m5() -> None:
    n = 2**30
    cap_mob = 3143679
    req_leak = 65663244

    # 1. Cyclotomic dispersion & leakage arithmetic:
    check(135135 * cap_mob < 126871 * n)
    leak = (n - 1) - cap_mob
    check(leak == 1070598144)
    check(leak > 16 * req_leak)
    min_classes = (n - 1 + cap_mob - 1) // cap_mob
    check(min_classes == 342)

    # 2. Small-prime check of orbit-class subset-sum variance & Newton-Girard on mu_8 subset F_17:
    q = 17
    m = 8
    g_set = [x for x in range(1, q) if pow(x, m, q) == 1]
    check(len(g_set) == m)

    # Check repCount == pairOrbitProfile for t != 0:
    for t in range(1, q):
        rep = sum(1 for x in g_set if (t - x) % q in g_set)
        prof = sum(1 for s in g_set if pow((1 + s) % q, m, q) == pow(t, m, q))
        check(rep == prof, f"t={t}: rep={rep} vs prof={prof}")

    # Check card_mul_sum_subsetSumCount_sq_eq_orbitMass for r = 1..5:
    for r in range(1, 6):
        a_y = [0] * q
        s_u = [0] * q
        for sub in itertools.combinations(g_set, r):
            tot = sum(sub) % q
            a_y[tot] += 1
            s_u[pow(tot, m, q)] += 1
        for u in range(1, q):
            check(s_u[u] % m == 0)
        lhs = m * sum(v * v for v in a_y)
        rhs = m * (s_u[0] ** 2) + sum(s_u[u] ** 2 for u in range(1, q))
        check(lhs == rhs, f"r={r}: lhs={lhs} vs rhs={rhs}")

    # Check character-space Newton-Girard for r = 1..5 across all b in F_17:
    omega = cmath.exp(2j * math.pi / q)

    def eta(b: int) -> complex:
        return sum(omega ** ((b * x) % q) for x in g_set)

    def sub_fourier(r: int, b: int) -> complex:
        return sum(omega ** ((b * sum(sub)) % q) for sub in itertools.combinations(g_set, r))

    for r in range(1, 6):
        for b in range(q):
            lhs_ng = r * sub_fourier(r, b)
            rhs_ng = sum(
                ((-1) ** j) * eta(((j + 1) * b) % q) * sub_fourier(r - 1 - j, b)
                for j in range(r)
            )
            check(abs(lhs_ng - rhs_ng) < 1e-9, f"Newton-Girard mismatch at r={r}, b={b}")

    # 3. Check relative links in markdown note:
    md_path = Path(__file__).resolve().parents[2] / "docs/research/proximity-gap/carbon-bgk-m5-depth-seven-orbit-and-newton.md"
    text = md_path.read_text(encoding="utf-8")
    for match in re.finditer(r"\]\(([^)]+)\)", text):
        link = match.group(1)
        if not link.startswith(("http://", "https://", "#")):
            target = (md_path.parent / link.split("#")[0]).resolve()
            check(target.exists(), f"Broken relative link: {link} -> {target}")

    print(
        f"[OK] M5 verified: leak={leak} (>16x {req_leak}), occupied_classes>={min_classes}, "
        f"orbit-class Parseval & Newton-Girard exact."
    )


if __name__ == "__main__":
    check_m5()
