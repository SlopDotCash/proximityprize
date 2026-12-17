#!/usr/bin/env python3
"""Replay the eighth-rate split by actual product degree.

Run in a fresh Python process with assertions enabled. The shared
retained-cascade module caches its bounds for a single profile.
See mca-eighth-split.md for the proof.
"""

from functools import cache
import probe_mca_taylor_dual as prior
from eighth_ordinary_sections import verify

c = prior.c
n, D = c.n, c.D
require = c.require


def configure(A=321700000):
    c.PROFILE = "dual"
    c.A = prior.A = A
    c.PRIMARY_M = 66
    c.TALL_START = 16 * D
    heights = {
        "Primary": 4640,
        "EarlyH": 3800,
        "EarlyDI": 6600,
        "Middle": 44700,
        "Peel": 295000,
        "TallLinear": 250000000,
        "TallQuadratic": 250000000,
        "TallFive": 250000000,
        "Short": 364500,
    }
    c.ENTRIES = (
        (heights["Primary"], (66 * A - 1) // D, 64),
        (1170, 57, 16),
        (560, 32, 10),
    )
    c.AUX = c.AUXILIARIES = tuple(
        (heights[name], (m * A - 1) // D, W)
        for name, m, W in [
            ("EarlyDI", 121, 119),
            ("Middle", 1200, 1200),
            ("Peel", 2200, 2112),
        ]
    )
    orig_uniform = c.uniform_profiles
    orig_direct = c.complete_direct

    def uniform():
        out = []
        for name, m, W, h, L, U, corners in orig_uniform():
            h = heights.get(name, h)
            if name == "TallLinear":
                corners = [(3, 3, 7, 10), (2, 2, 6, 16)]
            if name == "TallQuadratic":
                corners = [(2, 2, 6, 14, 2)]
            if name == "TallFive":
                corners = [(2, 2, 5, 20)]
            if name == "Short":
                corners = [
                    (350, 15, 5, 15),
                    (380, 14, 5, 14),
                    (410, 13, 5, 13),
                    (450, 12, 5, 12),
                    (500, 11, 5, 11),
                ]
            if name == "Middle":
                U = 605
            if name in ("Middle", "Peel"):
                x, y, z, b = corners[0]
                require(
                    b == 4 and 2 * (4 * D + 3) > 8 * D and 4 * D // 3 <= A - D,
                    "low weight cut",
                )
                corners = [
                    (x, y, z, 4, 1, D),
                    (x, y, z, 7, 1, 4 * D // 3),
                    (x, y, z, 8),
                    *corners[1:],
                ]
            if name == "Short":
                m, W, L, U = (3 * t for t in (m, W, L, U))
            out.append((name, m, W, h, L, U, corners))
            if name == "Short":
                out.append(("WideSix", m, W, h, L, U, [(520, 15, 6, 15)]))
        return out

    @cache
    def improved(h, d, w, a, z):
        value = orig_direct(h, d, w, a, z)
        pre = c.prefix((h, d, w))
        return min(value, pre + prior.taylor.proposed(c.k, A, h, d, w, a, value - pre))

    c.uniform_profiles = uniform
    c.complete_direct = improved
    rows = []
    for name, raw, z, U in c.signed_profiles():
        r = list(raw)
        if name == "Q1":
            r[13] = 1773
        if name == "E2c":
            r[13] = 44000
        if name in ("J7", "K7"):
            r[5] = 9
            r[7] = 10 * D
        if name == "K7":
            r[13] = 1614
        if name in ("Q1", "Q2", "Q2high"):
            r[7] = 14 * D
        if name == "Q2high":
            r[5] = 13
        if name == "E3x":
            q = r.copy()
            q[4] = q[5] = 15
            q[6] = 15 * D
            q[7] = 16 * D
            q[12] = 85000000000
            rows.append(("E3x15", tuple(q), z, U))
        if name == "E5":
            r[3] = 350
            r[5] = 19
            r[7] = 20 * D
            r[13] = 16900
        if name in ("E1", "E2d", "E3", "E3twelve"):
            r[7] = 16 * D
        if name == "E1":
            r[6] = 12 * D
            r[13] = 16000
        if name == "E1low":
            r[7] = 12 * D
            r[13] = 42000
        rows.append((name, tuple(r), z, U))
    return rows


def main(A=321700000):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    prior.taylor.controls()
    rows = configure(A)
    print("marking and prefix", c.A, c.prefix((0, 0, 0)), flush=True)
    cert = verify(rows, c.A)
    caps, uniform = c.check_uniform()
    wide_fee = max(c.mixed((560, 32, w), caps["WideSix"]) for w in (6, 7))
    require(
        caps["WideSix"] == caps["Short"]
        and wide_fee <= c.mixed((560, 32, 7), caps["TallLinear"]),
        "additional wide cut paid",
    )
    print("wide fee", wide_fee, flush=True)
    fees = []
    checks = 0
    for name, row, z, U in rows:
        w, a, x, y, dl, dh, lo, hi, m, W, L, V, H, i, b = row
        for d in range(dl, dh + 1):
            key = (name, d)
            if key not in cert:
                continue
            (p, q), _, _ = cert[key]
            left = max(d, x, c.direct_limit(d, w, a, z or 0) + 1)
            require(
                left > y or p <= left <= y <= q,
                ("entire coefficient interval", name, d, left, y, p, q),
            )
        count, fee = c.check_signed(name, row, z, U, cert)
        checks += count
        fees.append(fee)
    counts, peak = c.check_coverage(caps, rows, fees)
    require(sum(counts) == 183828 and uniform == 21, "shape and source census")
    require(peak[0] <= c.B, "global budget")
    require(
        A == 321700000 and (n, D) == (1 << 30, (1 << 27) - 1) and c.B == c.P >> 128,
        "target",
    )
    require(checks == 17316 and counts == [101983, 81845], "complete signed census")
    require(peak[0] == 154092132459570859908778611442956330681, "maximum complete bill")
    print("uniform", uniform, "signed or coefficient checks", checks, flush=True)
    print(
        "PASS agreements",
        A,
        "safe errors",
        n - A,
        "first failure at least",
        n - A + 1,
        flush=True,
    )


if __name__ == "__main__":
    main()
