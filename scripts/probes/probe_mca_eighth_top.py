#!/usr/bin/env python3
"""Check the eighth-rate degree-14 calculation in mca-eighth-top.md.

Run once in a fresh interpreter with assertions enabled. The imported
retained-cascade verifier caches its estimates under a single profile.
"""

from functools import cache
import probe_mca_taylor_dual as prior
from eighth_ordinary_sections import verify

c = prior.c
n, D = c.n, c.D
require = c.require


def configure(A=321600000):
    c.PROFILE = "dual"
    c.A = prior.A = A
    c.PRIMARY_M = 66
    c.TALL_START = 17 * D
    heights = {
        "Primary": 5400,
        "EarlyH": 3600,
        "EarlyDI": 7300,
        "Middle": 59520,
        "Peel": 400000,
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
            ("Middle", 1600, 1624),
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
                corners = [(3, 3, 7, 11), (2, 2, 6, 17)]
            if name == "TallQuadratic":
                corners = [(2, 2, 6, 15, 2)]
            if name == "TallFive":
                corners = [(2, 2, 5, 21)]
            if name == "Short":
                corners = [
                    (355, 15, 5, 15),
                    (380, 14, 5, 14),
                    (410, 13, 5, 13),
                    (450, 12, 5, 12),
                    (500, 11, 5, 11),
                    (540, 10, 5, 10),
                ]
            if name == "Middle":
                m, W, L, U = 1600, 1624, 408, 808
            if name in ("EarlyH", "Middle", "Peel"):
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
                out.append(("WideSix", m, W, h, L, U, [(440, 14, 6, 14)]))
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
            r[13] = 45500
        if name in ("J7", "K7"):
            r[5] = 10
            r[7] = 11 * D
        if name == "J7":
            r[13] = 1800
        if name == "K7":
            r[13] = 1614
        if name in ("Q1", "Q2", "Q2high"):
            r[7] = 15 * D
        if name == "Q2high":
            r[5] = 14
            r[11] = 116000
            r[13] = 1710
        if name == "E3x":
            r[5] = 13
            for d, V, H, i in [
                (14, 2267657, 85000000000, 34000),
                (15, 2237657, 74000000000, 37500),
                (16, 2197657, 74000000000, 35000),
            ]:
                q = r.copy()
                q[4] = q[5] = d
                q[6] = d * D
                q[11:14] = [V, H, i]
                rows.append((f"E3x{d}", tuple(q), z, U))
        if name == "E5":
            r[3] = 355
            r[5] = 17
            r[7] = 21 * D
            r[13] = 16900
            q = r.copy()
            q[4] = 18
            q[5] = 20
            q[6] = 18 * D
            q[11] = 900000
            q[13] = 16000
            rows.append(("E5high", tuple(q), z, U))
        if name in ("E1", "E2d", "E3", "E3twelve"):
            r[7] = 17 * D
        if name == "E1":
            r[6] = 12 * D
            r[13] = 16000
        if name == "E1low":
            r[7] = 12 * D
            r[13] = 42000
        rows.append((name, tuple(r), z, U))
    return rows


def main(A=321600000):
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
    require(sum(counts) == 183828 and uniform == 24, "shape and source census")
    require(peak[0] <= c.B, "global budget")
    require(
        A == 321600000 and (n, D) == (1 << 30, (1 << 27) - 1) and c.B == c.P >> 128,
        "target",
    )
    require(checks == 17956 and counts == [101512, 82316], "complete signed census")
    require(peak[0] == 154090808726897512888812584974060975170, "maximum complete bill")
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
