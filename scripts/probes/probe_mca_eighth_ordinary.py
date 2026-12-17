#!/usr/bin/env python3
"""Verify the eighth-rate ordinary and weighted coefficient tests.

Use a fresh interpreter with assertions enabled. The retained cascade
caches values for one profile. See mca-eighth-ordinary.md for the proof.
"""

from functools import cache
import probe_mca_taylor_dual as prior
from eighth_ordinary_sections import verify

c = prior.c
n, D = c.n, c.D
require = c.require


def configure(A=321850000):
    c.PROFILE = "dual"
    c.A = prior.A = A
    c.PRIMARY_M = 66
    c.TALL_START = 15 * D
    heights = {
        "Primary": 3845,
        "EarlyH": 4900,
        "EarlyDI": 5618,
        "Middle": 42750,
        "Peel": 471400,
        "TallLinear": 250000000,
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
                corners = [(3, 3, 7, 9), (2, 2, 6, 15)]
            if name == "Short":
                m, W, L, U = (3 * t for t in (m, W, L, U))
            out.append((name, m, W, h, L, U, corners))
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
            r[5] = 8
            r[7] = 9 * D
        if name == "E1":
            r[6] = 12 * D
            r[13] = 16000
        if name == "E1low":
            r[7] = 12 * D
            r[13] = 42000
        rows.append((name, tuple(r), z, U))
    return rows


def main(A=321850000):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    prior.taylor.controls()
    rows = configure(A)
    print("marking and prefix", c.A, c.prefix((0, 0, 0)), flush=True)
    cert = verify(rows, c.A)
    caps, uniform = c.check_uniform()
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
    require(sum(counts) == 183828 and uniform == 16, "shape and source census")
    require(peak[0] <= c.B, "global budget")
    require(
        A == 321850000 and (n, D) == (1 << 30, (1 << 27) - 1) and c.B == c.P >> 128,
        "target",
    )
    require(checks == 16424 and counts == [102470, 81358], "complete signed census")
    require(peak[0] == 154084262922173682537885175569727136422, "maximum complete bill")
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
