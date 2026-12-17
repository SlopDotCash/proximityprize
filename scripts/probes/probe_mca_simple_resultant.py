"""Exact simple-factor resultant checks for index five, Python 3.12.

These six terminal leaves assume the signed determinant and regular graph
estimates. All contact, resultant and degree weights are fixed per row.
"""

from base64 import b64decode
from itertools import product
from json import loads
from math import ceil, comb, sumprod
from zlib import decompress

from probe_mca_nested_discriminants import (
    UNIT,
    B,
    D,
    contact,
    k,
    n,
    ordinary,
    polar,
    roots,
    total,
)
from probe_mca_two_mark_bounds import recovered

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

A = 727_690_000
HEIGHT = 1393
SCALE = 10**8


def _chart():
    """Check integer row combinations on the enlarged dehomogenized columns."""
    assert recovered(5, 3) == (0, 2, 2, 3, 3, 3)
    for i, j, l in product(range(6), range(3), range(2)):
        index = i + 2 * j + 3 * l
        if index > 5 or (i, j, l) == (0, 1, 1):
            continue

        # [W^u C^v E^w] (1 + W - C + E)^i W^j C^l
        def row(u, v, w, i=i, j=j, l=l):
            x, y = u - j, v - l
            if min(x, y) < 0 or x + y + w > i:
                return 0
            return (-1) ** y * comb(i, x) * comb(i - x, y) * comb(i - x - y, w)

        H = int((i, j, l) == (2, 0, 1))
        M = int((i, j, l) == (1, 2, 0)) + 2 * H
        G = int((i, j, l) == (3, 1, 0))
        a, b, c, e, f, h = (
            row(*z)
            for z in [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 1, 0), (3, 0, 0)]
        )
        # Recovery of G for outside offsets 0, 1–2 and >=3.
        assert G == 4 * row(4, 0, 0) + row(3, 1, 0)
        if index < 2:
            continue
        if index == 5:
            assert G == -5 * a + e
        if index >= 3:
            assert G == -15 * a + 8 * b - 3 * f - 3 * row(0, 2, 0) - 3 * row(
                1, 0, 1
            ) + row(4, 0, 0)
        if index >= 4:
            assert M == -20 * a + 5 * b - 2 * c + 3 * e + 2 * f + h
            assert G - H == 20 * a - 5 * b + c - 2 * e - f
        assert G - 2 * H + 2 * M == 5 * a - 4 * b + 3 * row(0, 2, 0) + 3 * row(
            1, 0, 1
        ) + 3 * f + 2 * row(2, 1, 0) + 4 * h + row(4, 0, 0)


def _scores(values, degree):
    pairs = 2 * sum(i * v for i, v in enumerate(reversed(values)))
    trace = 2 * sum(values) if len(values) == degree else 0
    assert pairs % UNIT == trace % UNIT == 0
    return pairs // UNIT - degree * (degree - 1) // 2, trace // UNIT - degree


def _sites(r, p):
    """Return all packets for the coprime part (degree p) and its complement."""
    third = UNIT // 3
    for a, b in product(roots(p), roots(r - p) if p < r else ((),)):
        z = tuple(sorted(a + b))
        da, ta = _scores(a, p)
        db, tb = _scores(b, r - p)
        cross = _scores(z, r)[0] - da - db
        slopes = (
            len(z) >= r - 1
            and z[:6] == (third,) * 3 + (2 * third,) * 3
            and all(u == UNIT for u in z[6:])
        )
        for c, bound in enumerate(contact(recovered(5, 3), z)):
            for g in range(bound + 1):
                tight = slopes and c == 0 and g == len(z)
                ao = go = 0
                for u in a:
                    order = min(g * u, UNIT + (g - 3) * u, 3 * UNIT + (g - 6) * u)
                    ao += max(0, order)
                    go += max(0, order - u + (third if tight and u < UNIT else 0))
                # Round the sum only after evaluating all roots.
                yield (
                    (da, db, cross, ta, tb),
                    g,
                    c,
                    tight,
                    -(-ao // UNIT),
                    -(-go // UNIT),
                )


def _credits(r, p, mode, weights, sites):
    """Reserve the excess degree spent on each of the two groups and content."""
    a, b, x, u, v, y = weights
    assert min(weights) >= 0
    active = mode in ("A", "G")
    charge = p if active else int(mode == "mult")
    m = r - int(mode == "G") if active else 0
    assert charge * y <= 27_000_000
    assert (p - 1) * a + (r - p) * x + p * u + (charge + m) * y <= SCALE
    assert max(0, r - p - 1) * b + p * x + (r - p) * v + charge * y <= SCALE
    assert mode != "zero" or y == 0
    reserve = SCALE - charge * y
    best = {}
    for scores, g, c, tight, ao, go in sites:
        if mode == "zero" and tight:
            continue
        diff = 2 * ((ao if mode == "A" else go) if active else int(tight)) - m * p
        credit = D * (sumprod(scores, weights[:5]) + diff * y) + n * c * reserve
        best[g] = min(best.get(g, credit), credit)
    return reserve, best


def _margin(d, t, outer, b, reserve, credits):
    H, V, W, L, F = outer
    assert H >= V + HEIGHT and V >= W > L > 1 and F > t and b > max(credits)
    assert 7 * HEIGHT < k and (k + 4) * (HEIGHT - 1) > n - A
    assert (H + (HEIGHT - 1) * L) * (k + 4) < 2**100
    direction = HEIGHT, d, 5
    e = HEIGHT - 1, d - 1, 3
    graph = HEIGHT, d, 6
    ordinary(outer[:3], direction, e, graph)
    assert all(5 * i >= j for i, j in zip(e, graph, strict=True))
    volume = polar(outer[:3], direction, e, e, e)
    cost = ceil((k + 4) ** 3 * volume) + 2 * (2 * k - 1) * HEIGHT * (2 * d + 16)
    assert 0 < 45 * cost < 5 * B
    margins = []
    for h in (d, HEIGHT):
        inner = H - h, V - d, W - 5, L - 1, F - t
        assert inner[0] >= inner[1] >= inner[2] > inner[3] > 0
        K = total(inner)
        M = total(outer) - K
        assert min(M, K) > 0
        loss = D * (total(outer, -1) - total(inner, -1))
        base = M * b * A + K * d * D - loss - n * total(outer, b)
        assert (total(inner, b) - total(inner, b - 1)) * SCALE <= K * reserve
        for g, credit in credits.items():
            numerator = SCALE * (base + n * total(inner, b - g)) + K * credit
            margins.append(numerator // (SCALE * M * b))
    return min(margins)


def simple_checks():
    """Return the minimum normalized floor at each of the six terminal keys."""
    assert UNIT % 3 == 0 and n == 2**30 and k == 2**29 and D == k - 1
    _chart()
    rows = {}
    for d, t, p, mode, outer, b, weights in loads(decompress(b64decode(DATA))):
        tag = d, t, p, mode
        assert tag not in rows
        rows[tag] = tuple(outer), b, weights
    result = {}
    for d in (14, 15):
        r = d - 3
        for p in (*range(2, r - 1), r):
            sites = list(_sites(r, p))
            modes = ("A", "G", "zero", "mult") if p == r else ("A", "G")
            for t, mode in product(range(d + 3, d + 6), modes):
                outer, b, weights = rows.pop((d, t, p, mode))
                reserve, credits = _credits(r, p, mode, weights, sites)
                margin = _margin(d, t, outer, b, reserve, credits)
                assert margin > 0, (d, t, p, mode, margin)
                key = 5, d, 1, t, 3, 0
                result[key] = min(result.get(key, margin), margin)
    assert not rows
    return result


# Compressed JSON rows [d, t, coprime degree, mode, outer caps, b, weights].
DATA = (
    "eNqtms1y5LoNhd/lrrXgD37IpVd+iCkvs0sqValkk6fPB0pqSW1PikzueKq6LatBAjg8OID6168s"
    "W/Yt5+2Pf//lH3//Y/tVJbeea6tbll7K5tnLVrK0LffU8hf3plS3X12a95a3dP58fW3DWnta02Ql"
    "Zayl0usmXcKw9y0XK/Vrc+1hzKrW0r4b609j3NY169Yk+SapJsyqDNvpa7PC+1/dFR/6d1u7m3/7"
    "11//+X+4KS619zdnXzbnnNVSW+o3k8aa8nT5ZXLK5f9ucXf8Y8FrKaV5sZfBIho/T68/5l2W6ibF"
    "f2ev3+zN+CskBU9+Z27393PBX6sF/F1ZztpyrW9Z/pz3F2erarnsWdLW2tPfz2l/TVMp3m/miqr1"
    "y9+ylt609dqseTgsNeXNm9eeNq/etN3SXJayjFlPmmrgRivbMrVUsc5mupXL+7KSbKx27T5OtLPv"
    "TTVnMdZsAdNHED7XgqAkBS+FlUs2/t57A/jEtyo27pxWlvKPuebe2tYl5+K+aXNjv5E7+MPYVnqE"
    "Yx4LhQWSEFViWsjhRsi9aKQyl1bM7M54dQ0YgL5Zx/OcGttO+4nwIo29sG/MtCsmdQkdOWv1WgL7"
    "STshHrZVjMNGCip8U6+Y1BWIsHkQggMEW0SPg8zN/N+kZbihPmKygpNaSwJ3ijecOredxUhuq+WO"
    "kLqGEPytFouRO4qf7tGoOSKUHnGYxwYuVesWS3Feuu0MCbdpy3dUyBoqrggY57mbfy/5sgSFQlWt"
    "VeOgAYpaz0LjYK/fqoKsgAAGdyOkkDdsC5W9uBwfe314//mne7+S+txhWclB4w2jfVOHIu1d+chS"
    "6rnSag/vm6eBgcymRd81kC4yQkpoC/aa2/HmuLAf3hT/rkDoIiNIBwex0/PN/vqD7X7ZnmKEYj4W"
    "LSneyHZe+MH0iMkKIiBDUshdVXriGJ+qK2uCOx/RWIBFb100EijcBYQPq9VBteZHHOZhAekKxZ3a"
    "hkCykk+Jw5mrqd5CYIuwKJTe+CSyRODcrWhqeih4/H3CwtZggQhJUYOoQNoT63tL5/l4s90v21Ph"
    "cPUUzhHhIqEZGvGR/pPpEZMlEckJTOFRbLqGA+wiHyqwFiev+RGTFUFp0j1OiLGHis1M1In8kUwK"
    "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"
    "siBYeh72so3p8xjRJX40vgjSYoDy9fX1HzYN/rs="
)

if __name__ == "__main__":
    print(simple_checks())
