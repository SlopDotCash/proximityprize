#!/usr/bin/env python3
"""Quarter-rate MCA certificate with the same survivor reserved at every cut.

Geometry is written in quarter-mca-reserved.md. All arithmetic is exact.
Run with assertions enabled; no optimization output is read.
"""

import argparse
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil

if __package__:
    import sys
    from pathlib import Path
    from .fourth_order_lists.worker_limit import cap_address_space

    # Older arithmetic dependencies use sibling imports.
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    try:
        import probe_mca_quarter_mixed as prior
    finally:
        sys.path.pop(0)
else:
    from fourth_order_lists.worker_limit import cap_address_space
    import probe_mca_quarter_mixed as prior

assert __debug__, "Run without -O"
cap_address_space(8)
q = prior.q
n, k, D, B = q.n, q.k, q.D, q.B
A = 485643104
m, H, V, W, L, U, K, M, I = (
    1000000,
    125000000000,
    1765040,
    853900,
    247000,
    492380,
    404900,
    831400,
    46241,
)
LO, HI = 171, 214
ENTRIES = (q.g0, q.g1, q.g2)
UNIFORM = tuple(prior.uniform)
AUX = tuple(
    (h, (order * A - 1) // D, w)
    for name, order, w, l, h, u, corners in UNIFORM
    if name in ("Bridge", "Early", "Middle")
)
ROWS = list(prior.rows)
ROWS[5] = (4, 11, 11, LO, HI, 11, 14, W, L, H, U, V, I, 6)
ROWS[6] = ROWS[5]
JOINT = {**q.joint, 5: (K, 1), 6: (K, 1)}
UNITS = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


@cache
def exceptional():
    a, b, w = ENTRIES[0]
    c = w + 2
    theta = F(k * n, A)
    b1 = 2 * theta + 1
    b2 = 3 * theta**2 + b1
    p0 = 2 * a * b - b * b
    p1 = 3 * c * (p0 - a * c) + c**3
    value = ceil(24 * a + q.vol(a, b, c) * (4 * k**3 + 2 * b2) + p1 * b2 + p0 * b1)
    return value, b2


def prices(s):
    """Three unit-price vectors, before taking the running maxima."""
    vectors, residuals = [], []
    for j, (entry, aux) in enumerate(zip(ENTRIES, AUX, strict=True)):
        g = sub(entry, s)
        assert min(g) >= 0
        # q.mix adds two index units to this unshifted body.
        w = g[2]
        d = max(g[1], w + 3)
        h = max(g[0], d + 1, 8)
        body = (h, d, w)
        factor = 4 * k**3 + (2 * exceptional()[1] if j == 0 else 0)
        v = tuple(factor * q.mix(body, e, aux, agreements=A) for e in UNITS)
        assert min(v) > 0
        assert all(x <= y for x, y in zip(g, body, strict=True))
        vectors.append(v)
        residuals.append(g)
    return tuple(vectors), tuple(residuals)


@cache
def prefix(s):
    vectors, residuals = prices(s)
    envelope = (F(0),) * 3
    total = F(0)
    for v, g in zip(vectors, residuals, strict=True):
        nxt = tuple(max(x, y) for x, y in zip(envelope, v, strict=True))
        total += dot(sub(nxt, envelope), g)
        envelope = nxt
    return exceptional()[0] + ceil(total)


def direct(h, d, w):
    """Inherited direct price; no unproved sparse-derivative discount."""
    assert w in (3, 4)
    a = max(h - 1, 3, ceil(F(n - A + 1, k)))
    b = max(d - 1, 2)
    ordinary = ceil(q.vol(a, b, w - 2) * (k + 4) ** 4)
    if w == 4 and d >= 8:
        return min(ordinary, q.filtered(a, b, A))
    return ordinary


def cleared_fee():
    a, b, c = HI - 1, 10, 2
    x, y, z = H + a * L, V + b * L, W + L
    derivative = (
        3 * c * c * (2 * b - c) * x
        + 6 * c * c * (a - b) * y
        + (6 * c * (2 * a * b - b * b) - 9 * a * c * c + F(7, 2) * c**3) * z
    )
    assert a * (k + 4) >= n - A + 1
    return ceil(derivative / 4) * (k + 4) ** 3


def uniform_checks(sizes=prior.sizes, local=prior.local):
    for idx, mix in ((0, 49), (2, 112)):
        name, order, w, l, h, u, corners = UNIFORM[idx]
        v = (order * A - 1) // D
        N, J = sizes(w, l, v, h, u, w, mix)
        assert N == prior.pop(w, l, v, h, u, mix)
        R = local(order, w, l, None, h, u, w, mix)
        surplus = order * A * N - D * J - n * R
        losses = []
        for x, y, z, t in corners:
            loss = 0
            for r in range(1, min(h // x, w // z, l, u // 2, mix // 3) + 1):
                vr = min(v - r * y, (order * A - 1 - r * t * D - (r - 1) * (A - D)) // D)
                if vr < 0:
                    break
                count = sizes(w - r * z, l - r, vr, h - r * x, u - 2 * r, w - r * z, mix - 3 * r)[0]
                assert count == prior.pop(w - r * z, l - r, vr, h - r * x, u - 2 * r, mix - 3 * r)
                loss += (A - D) * count
            losses.append(loss)
        assert surplus > max([0] + losses)
        print(
            "uniform",
            name,
            "NJR",
            N,
            J,
            R,
            "minimum",
            min(surplus - x for x in [0] + losses),
            flush=True,
        )
    q.checks(A, [UNIFORM[j] for j in (1, 3, 4, 5)])


def critical(sizes=prior.sizes, local=prior.local):
    assert H - HI > max(V, m + 6 * I + W)
    assert 11 * D >= D + 3 * A
    assert 0 < (m + 6 * I) * A - I * (14 * D + A - D) < q.P
    all_values = []
    for h in (LO, HI):
        N, J = sizes(W, L, V, H, U, K, M)
        P, Q = sizes(W - 4, L - 1, V - 11, H - h, U - 2, K - 1, M - 3)
        dim = N - P
        assert P > I * dim > 0
        for g in range(6 + ceil(F(m, I)) + 1):
            order = m + (6 - g) * I
            r = local(order, W, L, None, H, U, K, M)
            s = local(order - g, W - 4, L - 1, None, H - h, U - 2, K - 1, M - 3)
            assert r >= s >= 0
            for delta in (11 * D, 14 * D):
                num = (
                    dim * ((m + 6 * I) * A - I * (delta + A - D))
                    + P * delta
                    - D * (J - Q)
                    - n * (r - s)
                )
                assert num > 0, (h, g, delta, num)
                all_values.append((F(num, dim * (m + 5 * I)), h, g, delta, num))
        assert r == s == 0
    closest = min(all_values)
    print("critical comparisons", len(all_values), "closest", closest, flush=True)
    # A boundary of this particular sufficient comparison, not an unsafe word.
    assert closest[0] <= 1
    return closest


def signed_checks():
    orders = 0
    for j, row in enumerate(ROWS):
        if j not in (5, 6):
            orders += q.check_row(j, *row, A=A, joint=JOINT)
    critical()
    print("unchanged signed local-order count", orders, flush=True)


def final_fees():
    unif = {name: (h, (order * A - 1) // D, w) for name, order, w, l, h, u, corners in UNIFORM}
    fees = {
        name: ceil(4 * k**3 * q.mix(q.g2, q.g2, unif[name], agreements=A))
        for name in ("Short", "Tall")
    }
    for idx, row in enumerate(ROWS):
        if idx in (5, 6):
            fees[idx] = cleared_fee()
            continue
        w, dl, du, hl, hu, lo, hi, w0, l, h, u, v, i, b = row
        shape = (hu, max(du, w + 3), w)
        fees[idx] = ceil(4 * k**3 * q.mix(shape, shape, (h, v, w0), agreements=A))
    assert prefix((0, 0, 0)) + max(fees.values()) < B
    return fees


def coverage():
    fees = final_fees()
    counts = Counter()
    largest = (prefix((0, 0, 0)), ("empty",))
    direct_heights = {d: [] for d in range(8, 15)}
    for w in range(3, 6):
        for d in range((w + 2) // 3, 37):
            for h in range(d, 626):
                s = (h, d, w)
                pre = prefix(s)
                if w in (3, 4):
                    total = pre + direct(h, d, w)
                    if total <= B:
                        counts["direct"] += 1
                        if w == 4 and d in direct_heights:
                            direct_heights[d].append(h)
                        largest = max(largest, (total, s))
                        continue
                counts["sections"] += 1
                for kap in (1, 2):
                    spans = []
                    for name in ("Short", "Tall"):
                        for x, y, z, t in next(row[-1] for row in UNIFORM if row[0] == name):
                            if h >= x and d >= y and w >= z:
                                spans.append((ceil(t * D), 67 * A - 1, fees[name]))
                    for idx, row in enumerate(ROWS):
                        rw, dl, du, hl, hu, lo, hi, *_ = row
                        if (
                            rw == w
                            and dl <= d <= du
                            and hl <= h <= hu
                            and (idx not in JOINT or JOINT[idx][1] == kap)
                        ):
                            spans.append((lo * D, hi * D, fees[idx]))
                    cursor = max(4, d) * D
                    used = 0
                    for lo, hi, fee in sorted(spans):
                        if lo <= cursor <= hi:
                            assert pre + fee <= B
                            cursor = hi + 1
                            used = max(used, fee)
                    assert cursor > 67 * A - 1, (s, kap, cursor)
                    largest = max(largest, (pre + used, s))
    for d, heights in direct_heights.items():
        assert heights == list(range(d, max(heights) + 1))
        print("direct degree", d, "through height", max(heights), flush=True)
    boundary = LO - 1
    assert max(direct_heights[11]) == boundary
    assert prefix((boundary, 11, 4)) + direct(boundary, 11, 4) <= B
    assert prefix((LO, 11, 4)) + direct(LO, 11, 4) > B
    assert sum(counts.values()) == 64360
    print(
        "prefix empty", prefix((0, 0, 0)), "prefix boundary", prefix((boundary, 11, 4)), flush=True
    )
    print(
        "cleared fee",
        cleared_fee(),
        "coverage",
        dict(counts),
        "largest",
        largest,
        "spare",
        B - largest[0],
        flush=True,
    )
    print("agreements safe first", A, n - A, n - A + 1, flush=True)
    return largest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=("uniform", "signed", "coverage"))
    args = parser.parse_args()
    if args.only in (None, "uniform"):
        uniform_checks()
    if args.only in (None, "signed"):
        signed_checks()
    if args.only in (None, "coverage"):
        coverage()


if __name__ == "__main__":
    main()
