#!/usr/bin/env python3
"""Exact sparse-separant degree counts for pp26-cascade.md.

Run from the checkout with assertions enabled. Standard library only.
No saved search results or floating-point computations are used.
"""

if __name__ == "__main__":
    import argparse

    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction as F
from functools import cache
from math import ceil, comb
import probe_mca_interval_minor as prior

n, k, D, c = prior.n, prior.k, prior.D, prior.c
A = 322199888
B = c.B


# Small exact sparse polynomials in i,j,l.
def const(x):
    return {(0, 0, 0): F(x)} if x else {}


def add(*ps):
    out = {}
    for p in ps:
        for a, b in p.items():
            out[a] = out.get(a, 0) + b
    return {a: b for a, b in out.items() if b}


def mul(p, q):
    out = {}
    for a, b in p.items():
        for c, d in q.items():
            x = tuple(i + j for i, j in zip(a, c))
            out[x] = out.get(x, 0) + b * d
    return {a: b for a, b in out.items() if b}


def scale(p, c):
    return {a: b * c for a, b in p.items() if b * c}


def power(p, n):
    out = const(1)
    for _ in range(n):
        out = mul(out, p)
    return out


def substitute(p, axis, q):
    out = {}
    for a, b in p.items():
        aa = list(a)
        t = aa[axis]
        aa[axis] = 0
        out = add(out, mul({tuple(aa): b}, power(q, t)))
    return out


def integrate(p, axis, lo, hi):
    out = {}
    for a, b in p.items():
        aa = list(a)
        aa[axis] += 1
        out[tuple(aa)] = b / aa[axis]
    return add(substitute(out, axis, hi), scale(substitute(out, axis, lo), -1))


i = {(1, 0, 0): F(1)}
j = {(0, 1, 0): F(1)}
l = {(0, 0, 1): F(1)}


def value(p):
    assert not p or set(p) == {(0, 0, 0)}, p
    return p.get((0, 0, 0), F(0))


@cache
def moments(w, u, a):
    w, u, a = map(F, (w, u, a))
    top = min(a, w / 3, u / 2)
    breaks = sorted({F(0), top, max(F(0), min(top, 2 * u - w))})
    result = [F(0)] * 3
    dw = [F(0)] * 3
    for left, right in zip(breaks, breaks[1:]):
        mid = (left + right) / 2
        cap = (
            add(const(u), scale(l, -2))
            if u - 2 * mid <= (w - 3 * mid) / 2
            else scale(add(const(w), scale(l, -3)), F(1, 2))
        )
        for r in range(3):
            p = integrate(
                power(add(i, j, l), r), 0, const(0), add(const(w), scale(l, -3), scale(j, -2))
            )
            p = integrate(p, 1, const(0), cap)
            result[r] += value(integrate(p, 2, const(left), const(right)))
            pp = power(add(const(w), scale(j, -1), scale(l, -2)), r)
            dw[r] += value(integrate(integrate(pp, 1, const(0), cap), 2, const(left), const(right)))
    du = [F(0)] * 3
    low = max(F(0), 2 * u - w)
    high = min(a, u / 2)
    if low < high:
        for r in range(3):
            p = power(add(i, const(u), scale(l, -1)), r)
            p = integrate(p, 0, const(0), add(const(w - 2 * u), l))
            du[r] = value(integrate(p, 2, const(low), const(high)))
    da = [F(0)] * 3
    if a < min(w / 3, u / 2):
        for r in range(3):
            p = power(add(i, j, const(a)), r)
            p = integrate(p, 0, const(0), add(const(w - 3 * a), scale(j, -2)))
            da[r] = value(integrate(p, 1, const(0), const(min(u - 2 * a, (w - 3 * a) / 2))))
    return tuple(result), tuple(dw), tuple(du), tuple(da)


def gradient(h, d, w, u, a):
    M, *surfaces = moments(w, u, a)

    def form(mm):
        return (h * d - F(d * d, 2)) * mm[0] - h * mm[1] + mm[2] / 2

    return (120 * (d * M[0] - M[1]), 120 * (h - d) * M[0], *(120 * form(s) for s in surfaces))


def direct(h, d, w, z):
    b = max(d - 1, w - 1, 6)
    aa = max(h - 1, b + 1, 6)
    gr = gradient(aa, b, w - 2, z - 1, 1)
    assert min(gr) >= 0
    deg = sum(x * y for x, y in zip(gr, (h, d, w, z, 1))) / 5
    return ceil((k + 2) ** 4 * deg)


def population(H, V, W, U, L):
    if min(H, V, W, U, L) < 0:
        return 0
    ans = 0
    for ell in range(min(L, W // 3, U // 2) + 1):
        for jj in range(min(U - 2 * ell, (W - 3 * ell) // 2) + 1):
            for ii in range(W - 3 * ell - 2 * jj + 1):
                t = ii + jj + ell
                if t <= min(V, H):
                    ans += (V - t + 1) * (2 * H + 2 - V - t) // 2
    return ans


def lattice_controls():
    for w, z, h, d in (
        (5, 2, 17, 9),
        (5, 3, 17, 9),
        (6, 2, 17, 9),
        (6, 3, 17, 9),
        (7, 2, 17, 9),
        (7, 3, 17, 9),
        (7, 4, 17, 9),
    ):
        body = (h - 1, d - 1, w - 2, z - 1, 1)
        g = (h, d, w, z, 1)
        degree = sum(x * y for x, y in zip(gradient(*body), g)) / 5
        for offset in (3, 5):
            sizes = []
            for m in range(offset, offset + 5):
                cap = tuple(6 * m * x for x in body)
                sizes.append(population(*cap) - population(*(x - y for x, y in zip(cap, g))))
            check = F(sum((-1) ** (4 - j) * comb(4, j) * x for j, x in enumerate(sizes)), 6**4)
            assert check == degree, (w, z, offset, check, degree)
        if (w, z) == (6, 2):
            assert degree == F(992 * h * d - 496 * d * d - 2885 * h + 4585, 8)
        print("LATTICE", w, z, degree, flush=True)


def eliminated(h, d, w):
    c = w - 2
    b = max(d - 1, c + 1)
    a = max(h - 1, b + 1, 6)
    M0 = c - 1
    M1 = F(c * (c - 1), 2)
    M2 = F(2 * c**3 - 3 * c * c + 2 * c - 1, 6)
    volume = 24 * ((a * b - F(b * b, 2)) * M0 - a * M1 + M2 / 2)
    assert volume > 0
    return ceil((k + 4) ** 4 * volume)


def eliminated_volume(a, b, weight):
    """Normalized four-volume with second-jet exponent at most one."""
    return 12 * (weight - 1) * (2 * a * b - b * b - a * weight) + 2 * (
        2 * weight**3 - 3 * weight**2 + 2 * weight - 1
    )


def eliminated_population(a, b, weight, m):
    result = 0
    for j0 in range(m + 1):
        for i0 in range(m * weight - 2 * j0 + 1):
            t = i0 + j0
            result += (m * b - t + 1) * (2 * m * a + 2 - m * b - t) // 2
    return result


def elimination_controls():
    count = 0
    for weight in range(2, 10):
        for b in range(weight + 1, weight + 4):
            for a in (b + 1, b + 7):
                for offset in (0, 3):
                    sizes = [eliminated_population(a, b, weight, offset + j0) for j0 in range(5)]
                    degree = sum((-1) ** (4 - j0) * comb(4, j0) * x for j0, x in enumerate(sizes))
                    assert degree == eliminated_volume(a, b, weight)
                    count += 1
    # Independent support propagation: X and scalar exponents are harmless;
    # here test the two positive jets and the two degree coordinates.
    transitions = 0
    for w in range(4, 9):
        h, d = 17, 10
        S = [(u, i0, 0) for u in range(d) for i0 in range(d - u) if i0 <= w - 3]
        FF = [
            (u, i0, j0)
            for u in range(d + 1)
            for i0 in range(d - u + 1)
            for j0 in range(min(2, d - u - i0) + 1)
            if i0 + 2 * j0 <= w
        ]
        # D_0 changes (u,i,j) by (-1,1,0) or (0,-1,1).
        for source, saved, allowed in ((S, 0, (d - 1, w - 2, 1)), (FF, 2, (d - 1, w - 2, 1))):
            for u, i0, j0 in source:
                if saved:
                    # F times partial_2: test increments after the unit removal.
                    inc = (u + i0 + j0 - 1, i0 + 2 * j0 - 2, j0 - 1)
                    assert all(x <= y for x, y in zip(inc, allowed))
                    transitions += 1
                else:
                    for delta in ((0, 0, 0), (-1, 1, 0), (0, -1, 1)):
                        rr = tuple(x + y for x, y in zip((u, i0, j0), delta))
                        if min(rr) < 0:
                            continue
                        inc = (sum(rr), rr[1] + 2 * rr[2], rr[2])
                        assert all(x <= y for x, y in zip(inc, allowed))
                        transitions += 1
    for h, d in ((274, 9), (560, 13), (560, 14)):
        degree = eliminated_volume(h - 1, d - 1, 4)
        assert degree == 72 * h * d - 36 * d * d - 216 * h + 354
        bill = eliminated(h, d, 6)
        assert bill == (k + 4) ** 4 * degree
        old = c.single(k, A, h, d, 6, 1)
        assert bill * 100 < 27 * old
        print("sparse-separant", h, d, "degree", degree, "bill", bill, "previous", old)
    print("controls", count, "fourth differences;", transitions, "support increments")


def main():
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    lattice_controls()
    elimination_controls()
    print("PASS exact sparse-separant degree theorem checks")


# Complete certificate parameters. These are data to verify, not saved counts.
AGREEMENTS = 322000000
ENTRIES = ((3300, 160, 64), (1170, 57, 16), (560, 32, 10))
AUXILIARIES = ((5150, 290, 119), (42750, 2878, 1200), (300000, 5277, 2112))
TALL_START = 139 * D // 10


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


@cache
def prefix(s):
    exceptional = prior.ac.exceptional(k, AGREEMENTS, (3300, 160, 66))
    envelope = (F(0),) * 3
    bill = F(0)
    for entry, aux in zip(ENTRIES, AUXILIARIES, strict=True):
        g = tuple(x - y for x, y in zip(entry, s, strict=True))
        assert min(g) >= 0
        ww = max(g[2] + 2, 3)
        dd = max(g[1], ww + 1)
        hh = max(g[0], dd + 1, 8)
        body = (hh, dd, ww)
        assert hh > dd > ww >= 3 and k * hh >= n - AGREEMENTS + 1
        vector = tuple(F(4 * k**3 * c.hc.mixed5(body, unit, aux), 4320) for unit in c.hc.UNITS)
        assert min(vector) > 0
        next_envelope = tuple(max(x, y) for x, y in zip(envelope, vector, strict=True))
        bill += dot(tuple(x - y for x, y in zip(next_envelope, envelope, strict=True)), g)
        envelope = next_envelope
    return exceptional + ceil(bill)


@cache
def complete_direct(h, d, w, a, z):
    price = c.single(k, AGREEMENTS, h, d, w, a)
    if a == 1 and w >= 5 and z == 2:
        price = min(price, eliminated(h, d, w))
    if (w, a, z) == (6, 1, 3):
        # Use the slightly larger common terminal dilation k+4.
        bb = max(d - 1, 6)
        aa = max(h - 1, bb + 1, 6)
        grad = gradient(aa, bb, 4, 2, 1)
        clipped = ceil((k + 4) ** 4 * dot(grad, (h, d, 6, 3, 1)) / 5)
        price = min(price, clipped)
    return prefix((h, d, w)) + price


@cache
def direct_limit(d, w, a, z):
    good = [h for h in range(d, 561) if complete_direct(h, d, w, a, z) <= B]
    end = max(good, default=d - 1)
    assert good == list(range(d, end + 1))
    return end


@cache
def capped_population(H, V, W, L, U):
    if min(H, V, W, L, U) < 0:
        return 0
    return prior.source(2 * V + 2, W, L, H, V, U) - prior.source(2 * V + 1, W, L, H, V, U)


def uniform_profiles():
    # name,m,W,H,L,U,corners; omitted power and excess are 1 and A-D.
    return [
        ("Primary", 67, 64, 3300, 16, 32, []),
        ("EarlyH", 121, 119, 4900, 29, 60, [(1171, 1, 3, 4)]),
        ("EarlyDI", 121, 119, 5150, 29, 61, [(58, 58, 3, 58), (6, 6, 17, 6)]),
        ("Middle", 1200, 1200, 42750, 300, 630, [(561, 1, 3, 4), (33, 33, 3, 33), (4, 4, 11, 4)]),
        ("Peel", 2200, 2112, 300000, 528, 1122, [(3, 3, 8, 4)]),
        (
            "TallLinear",
            12000,
            11490,
            20000000,
            2959,
            6000,
            [(3, 3, 7, F(15, 2)), (2, 2, 6, F(139, 10))],
        ),
        ("TallQuadratic", 12000, 11490, 20000000, 2959, 6213, [(2, 2, 6, 13, 2)]),
        ("TallFive", 12000, 11490, 20000000, 2959, 5900, [(2, 2, 5, 18)]),
        (
            "Short",
            6000,
            6060,
            112000,
            1515,
            3143,
            [
                (326, 13, 5, 13),
                (359, 12, 5, 12),
                (394, 11, 5, 11),
                (451, 10, 5, 10),
                (501, 9, 5, 9),
            ],
        ),
    ]


def check_uniform():
    caps = {}
    comparisons = 0
    for name, m, W, H, L, U, cs in uniform_profiles():
        V = (m * AGREEMENTS - 1) // D
        assert H >= V >= W >= 3 * L and V >= m + W and max(H, m * AGREEMENTS) < prior.ac.P
        N, J = prior.popz(W, L, V, H, U)
        R = prior.rankj(m, W, L, H, U)
        surplus = m * AGREEMENTS * N - D * J - n * R
        assert surplus > 0, (name, "source", surplus)
        caps[name] = (H, V, W)
        for x, y, z, b, *args in cs:
            power, eta = args + [1, AGREEMENTS - D][len(args) :]
            assert b >= max(y, 4) and 0 < eta <= AGREEMENTS - D
            loss = 0
            for r in range(1, min(H // x, V // y, W // z, L // power, U // (2 * power)) + 1):
                vv = min(V - r * y, (m * AGREEMENTS - 1 - r * int(b * D) - (r - 1) * eta) // D)
                if vv < 0:
                    break
                loss += eta * capped_population(
                    H - r * x, vv, W - r * z, L - r * power, U - 2 * r * power
                )
            assert 0 < loss < surplus, (name, x, y, z, b, surplus - loss)
            comparisons += 1
            print("uniform-cut", name, (x, y, z, str(b)), surplus - loss, flush=True)
        print("source", name, (H, V, W, L, U), surplus, flush=True)
    assert caps["Primary"] == ENTRIES[0]
    assert tuple(caps[x] for x in ("EarlyDI", "Middle", "Peel")) == AUXILIARIES
    return caps, comparisons


def signed_profiles():
    rows = prior.rows.copy()
    # Explicitly restrict the new cap to the actual-maximum-three branches.
    selected = {name: 3 for name in ("E1", "E2b", "E2c", "E2d", "E3", "E3x", "E6", "E4a", "E4b")}
    rows.pop("E2a")
    caps = {}
    optimized = {
        "E1": (400000, 359592, 97049, 986948, 90000000000, 178210, 17239),
        "E2d": (1000000, 911025, 242472, 2431403, 130000000000, 443966, 40107),
        "E3": (1000000, 912499, 240855, 2382681, 104000000000, 443734, 40131),
        "E3x": (1000000, 930449, 244465, 2307657, 90000000000, 451232, 37564),
        "E6": (400000, 341669, 88270, 963350, 40000000000, 170110, 16440),
        "E5": (400000, 437908, 111653, 953295, 40000000000, 0, 17469),
    }
    for name in ("E1", "E2d", "E3", "E3x"):
        row = rows[name]
        rows[name] = (*row[:7], TALL_START, *row[8:])
    for name, params in optimized.items():
        m, W, L, V, H, U, i = params
        row = rows[name]
        rows[name] = (*row[:8], m, W, L, V, H, i, row[-1])
        caps[name] = U
    for name in selected:
        caps.setdefault(name, rows[name][9] // 2)
    rows["J7"] = (
        7,
        1,
        3,
        560,
        3,
        7,
        4 * D + 3,
        15 * D // 2,
        50000,
        42942,
        12000,
        120301,
        150000000,
        1776,
        4,
    )
    rows["K7"] = (
        7,
        2,
        3,
        560,
        3,
        7,
        4 * D + 3,
        15 * D // 2,
        50000,
        42942,
        6620,
        120301,
        150000000,
        1776,
        4,
    )
    return [(name, row, selected.get(name), caps.get(name)) for name, row in rows.items()]


def check_signed(name, row, z, U):
    w, a, x, y, dl, dh, lo, hi, m, W, L, V, H, i, b = row
    zz = z or 0
    assert H - y >= max(V, m + i * b + W) and i > 0 and (b != 4 or i % 3 == 0)
    assert max(H, (m + i * b) * AGREEMENTS) < prior.ac.P

    def rank(q, ww, ll, hh, uu):
        return c.rank(q, ww, ll, hh) if z is None else prior.rankj(q, ww, ll, hh, uu)

    def pop(ww, ll, vv, hh, uu):
        return prior.old.pop(ww, ll, vv, hh) if z is None else prior.popz(ww, ll, vv, hh, uu)

    up = None if z is None else U - z
    N, J = pop(W, L, V, H, U)
    losses = []
    for g in range((m + i - 1) // i + b + 1):
        q = m + i * (b - g)
        R = rank(q, W, L, H, U)
        r0 = rank(q - g, W - w, L - a, H, up)
        r1 = rank(q - g, W - w, L - a, H - 1, up)
        assert r0 >= r1 >= 0
        losses.append((R - r0, r0 - r1))
    assert losses[-1] == (0, 0)
    count = 0
    worst = None
    for d in range(dl, dh + 1):
        left = max(x, d, direct_limit(d, w, a, zz) + 1)
        if left > y:
            continue
        P0, K0 = pop(W - w, L - a, V - d, H, up)
        P1, K1 = pop(W - w, L - a, V - d, H - 1, up)
        for h in sorted({left, y}):
            P = P0 - h * (P0 - P1)
            K = K0 - h * (K0 - K1)
            dim = N - P
            ends = {max(lo, d * D, 4 * D + 3), hi}
            if b == 4 and min(ends) <= D + 3 * AGREEMENTS <= hi:
                ends.add(D + 3 * AGREEMENTS)
            for delta in sorted(ends):
                assert d * D <= delta <= hi
                eta = min(AGREEMENTS - D, F(delta - 4 * D, 3)) if b == 4 else AGREEMENTS - D
                M = (m + b * i) * AGREEMENTS - i * (delta + eta)
                assert M > 0 and dim > 0
                for g, (r0, r1) in enumerate(losses):
                    val = dim * M + P * delta - D * (J - K) - n * (r0 + h * r1)
                    assert val > 0, (name, z, h, d, delta, g, val)
                    item = (F(val, m * dim), h, d, delta, g)
                    worst = item if worst is None else min(worst, item)
                    count += 1
    fee = c.mixed(k, AGREEMENTS, (y, max(dh, w + 3), w), (H, V, W), a == 1)
    assert prefix((0, 0, 0)) + fee <= B, (name, "price", fee)
    print("signed", name, z, "comparisons", count, "worst", worst, "fee", fee, flush=True)
    return count, fee


def check_coverage(caps, rows, fees):
    ordinary = prefix((0, 0, 0))
    late = [
        c.mixed(k, AGREEMENTS, (560, 32, w), caps[name])
        for w, name in ((7, "TallLinear"), (6, "TallQuadratic"), (5, "TallFive"), (5, "Short"))
    ]
    assert ordinary + max(late + fees) <= B
    peak = (ordinary + max(late + fees), "auxiliary")
    counts = [0, 0]
    for w in range(3, 8):
        for a in range(1, w // 3 + 1):
            for z in range(2 * a, (w + a) // 2 + 1):
                for d in range((w + 2) // 3, 33):
                    intervals = []
                    for name, m, W, H, L, U, cs in uniform_profiles()[5:]:
                        if name == "Short" and w != 5:
                            continue
                        for x, y, ww, b, *args in cs:
                            power, eta = args + [1, AGREEMENTS - D][len(args) :]
                            if d >= y and w >= ww and a >= power:
                                intervals.append((int(b * D), 67 * AGREEMENTS - 1, x, 560))
                    for name, row, zr, U in rows:
                        rw, ra, x, y, dl, dh, lo, hi, *_ = row
                        if (w, a) == (rw, ra) and (zr is None or zr == z) and dl <= d <= dh:
                            intervals.append(
                                (
                                    max(lo, d * D),
                                    hi,
                                    max(x, d, direct_limit(d, w, a, zr or 0) + 1),
                                    y,
                                )
                            )
                    intervals.sort()
                    for h in range(d, 561):
                        bill = complete_direct(h, d, w, a, z)
                        if bill <= B:
                            counts[0] += 1
                            peak = max(peak, (bill, f"direct {h} {d} {w} {a} {z}"))
                            continue
                        start = max(4 * D + 3, d * D)
                        for lo, hi, x, y in intervals:
                            if x <= h <= y and lo <= start:
                                start = max(start, hi + 1)
                        assert start >= 67 * AGREEMENTS, (h, d, w, a, z, start)
                        counts[1] += 1

    def small(h, d, w):
        return prior.ac.cost(k, AGREEMENTS, h, d, w) if 1 <= d <= h else 0

    pre = {}
    for h in range(561):
        for d in range(33):
            pre[h, d] = max(pre.get((h - 1, d), 0), pre.get((h, d - 1), 0), small(h, d, 3))
    pair = max(
        2 * pre[560, 32],
        max(small(h, d, 4) + pre[560 - h, 32 - d] for d in range(2, 33) for h in range(d, 561)),
    )
    assert ordinary + pair <= B
    peak = max(peak, (ordinary + pair, "pair"))
    print("coverage", counts, "shapes", sum(counts), "prefix", ordinary, "pair", pair, flush=True)
    print("maximum complete bill", peak, "spare", B - peak[0], flush=True)
    return counts, peak


def certificate():
    assert n == 2**30 and k == 2**27 and B == prior.ac.P // 2**128
    caps, uc = check_uniform()
    rows = signed_profiles()
    sc = 0
    fees = []
    for name, row, z, U in rows:
        count, fee = check_signed(name, row, z, U)
        sc += count
        fees.append(fee)
    counts, peak = check_coverage(caps, rows, fees)
    assert (uc, sc) == (16, 10852)
    assert counts == [98598, 85230]
    assert peak == (154093093893108400322693526989851798653, "direct 247 10 6 1 3")
    assert prefix((0, 0, 0)) == 10611272466729003004285510649327718781
    assert all(direct_limit(d, 6, 1, 2) == 560 for d in range(2, 14))
    assert n - AGREEMENTS == 751741824
    print(
        "PASS certificate",
        AGREEMENTS,
        "safe",
        n - AGREEMENTS,
        "first failure at least",
        n - AGREEMENTS + 1,
        "uniform cuts",
        uc,
        "signed comparisons",
        sc,
        flush=True,
    )


def rank_controls():
    """Independent suffix-fiber compression and raw global monomial sums."""
    from collections import defaultdict

    @cache
    def endpoints(t, W, L, U):
        out = {}
        for lower in range(W + 1):
            points = {
                (x, y, z)
                for x in range(t + 1)
                for y in range(x + 1)
                for z in range(min(y, L) + 1)
                if lower <= x + y + z <= W and y + z <= U
            }
            for axis in (2, 1, 0):
                fibers = defaultdict(int)
                for r in points:
                    fibers[r[:axis] + r[axis + 1 :]] += 1
                points = {
                    r[:axis] + (v,) + r[axis:] for r, size in fibers.items() for v in range(size)
                }
            for r in points:
                out[r] = lower
        return out

    for m, W, L, H, U in ((3, 4, 1, 11, 2), (5, 7, 2, 15, 3), (8, 9, 2, 20, 5)):
        local = 0
        for ell in range(L + 1):
            for jj in range(W // 2 + 1):
                for ii in range(W + 1):
                    if ii + 2 * jj + 3 * ell > W or jj + 2 * ell > U:
                        continue
                    for ss in range(m):
                        t = ii + jj + ell + ss
                        if t <= H:
                            gain = endpoints(t, W, L, U)[ii, jj, ell] - jj - 2 * ell
                            local += (H + 1 - t) * max(m - ss - gain, 0)
        assert local == prior.rankj(m, W, L, H, U)
    for H, V, W, L, U in ((8, 4, 7, 3, 3), (9, 8, 6, 1, 3), (6, 4, 5, 0, 1), (7, 6, 7, 2, 2)):
        raw = 0
        for ell in range(L + 1):
            for jj in range(W // 2 + 1):
                for ii in range(W + 1):
                    if ii + 2 * jj + 3 * ell > W or jj + 2 * ell > U:
                        continue
                    for t in range(ii + jj + ell, min(V, H) + 1):
                        raw += H + 1 - t
        assert raw == capped_population(H, V, W, L, U)
    print("PASS independent local rank and shifted population controls", flush=True)


if __name__ == "__main__":
    main()
    rank_controls()
    certificate()
