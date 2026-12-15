"""Capped third jet ranks for Grand MCA. See mca-capped-rank.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import ceil

import probe_mca_adaptive_contact as ac
import probe_mca_hilbert_cuts as hc
import probe_mca_separant as separant
from fourth_order_lists import all_order_rank as reference
from fourth_order_lists import brion_bands as bb

if not __debug__:
    raise RuntimeError("enable assertions")
n, B = ac.n, ac.B
assert B == ac.P // 2**128


@lru_cache(None)
def cone(R, k):
    D, B = bb.inverse(R)
    vals, terms, den = bb.table(R, k)
    return D, B, vals, terms, den


@lru_cache(None)
def edge(A, v, h):
    D, B = bb.inverse(tuple(A[i] for i in v))
    coeff = tuple(bb.dot(A[h], col) for col in zip(*B))
    return D, coeff, next((x for x in coeff if x), -1) < 0


def clip(A, b, vs, h):
    def inside(v):
        D, c, s = edge(A, v, h)
        slack = D * b[h] - sum(b[i] * x for i, x in zip(v, c))
        return s if slack == 0 else slack > 0

    keep = {v for v in vs if inside(v)}
    if len(keep) == len(vs) or not keep:
        return keep

    def ridges(s):
        return {v[:j] + v[j + 1 :] for v in s for j in range(6)}

    return keep | {v + (h,) for v in ridges(keep) & ridges(vs - keep)}


def brion(bounds, base, sub, k=101):
    cons = []
    for e, (lo, hi) in zip(bb.I, bounds):
        cons.extend([(tuple(-a for a in e), -lo), (e, hi)])
    sep = len(cons) + len(base)
    A, b = zip(*(cons + base + sub))
    vs = set(product(*(range(i, i + 2) for i in range(0, 12, 2))))
    for h in range(12, sep):
        vs = clip(A, b, vs, h)
    full = vs
    if sub:
        for h in range(sep, len(A)):
            vs = clip(A, b, vs, h)
    else:
        vs = set()
    ans = Fraction()
    for v in full ^ vs:
        D, B, vals, terms, den = cone(tuple(A[i] for i in v), k)
        b0 = tuple(b[i] for i in v)
        u = tuple(bb.dot(row, b0) % D for row in B)
        ans += Fraction((1 if v in full else -1) * bb.shift(terms[u], bb.dot(vals, b0))[6], den)
    assert ans.denominator == 1 and ans >= 0
    return int(ans)


# coordinates i,j,l,s,g,c
@lru_cache(8192)
def rank(m, W, L, H, V=None, k=101):
    if m <= 0:
        return 0
    bounds = [(0, W), (0, W), (0, L), (0, m - 1), (1, m), (0, H)]
    base = [((1, 2, 3, 0, 0, 0), W), ((1, 1, 1, 1, 0, 1), H), ((0, 0, 0, 1, 1, 0), m)]
    if V is not None:
        base.append(((1, 1, 1, 1, 0, 0), V))
    sub = [
        ((0, 0, 0, -3, 1, 0), 0),
        ((0, 0, 1, -2, 1, 0), L),
        ((3, 6, 9, 0, 1, 0), 3 * W),
        ((2, 4, 7, 0, 1, 0), 2 * W + L),
        ((0, 1, 3, 0, 1, 0), W),
        ((0, 2, 4, 0, 1, 0), W + L),
        ((3, 12, 18, 0, 4, 0), 6 * W),
        ((2, 8, 13, 0, 3, 0), 4 * W + L),
    ]
    return brion(bounds, base, sub, k)


def source(D, W, L, M, H):
    a = L + 1
    return ac.source(D, W, M, H) - (ac.source(D, W - 3 * a, M - D * a, H - a) if W >= 3 * a else 0)


def brute(m, W, L, H, V=None):
    R = 0
    for l in range(L + 1):
        for j in range((W - 3 * l) // 2 + 1):
            for i in range(W - 3 * l - 2 * j + 1):
                h = W - 3 * l - 2 * j - i
                x = i + j + l
                for s in range(m):
                    t = x + s
                    if t > H or V is not None and t > V:
                        break
                    u = s
                    C = L - l
                    g = min(
                        3 * u,
                        2 * u + C,
                        3 * h,
                        2 * h + C,
                        h + i + j,
                        h + i + C,
                        (6 * h + 3 * i) // 4,
                        (4 * h + 2 * i + C) // 3,
                    )
                    R += (H + 1 - t) * max(m - s - g, 0)
    return R


def controls():
    # The independent elimination has no scalar coordinate. Sum once at each
    # scalar exponent to recover precisely the c+t cap.
    for m, W, V, L in [(3, 4, 4, 0), (4, 5, 3, 1), (6, 8, 5, 1), (6, 7, 6, 2)]:
        H = V + 3
        for p in (2, 17, 257):
            actual = sum(reference.direct_rank(3, m, min(V, H - c), W, L, p) for c in range(H + 1))
            assert actual == rank(m, W, L, H, V)
    for m, W in [(8, 7), (24, 27), (31, 34), (12000, 9720)]:
        H = 10 * m
        a, b = ac.summed_rank(m, W)
        for L in (W // 3, W // 4, W // 6):
            r = rank(m, W, L, H)
            if L == W // 3:
                assert r == (H + 1) * a - b
            if m < 100:
                for V in (None, m, W):
                    assert rank(m, W, L, H, V) == brute(m, W, L, H, V)
            else:
                assert r == rank(m, W, L, H, k=103)
    print("rank controls passed")


def smooth(D, W, L, H, M):
    # omit positive periodic remainder from t>W
    ML = M - D * W
    X = Fraction(ML, D)
    C = H + 1 - W
    assert X >= 0 and C - X >= 1
    # t<=W
    a, b, c = ac.moments_through_index(W)
    u = L + 1
    N = ac.triple_count(W)
    if W >= 3 * u:
        W2 = W - 3 * u
        i, j, k = ac.moments_through_index(W2)
        n2 = ac.triple_count(W2)
        a -= i
        b -= j + u * i
        c -= k + 2 * u * j + u * u * i
        N -= n2
        lo = W2 + u
        a -= n2 * (W - lo)
        b -= n2 * (W * (W + 1) - lo * (lo + 1)) // 2
        c -= n2 * (W * (W + 1) * (2 * W + 1) - lo * (lo + 1) * (2 * lo + 1)) // 6
    core = M * ((H + 1) * a - b) - D * ((H + 1) * b - c)
    tail = D * N * X * (X - 1) * (3 * C - X - 1) / 6
    # sum j=1..X (X-j)*(C-j)
    return core + tail, Fraction(D * N * (C + 1), 8)


def cubic(D, M0, i, W, L, H, h, w, a, left, right):
    def diff(delta):
        M = M0 - i * delta
        v, e = smooth(D, W, L, H, M)
        r, f = smooth(D, W - w, L - a, H - h, M - delta)
        if delta.denominator == 1:
            assert v <= source(D, W, L, int(M), H) <= v + e
            assert r <= source(D, W - w, L - a, int(M - delta), H - h) <= r + f
        return v - r - f

    x, y, z, t = [diff(Fraction((3 - p) * left + p * right, 3)) for p in range(4)]
    return (x, (18 * y - 9 * z - 5 * x + 2 * t) / 6, (18 * z - 9 * y - 5 * t + 2 * x) / 6, t)


A8 = 322336000
A4 = 486422224


def mixed(k, A, g, u, linear=False):
    h, d, w = g
    if linear:
        L = (h - 1, d - 1, w - 2)
        t = (k + 2) ** 3
    else:
        L = (h, d, w + 2)
        t = 4 * k**3
    assert L[0] > L[1] > L[2] >= 3 and k * L[0] >= n - A + 1
    assert all(hc.mixed5(L, e, u) > 0 for e in hc.UNITS)
    return ceil(Fraction(t * hc.mixed5(L, g, u), 4320))


def trans(h, d, c):
    j = (c + 1) // 3
    return [(h + 1, 1, 3, 4), (d + 1, d + 1, 3, d + 1), (j, j, c - 1, max(4, j))]


def uniform(D, A, pars, corners, as_closure=False):
    m, W, H, L = pars
    V = (m * A - 1) // D
    assert H >= V >= W and max(H, m * A) < ac.P
    R = rank(m, W, L, H, V)
    S = source(D, W, L, m * A, H)
    print("uniform", pars, V, S, R, S - n * R)
    assert S > n * R
    _, pop = ac.tables(W)

    def compare(x, y, z, r, *other):
        assert r >= max(y, 4)
        a = other[0] if other else 1
        e = other[1] if len(other) > 1 else A - D
        assert 0 < e <= A - D
        loss = 0
        for j in range(1, min(H // x, V // y, W // z, L // a) + 1):
            v = min(V - j * y, (m * A - 1 - j * int(r * D) - (j - 1) * e) // D)
            if v < 0:
                break
            h, w, l = H - j * x, W - j * z, L - j * a
            loss += e * (pop(h, v, w) - pop(h - l - 1, v - l - 1, w - 3 * l - 3))
        print("strip", x, y, z, r, a, e, S - n * R - loss)
        assert 0 < loss < S - n * R
        return S - n * R - loss

    if as_closure:

        def strip(x, y, z, r, eta):
            return compare(x, y, z, r, 1, eta)

        return (H, V, W), S - n * R, strip
    for c in corners:
        compare(*c)
    return H, V, W


def adaptive(k, A, row, L, low=False, *, power=1):
    h0, h1, d, w, left, right, m, W, H, i, b = row
    D = k - 1
    assert i > 0 and 4 * D <= left <= right and W >= w >= 4 and L >= power >= 1 and 3 * power <= w
    if low:
        assert i % 3 == 0 and right <= 3 * A + D
        slope = 4 * i // 3
        M0 = (m + i * b) * A + slope * D
    else:
        slope = i
        M0 = (m + i * b) * A - i * (A - D)
    V = max(m + i * b + W + d, (M0 - slope * left - 1) // D)
    assert H - h1 >= V and V - d >= m + i * b + W - 1 and (M0 - (slope + 1) * right - 1) // D >= W
    assert max(H, M0) < ac.P
    vals = []
    for g in range((m + i * b - 1) // i + 1):
        r = m + i * (b - g)
        x = rank(r, W, L, H)
        y = rank(r - g, W - w, L - power, H)
        z = rank(r - g, W - w, L - power, H - 1)
        vals.append((x - y, y - z, g))
    print("adaptive", row, L, "low", low, "V", V, "g count", len(vals))
    for h in (h0, h1):
        cost, g = max((v + h * s, g) for v, s, g in vals)
        co = cubic(D, M0, slope, W, L, H, h, w, power, left, right)
        margin = min(co) - n * cost
        print("endpoint", h, g, co.index(min(co)), margin // 1, flush=True)
        assert cost > 0 and margin > 0
    return H, V, W


def eighth(A=A8):
    k = n // 8
    D = k - 1
    pivot, q = D + 3 * A, D + 4 * A
    assert 4 * D < pivot < 9 * D < q < 13 * D
    middle = (1170, 57, 18)
    terminal = (560, 32, 12)
    boxes = [(301, 14), (325, 13), (358, 12), (393, 11), (450, 10), (500, 9), (560, 8)]
    profiles = {
        "primary": ((67, 64, 3250, 16), []),
        "early": ((121, 118, 5000, 30), trans(*middle)),
        "middle": ((1200, 1200, 45000, 300), trans(*terminal)),
        "peel": ((2200, 2112, 220000, 528), [(3, 3, 8, 4)]),
        "tall": (
            (12000, 11280, 20000000, 2820),
            [(3, 3, 7, 7), (3, 3, 7, 4, 1, D), (2, 2, 6, 13), (2, 2, 5, Fraction(35, 2))],
        ),
        "quad": ((24000, 21960, 100000000, 3800), [(2, 2, 6, 8, 2), (2, 2, 6, 4, 2, 4 * D // 3)]),
        "short": ((6000, 6060, 112000, 1515), [(h + 1, d, 5, d) for h, d in boxes[:-1]]),
    }
    assert 4 * D + 3 * (4 * D // 3) + 2 >= 8 * D - 1 and D <= A - D
    caps = {t: uniform(D, A, *pars) for t, pars in profiles.items()}
    h, v, w = caps["primary"]
    fixed = [
        ac.exceptional(k, A, (h, v, w + 2)),
        mixed(k, A, caps["primary"], caps["early"]),
        mixed(k, A, (1170, 57, 16), caps["middle"]),
        mixed(k, A, (560, 32, 10), caps["peel"]),
    ]
    print("fixed", fixed, sum(fixed))
    last = {
        name: mixed(k, A, g, caps[name])
        for name, g in [("tall", (560, 32, 7)), ("quad", (560, 12, 6)), ("short", (560, 32, 5))]
    }
    rows = [
        ((2, 560, 9, 6, 4 * D, pivot, 120000, 99700, 800000000, 4893, 4), 27300),
        ((2, 560, 9, 6, pivot, 9 * D, 120000, 99700, 800000000, 4893, 4), 27300),
        ((2, 560, 11, 6, 9 * D, q, 120000, 106250, 3500000000, 5085, 5), 29360),
        ((2, 560, 12, 6, q, 13 * D - 1, 120000, 106250, 3500000000, 4787, 5), 29360),
        ((2, 301, 17, 5, 15 * D, 35 * D // 2, 120000, 127500, 2100000000, 5565, 7), 33000),
    ]
    for j, (row, L) in enumerate(rows):
        u = adaptive(k, A, row, L, j == 0)
        assert row[5] < (row[2] + 1) * D
        last["row" + str(j)] = mixed(k, A, row[1:4], u, linear=True)
    for d in range(2, 33):
        for h in range(d, 561):
            assert (
                any(h <= x and d <= y for x, y in boxes)
                or any(h > x and d >= y for x, y in boxes[:-1])
                or (h <= 301 and d >= 15)
            )
    for box in boxes:
        last[box] = hc.direct5(k, A, *box)
    prefix = {}
    for h in range(561):
        for d in range(33):
            prefix[h, d] = max(
                prefix.get((h - 1, d), 0),
                prefix.get((h, d - 1), 0),
                ac.cost(k, A, h, d, 3) if 1 <= d <= h else 0,
            )
    last["three"] = 2 * prefix[560, 32]
    last["pair"] = max(
        ac.cost(k, A, h, d, 4) + prefix[560 - h, 32 - d]
        for d in range(2, 33)
        for h in range(d, 561)
    )
    print("alternatives", last)
    spare = B - sum(fixed) - max(last.values())
    print("fixed", sum(fixed), "max", max(last.values()), "slack", spare)
    assert spare >= 0
    print("PASS", 8, A, n - A + 1)


def quarter(A=A4):
    def setup(rate, D, A):
        mid, term, st, rows = hc.new_profiles(rate, D, A)
        st["short"] = ((12000, 9870, 192000), st["short"][1])
        q = D + 5 * A
        rows[1:] = [
            (150, 175, 10, 4, l, r, 3500000, 2915646, 152500000000, i, 6)
            for l, r, i in [(10 * D, q, 174250), (q, 11 * D, 165000)]
        ]
        return mid, term, st, rows

    def outside(rate, D, A):
        m, t, s, r = setup(rate, D, A)
        return m, t, s, r[:1]

    def charge(k, A, body, row, low_order=False):
        if not low_order:
            return ac.adaptive(k, A, body, row)
        j = 823002
        H, V, W = adaptive(k, A, row, j)
        assert row[1:4] == (175, 10, 4) and k * 174 >= n - A + 1
        a, b, c = 174, 9, 2
        dx = 3 * c * c * (2 * b - c)
        dy = 6 * c * c * (a - b)
        dz = 6 * c * (2 * a * b - b * b) - 9 * a * c * c + 7 * c**3 // 2
        return ((dx * (H + a * j) + dy * (V + b * j) + dz * (W + j) + 3) // 4) * (k + 4) ** 3

    def custom(D, A, p):
        if p == (60, 46, 1936):
            return uniform(D, A, (*p, 12), [], True)
        if p == (12000, 9870, 192000):
            return uniform(D, A, (*p, 2700), [], True)
        return ac.uniform(D, A, p)

    ac.check(4, A, choose=setup, removal=hc.reserved_price, local_cut=charge, interpolate=custom)
    ac.check(4, A, choose=outside, exclude_reserved=True, interpolate=custom)
    print("PASS", 4, A, n - A + 1)


def single(k, A, h, d, w, power):
    """Use the extra linear power bound, or the quadratic graph when necessary."""
    if w <= 4 or power == 2:
        assert w <= 7
        return separant.graph(k, A, h, d, w)
    assert power == 1 and 5 <= w <= 9
    c = w - 2
    b = max(d - 1, c + 1, 6)
    a = max(h - 1, b + 1, (n - A + k) // k)

    def direction(a, b, c, x, y, z):
        return (
            (720 * b - 330 * c) * c**3 * x
            + 720 * (a - b) * c**3 * y
            + (1080 * (2 * a * b - b * b) * c * c - 1320 * a * c**3 + 425 * c**4) * z
        )

    value = direction(a, b, c, h, d, w) - direction(a - 1, b - 1, c - 3, h - 1, d - 1, w - 3)
    assert value > 0
    return ((k + 1) ** 4 * value + 1079) // 1080


def sixteenth(A=214390000):
    k = n // 16
    D = k - 1
    mid = (2200, 85, 24)
    end = (1350, 42, 12)
    profiles = {
        "primary": ((72, 82, 5900, 19), []),
        "early": ((141, 164, 9000, 38), trans(*mid)),
        "middle": ((5000, 5750, 440000, 1330), trans(*end)),
        "peel": (
            (12000, 13680, 10000000, 3200),
            [
                (3, 3, 10, 4),
                (3, 3, 9, 4, 2, 4 * D // 3),
                (3, 3, 9, 8, 2),
                (3, 3, 8, 17, 2),
                (3, 3, 7, 22, 2),
                (3, 3, 9, 11),
                (3, 3, 8, 19),
                (3, 3, 7, 25),
                (2, 2, 6, 28, 2),
            ],
        ),
        "short": (
            (6000, 7140, 192000, 1640),
            [(600, 3, 9, 4), (560, 3, 8, 4), (590, 3, 7, 4), (650, 2, 6, 4), (520, 2, 6, 20, 2)],
        ),
    }
    caps = {t: uniform(D, A, *pars) for t, pars in profiles.items()}
    h, v, w = caps["primary"]
    base = (h, v, w + 2)
    assert base[2] % 6 == mid[2] % 6 == end[2] % 6 == 0
    bills = {
        t: ac.price(k, A, caps[t], body)
        for t, body in [("early", base), ("middle", mid), ("peel", end), ("short", end)]
    }
    fixed = ac.exceptional(k, A, base) + sum(bills[t] for t in ["early", "middle", "peel"])
    rows = [
        ((3, 1350, 42, 8, l * D, u * D, 3600, W, 4500000, i, b), L)
        for l, u, W, i, b, L in [
            (4, 9, 3600, 145, 4, 810),
            (9, 12, 3600, 135, 5, 810),
            (12, 15, 3672, 131, 5, 840),
            (15, 17, 3744, 128, 5, 880),
        ]
    ]
    rows += [((340, 590, 42, 7, 20 * D, 22 * D, 24000, 27840, 400000000, 915, 6), 5900)]
    rows += [
        ((x, y, 42, 7, 4 * D, 20 * D, 6000, 7680, 20700, i, 6), 1750)
        for x, y, i in [(438, 470, 29), (470, 500, 28), (500, 590, 26)]
    ]
    for j, (row, L) in enumerate(rows):
        u = adaptive(k, A, row, L, power=2)
        bills[j] = ac.price(k, A, u, end)
        if row[3] == 8:
            assert bills[j] <= bills["peel"]
    assert 4 * D + 3 * (4 * D // 3) + 2 >= 8 * D - 1
    assert 8 * D < 2 * (4 * D + 3)

    def bound(w, power):
        """Intervals of weighted degree covered at actual caps, then the direct alternative."""
        top = (0,)
        num = 0
        for d in range((w + 2) // 3, end[1] + 1):
            cases = []
            for name in ("peel", "short"):
                for x, y, z, r, *args in profiles[name][1]:
                    a, eta = args + [1, A - D][len(args) :]
                    if w >= z and d >= y and power >= a:
                        cases.append(
                            (x, end[0], r * D, ac.P if eta == A - D else 4 * D + 3 * eta + 2)
                        )
            for (x, y, pad, z, l, u, *_), _ in rows:
                if d <= pad and w == z and power == 2:
                    cases.append((x, y, l, u))
            for h in range(d, end[0] + 1):
                t = max(4 * D + 3, d * D)
                for l, u in sorted((l, u) for x, y, l, u in cases if x <= h <= y):
                    if t >= l:
                        t = max(t, u + 1)
                if t > ac.P:
                    continue
                assert w <= 9 and (power == 1 or w <= 7)
                num += 1
                top = max(top, (single(k, A, h, d, w, power), h, d, w))
        print("direct", w, power, num, top)
        return top[0]

    pair = 2 * max(bound(3, 1), bound(4, 1))
    last = max(
        pair,
        bills["short"],
        bills["peel"],
        *(bills[j] for j in range(len(rows))),
        *(bound(w, a) for w in range(5, 11) for a in range(1, w // 3 + 1)),
    )
    print("fixed", fixed, "pair", pair, "last", last, "slack", B - fixed - last)
    assert fixed + last <= B
    print("PASS", 16, A, n - A + 1)


def pivot(r, A, h, w, m, W, H, L, g):
    k = n // r
    D = k - 1
    M = m * A
    delta = (g - 1) * A + D
    x, y = ac.summed_rank(m, W)
    u, v = ac.summed_rank(m - g, W - w)
    noL = (
        ac.source(D, W, M, H)
        - ac.source(D, W - w, M - delta, H - h)
        - n * ((H + 1) * (x - u) - y + v + h * u)
    )
    yesL = (
        source(D, W, L, M, H)
        - source(D, W - w, L - 1, M - delta, H - h)
        - n * (rank(m, W, L, H) - rank(m - g, W - w, L - 1, H - h))
    )
    print("pivot", r, A, h, g, delta, "ordinary", noL, "capped", yesL)
    assert noL < 0
    return yesL


def adjacent():
    for r, A, h, w, m, W, H, L, g in [
        (4, A4, 150, 4, 3500000, 2915646, 152500000000, 823002, 6),
        (8, A8, 11, 6, 120000, 106250, 3500000000, 29360, 5),
    ]:
        assert pivot(r, A, h, w, m, W, H, L, g) > 0
        assert pivot(r, A - (1 if r == 4 else 1000), h, w, m, W, H, L, g) < 0
    k = n // 8
    u = (3500000000, 288190, 106250)
    g = (560, 12, 6)
    print("Segre", mixed(k, A8, g, u), "linear", mixed(k, A8, g, u, True))
    assert mixed(k, A8, g, u) > 5 * 10**36


if __name__ == "__main__":
    adjacent()
    controls()
    quarter()
    eighth()
    sixteenth()
