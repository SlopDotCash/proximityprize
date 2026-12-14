"""Exact moment and signed tests for signed-7225.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: signed_7225.py")


import itertools
import json
from fractions import Fraction as F
from functools import cache
from math import ceil
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

if __package__:
    from . import degree_prices_half as dp
    from . import nine_ranges as nr
    from . import primary_7225 as pr
    from . import ten_ranges as tr
else:
    import degree_prices_half as dp
    import nine_ranges as nr
    import primary_7225 as pr
    import ten_ranges as tr

A, N, D, G, K = pr.A, pr.N, pr.D, pr.G, pr.K
M, ep = nr.M, nr.ep
CAPS = {(10, 25): 19, (10, 26): 14, (10, 27): 4}
TOP = {9: 27, 10: 27}
LOW = {9: 24, 10: 22}


def cost(d, w, q):
    assert LOW[w] <= d <= TOP[w] and 1 <= q <= w - 8
    small = (59 if w == 9 else 19) * q * ep.phi(d, w, nr.v, nr.W)
    _, W, v, _, _ = pr.L_ROW
    large = q * ep.phi(d, w, v, W)
    return ceil(max(small, large) * (K + 80) ** 3) + 2 * d


def high():
    sp = pr.L_ROW
    m, W, v, c, C = sp
    Z, _, _, _, bill = pr.prior.source(sp)
    S = m * A * Z - bill
    assert S == pr.SURPLUS[sp] and 3 * G > D
    b, i, j, a, r, l = (ep.hl.LinearForm(e + (0,)) for e in ep.hl.I)
    x = i + j + a + r
    t = b + x
    for (w, d), inc in CAPS.items():
        grade = 3 * d + inc
        last = min(v // d, W // w, c, C // grade)
        box = [(0, v), (0, W), (0, W), (0, W), (0, c), (1, last)]
        cuts = [
            t + d * l - v,
            i + 2 * j + 3 * a + 4 * r + w * l - W,
            r + l - c,
            3 * t + 2 * x + grade * l - C,
            3 * t + (3 * d + 1) * l - 3 * (m * A + W + G) // D,
        ]
        L = ep.hl.count(box, cuts, k=100003)
        assert L == ep.hl.count(box, cuts, k=100019) > 0 and S > G * L
        print("grade", w, d, grade, S // L - G, flush=True)


def moments(source, prices, un):
    checks = total = largest = 0
    for d in range(22, max(TOP.values()) + 1):
        for r in range(3, 11):
            if not any(
                w >= r and d <= TOP[w] and 2 * r < CAPS.get((w, d), 2 * w + 1)
                for w in TOP
            ):
                continue
            L = nr.mass(d, 3 * d + 2 * r)
            for p in nr.parts(d - r):
                if (r, p) in un:
                    continue
                states = nr.data(r, p)
                co = prices.pop((r, p), None) or nr.default(p, states)
                B, Q, n = nr.row(r, p, co, states)
                sc = nr.schedule(source, B - 1, Q, L)
                assert sc and all(step[3] > 0 for step in sc), (d, r, p)
                largest = max(largest, len(sc))
                checks += n
                total += 1
        print(
            "retained degree, cumulative partitions, states, sections",
            d,
            total,
            checks,
            largest,
            flush=True,
        )
    assert largest <= 19 and not prices


@cache
def counts(sp):
    m, W, v, c, *caps = sp
    tilt = tuple((3, 2, h) for h in caps)
    assert 0 < 4 * c <= W < v and all(h >= 3 * v for h in caps)
    Z, T, U = ep.hl.dimensions(SimpleNamespace(W=W, v=v, c=c), tilt)
    R = ep.hl.rank(m, W, v, c, tilt, k=100003)[2]
    z = R - ep.hl.rank(m - 1, W, v, c, tilt, k=100003)[2]
    return Z, T, U, R, z


@cache
def profile(d, w, q, sp, grade):
    m, W, v, c, *caps = sp
    assert (
        len(caps) <= 1
        and m > d + w
        and W <= nr.W
        and v <= nr.v
        and m * A + W < ep.BUDGET
    )
    Z, T, U, R, _ = counts(sp)
    Y, t, u, r, z = counts((m, W - w, v - d, c - q, *[h - grade for h in caps]))
    assert 0 < z < Y
    return m * A * (Z - Y) - D * (T - t) + U - u + (d * D - w) * Y - N * (R - r), Y, z


@cache
def states(r, p, j, zero):
    lam, ds, pairs = nr.params(p)
    I = range(len(ds))
    L = tr.BANDS[r] + (0,) * (1 + sum(p))
    rows = set()
    for U, V, charges, chain in nr.configs(ds, pairs):
        u = 0
        v = sum(lam[i] * V[i] for i in I)
        faces = [(u, v)]
        for t, s, ct in chain:
            pl = sum(lam[i] * ct[i] for i in I)
            if sum(ct) == 1:
                faces.extend((u + t * z, v - s * z) for z in range(1, pl))
            u += pl * t
            v -= pl * s
            faces.append((u, v))
        loss = [max(L[h + a] - b for a, b in faces) for h in range(r + 1)]
        cuts = [(h, x) for h, x in enumerate(loss) if not h or x != loss[h - 1]]
        for a in itertools.product(*(range(U[i], ds[i] + 1 - V[i]) for i in I)):
            full = tuple(int(a[i] + V[i] == ds[i]) for i in I)
            if zero and a[j] + V[j] == ds[j] - 1:
                continue
            cc = (
                tuple(
                    a[i] * (a[k] - (i == k)) + z
                    for (i, k), z in zip(pairs, charges, strict=True)
                )
                + full
            )
            if j >= 0:
                cc += (0 if zero else full[j] * a[j],)
            x = sum(t * y for t, y in zip(lam, a, strict=True))
            rows.update((x + h + r - loss0, h, cc) for h, loss0 in cuts)
    return rows


@cache
def local_prices(r, p, j, zero, co):
    lam, ds, pairs = nr.params(p)
    assert all(type(x) == int and x >= 0 for x in co)
    assert j == -1 or 0 <= j < len(ds) and ds[j] >= 2
    assert len(co) == len(pairs) + len(ds) + int(j >= 0) + 1
    H = co[-1]
    prices = list(co[len(pairs) : len(pairs) + len(ds)])
    bill = (N - A + D) * sum(prices)
    for (i, k), v in zip(pairs, co):
        bill += D * ds[i] * (ds[k] - (i == k)) * v
        prices[i] += (ds[k] - (i == k)) * v
        prices[k] += (ds[i] - (i == k)) * v
    if j >= 0:
        bill += D * ds[j] * co[-2]
        prices[j] += ds[j] * co[-2]
    assert all(v <= H * l for v, l in zip(prices, lam, strict=True))
    best = {}
    for g, h, cc in states(r, p, j, zero):
        charge = h * H + sum(v * t for v, t in zip(cc, co[:-1], strict=True))
        best[g] = min(best.get(g, charge), charge)
    return bill, best


def signed(d, w, q, r, p, mu, row):
    sp, j, coeff = row
    assert len(coeff) == 1 + int(j >= 0)
    F0, Y, z = profile(d, w, q, tuple(sp), mu if len(sp) > 4 else 0)
    for zero, co in enumerate(coeff):
        bill, best = local_prices(r, p, j, zero, tuple(co))
        H = co[-1]
        assert M * z <= Y * H <= M * Y
        b = max(0, max(-(-M * z * g // Y) - charge for g, charge in best.items()))
        bill += (d - r - sum(p)) * D * H + N * b
        yield (M * F0 - Y * bill) // (M * Y)


def comparisons(un, prices):
    for w, end in TOP.items():
        for d in range(LOW[w], end + 1):
            margins = []
            for r, part in sorted(un):
                slack = d - r - sum(part)
                if slack < 0 or r > w:
                    continue
                missing = [i for i in range(1, slack + 1) if i not in part]
                for n in range(len(missing) + 1):
                    for add in itertools.combinations(missing, n):
                        if sum(add) > slack:
                            continue
                        p = tuple(sorted(part + add))
                        low = max(3 * d, 3 * (r + sum(p)) + 2 * r)
                        for q in range(1, w - 7):
                            for mu in range(low, 3 * d + CAPS.get((w, d), 2 * w + 1)):
                                key = (w, d, q, r, p, mu)
                                vals = list(signed(d, w, q, r, p, mu, prices.pop(key)))
                                assert min(vals) > 0, (key, vals)
                                margins.extend(vals)
            print(
                "signed weight, degree, comparisons, minimum",
                w,
                d,
                len(margins),
                min(margins, default=None),
                flush=True,
            )
    assert not prices


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (A, N, D, G) == (722500000, 2**30, 2**29 - 1, 185629093)
    assert nr.A == 722000000 and (nr.D, nr.N) == (D, N)
    assert 6 * A >= N and 10 * (A - K) >= N and max(nr.v, pr.L_ROW[2]) < K - 2600
    nr.nm.bands(2)
    tr.bands()
    data = json.loads(Path(__file__).with_suffix(".json").read_text())
    un = {(r, tuple(p)) for r, p in data["signed_patterns"]}
    moment = {(r, tuple(p)): co for r, p, co in data["moment"]}
    extra = {}
    for w, d, q, r, p, lo, hi, *row in data["signed"]:
        for mu in range(lo, hi + 1):
            key = (w, d, q, r, tuple(p), mu)
            assert key not in extra
            extra[key] = row
    counter = dp.cached_counter()
    with patch.object(dp.h.tc, "count", counter), patch.object(ep.hl, "count", counter):
        Z, S, J, L, ell = nr.setup(nr.SPEC)
        src = Z, S + nr.m * (A - nr.A) * Z, J, L, ell
        high()
        comparisons(un, extra)
        with patch.multiple(nr, A=A, G=G, alpha=F(A, N), BANDS=tr.BANDS):
            moments(src, moment, un)
    charge = max(
        cost(d, w, q)
        for w in TOP
        for d in range(LOW[w], TOP[w] + 1)
        for q in range(1, w - 7)
    )
    assert charge < pr.REMAINING
    print("maximum population charge", charge)
    return charge


if __name__ == "__main__":
    verify()
