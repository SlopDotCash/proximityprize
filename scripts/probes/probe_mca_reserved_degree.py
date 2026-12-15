"""Verify the written half-rate bound in mca-reserved-degree.md."""

import argparse
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, comb, gcd

import probe_mca_pooled_degrees as b
from probe_mca_shared_price import diff, pop, section, vol

n, k, D, B = b.n, b.k, b.D, b.B
A = 729550000
hmax = 2300
tau = F(k * n, A)
B1 = 2 * tau + 1
B2 = 3 * tau**2 + B1
C = 4 * k**3 + 2 * B2

G = (2300, 44, 14)
T = (2300, 30, 9)
# m,H,V,W,L,F and corners
profiles = {
    "Bridge": (
        (160, 9000, 217, 93, 24, 274),
        [(2301, 1, 3, 1), (45, 45, 3, 1), (5, 5, 15, 1)],
    ),
    "Early": ((250, 30000, 339, 145, 37, 428), [(31, 31, 3, 1), (4, 4, 10, 1)]),
    "Degree": ((1350, 400000, 1834, 810, 209, 2308), [(21, 21, 3, 1)]),
    "Index": ((1350, 400000, 1834, 763, 216, 2308), [(3, 4, 7, 1)]),
    "Pair": ((1350, 400000, 1834, 763, 142, 2308), [(2, 8, 6, 2)]),
}


@cache
def costs(W=55, L=15, a=30, b=25, c=50, *, m=96, V=130, Fcap=164):
    # infer slope by local direct tuples
    S = J = R = S1 = J1 = R1 = 0
    for l in range(L + 1):
        for j in range(1 + min((W - 3 * l) // 2, a - 2 * l, b - l, (c - 3 * l) // 2)):
            u, v, y, f = a - j - 2 * l, b - j - l, c - 2 * j - 3 * l, L - l
            Y = min(
                2 * u,
                u + f,
                j + u,
                2 * v,
                v + f,
                2 * (y // 2),
                y // 2 + f,
                2 * (y + j) // 3,
                (y + j + f) // 2,
            )
            for i in range(1 + W - 2 * j - 3 * l):
                e = W - 2 * j - 3 * l - i
                x = i + j + l
                G = [0]
                for q in range(1, e + 1):
                    G.append(
                        max(
                            G[-1],
                            q
                            + min(
                                Y,
                                2 * q,
                                q + f,
                                2 * e + i - 2 * q,
                                e + i + min(j, f) - q,
                            ),
                        )
                    )
                for t in range(x, min(V, Fcap - x) + 1):
                    g = 2 * ((Fcap - t) // 2) - x
                    if g < 0:
                        continue
                    r = max(0, m - t + x - G[min(g, e, t - x)])
                    S += 1
                    J += t
                    R += r
                    S1 += t
                    J1 += t * t
                    R1 += r * t
    return (S, J, R), (S1, J1, R1)


def debit(tup, corner, marks=A):
    m, H, _, W, L, _ = tup
    h, d, w, l = corner
    loss = 0
    for a in range(1, min(H // h, W // w, L // l) + 1):
        v = min(H - a * h, (m * marks - 1 - a * d * D - (a - 1) * (marks - D)) // D)
        if v < 0:
            break
        P = H - a * h, v, W - a * w, L - a * l
        loss += pop(*P) if v >= W - a * w else b.moments(*P)[0]
    return loss


@cache
def height(w):
    assert w == 0 or 32 <= w <= 55
    d = (w + 2) // 3

    def value(H):
        N, J, R = [(H + 1) * i - j for i, j in zip(*costs())]
        loss = debit((96, H, 130, 55, 15, None), (d, d, w, 1)) if w else 0
        return 96 * A * N - D * J - n * R - (A - D) * loss

    slope = value(201) - value(200)
    assert slope > 0
    H = 201 + (-value(200)) // slope
    assert H > 201 and value(H) > 0 >= value(H - 1)
    return H, value(H)


def initial():
    assert 130 * D < 96 * A
    print("mixed moments", costs())
    for w in [0, *range(32, 56)]:
        print("mixed", w, *height(w))
    for name, (tup, corners) in profiles.items():
        m, H, V, W, L, f = tup
        assert D * V < m * A
        N, J = b.moments(H, V, W, L, None, f)
        R = b.rank(m, H, V, W, L, None, f)
        losses = [debit(tup, c) for c in corners]
        diff = m * A * N - D * J - n * R - (A - D) * max(losses)
        print(name, N, J, R, losses, diff)
        assert diff > 0


def block_rank(rows):
    pivots = {}
    for row in rows:
        v = list(row)
        for i, p in pivots.items():
            if v[i]:
                v = [p[i] * x - v[i] * y for x, y in zip(v, p)]
        if any(v):
            common = gcd(*v)
            assert 0 < common < 10**40
            v = [x // common for x in v]
            t = next(i for i, x in enumerate(v) if x)
            assert 0 < abs(v[t]) < 10**40
            pivots[t] = v
    return len(pivots)


def check(w, j, a, basis, cutoff=None):
    if cutoff is not None:
        cap = cutoff
        assert min(a, j) <= cap <= j
    else:
        cap = {
            1: [0, 1, 1, 1],
            2: [0, 1, 2, 2, 2, 2],
            3: [0, 2, 2, 3, 3, 3],
            4: [0, 2, 3, 3, 4, 4],
            5: [0, 3, 4, 4, 4, 5],
        }[j][a]
        assert cap <= j
        if j <= 2:
            assert cap <= a
        if j in (3, 4):
            assert cap <= 2 * a and 2 * cap <= a + j
        if j == 5:
            assert 3 * cap <= a + 10
    cols = [
        (i, k, l)
        for i, k, l in product(range(w + 1), range(w // 2 + 1), range(w // 3 + 1))
        if w - a <= i + 2 * k + 3 * l <= w and (i + 2 * k + 3 * l < w or i + k + l >= j)
    ]
    target = [
        [int(t == c) for c in cols]
        for t in cols
        if sum(t) == j and t[0] + 2 * t[1] + 3 * t[2] == w
    ]
    assert target
    h = w - j + cap
    rows = []
    for y, z, r in product(range(h + 1), range(h // 2 + 1), range(h // 3 + 1)):
        if y + 2 * z + 3 * r > h:
            continue

        def entry(i, k, l, y=y, z=z, r=r):
            a1, a2 = y - k, z - l
            t = i if basis == 0 else w - i - k - l
            if min(a1, a2) < 0 or a1 + a2 + r > t:
                return 0
            return (
                (-1) ** (a2 if basis == 0 else a1 + r)
                * comb(t, a1)
                * comb(t - a1, a2)
                * comb(t - a1 - a2, r)
            )

        rows.append([entry(*c) for c in cols])
    assert block_rank(rows) == block_rank(rows + target)
    return len(cols), block_rank(rows)


def blocks():
    count = 0
    for w in (3, 4, 5):
        for j in [1] if w == 3 else range(2, w + 1):
            results = []
            for a in range(w + 1):
                u = check(w, j, a, 0)
                assert u == check(w, j, a, 1)
                results.append(u)
                count += 1
            print(w, j, results)
    print("checked in both bases", count)


def alpha(r):
    return min(F(D, r - 1), F(2 * D, 3 * [0, 0, 1, 2, 2, 3, 4, 4, 5, 6, 7, 7, 8][r]))


# (divisor for bonus, intercept, denominator in energy)
pars = {1: (1, 0, 1), 2: (1, 0, 1), 3: (3, 3, 6), 4: (3, 4, 6), 5: (3, 10, 3)}


@cache
def tables(j, d):
    p, a, u = pars[j]
    lim = p * j - a
    opts = []
    for r in range(2, d + 1):
        al = alpha(r)
        assert 0 <= al and 2 * al * (r - 1) <= n
        for z in range(lim + 1):
            if j in (3, 4) and z == 1:
                continue
            for e in range(r + 1):
                if z > (min(e, 3 * (r - e)) if j == 5 else min(e, r - e) * p):
                    continue
                cost = (
                    r * D
                    + (al * (e * (e - 1) + (z * z + u - 1) // u - r * (r - 1) // 2))
                    // 1
                )
                opts.append((r, z, e, cost))
    # key = (degree spent, capped extra, sum of e)
    dp = {(0, 0, 0): 0}
    for _ in range(j):
        nxt = dp.copy()
        for (r, z, e), cost in dp.items():
            for r1, z1, e1, cost1 in opts:
                if r + r1 > d:
                    continue
                key = (r + r1, min(z + z1, lim), e + e1)
                nxt[key] = min(nxt.get(key, 10**15), cost + cost1)
        dp = nxt
    tab = {}
    for (_, z, e), cost in dp.items():
        for c in range(j + 1):
            loss = c + e + min(j, (z + a + (c if j == 5 else p * c)) // p)
            tab[loss] = min(tab.get(loss, 10**15), cost + j * D + n * c)
    return tab.items()


def layers():
    m = 4000
    H, V, W, L = P = (40000000, 5440, 2352, 576)
    N, J = b.moments(*P)
    results = []
    for w in (3, 4, 5):
        per = []
        for d in range((w + 2) // 3, (12 if w == 5 else 13) + 1):
            K0 = b.moments(H - hmax, V - d, W - w, L - 1)[0]
            theta = K0 // (N - K0)
            js = [1] if w == 3 else list(range(2, min(w, d) + 1))
            for h in (d, hmax):
                Q = H - h, V - d, W - w, L - 1
                assert Q[0] >= Q[1] > 0
                K, J1 = b.moments(*Q)
                M = N - K
                assert theta > 0 and 0 < theta * M <= K
                for lam in range(d - min(js) + 1):
                    frac = (100 if lam < 5 else 80) if w == 3 else 75
                    o = theta * lam * frac // 100
                    for t in range(lam + 1):
                        q = m + o - theta * t
                        v = q - t - round(F(735 * (d - lam), 1000))
                        ro, ri = b.rank(q, *P), b.rank(v, *Q)
                        s = b.rank(v + 1, *Q) - ri
                        assert 0 < v <= q and 0 < s < K
                        prefix = (
                            M * (m + o) * A
                            - D * (J - J1)
                            + (K - M * theta) * D * lam
                            - n * (ro - ri - (q - v - t) * s)
                        )
                        for j in js:
                            if lam + j > d:
                                continue
                            value, g, cost = min(
                                (K * credit - n * s * x, x, credit)
                                for x, credit in tables(j, d - lam - j)
                            )
                            margin = prefix + value
                            assert margin > 0
                            per.append(
                                (
                                    margin // (m * M),
                                    w,
                                    d,
                                    j,
                                    h,
                                    lam,
                                    t,
                                    g,
                                    theta,
                                    q,
                                    v,
                                    cost,
                                )
                            )
        for j in sorted({r[3] for r in per}):
            print("layer", w, j, min(r for r in per if r[3] == j))
        results += per
    print("total layers", len(results), min(results))


# w, first and last degree, common caps m,H,V,W,L. Only (5,13)
# has the extra cap on t+x, whose actual maximum on f is d+r.
signed_profiles = [
    (3, 14, 20, 4000, 100000000, 5440, 2960, 720),
    (4, 14, 20, 4000, 100000000, 5440, 2720, 720),
    (5, 13, 20, 6000, 36000000, 8160, 3600, 1080),
    (6, 2, 8, 2000, 4000000, 2720, 980, 400),
    (6, 9, 20, 2000, 4000000, 2720, 1060, 400),
]


def signed_interval(w, d, l, r, m, P, left, right):
    N, J = b.moments(*P)

    def inner(h):
        return tuple(
            x - y if x is not None else None for x, y in zip(P, (h, d, w, l, 2, d + r))
        )

    Kmax = b.moments(*inner(right))[0]
    u = Kmax // (N - Kmax) - (2 if w == 4 else 0)
    o = (u * (735 * max(d, 4) + 450) + 500) // 1000
    assert u > 0 and d <= left <= right <= hmax
    for h in [left, right]:
        Q = inner(h)
        assert Q[0] >= Q[1]
        K, J1 = b.moments(*Q)
        M = N - K
        assert 0 < M * u <= K
        base = (
            M * ((m + o) * A - u * (A - D)) + (K - M * u) * D * max(d, 4) - D * (J - J1)
        )
        for g in range(d + w + 1):
            q = m + o - u * g
            assert q > g
            value = base - n * (b.rank(q, *P) - b.rank(q - g, *Q))
            yield value // (m * M), w, d, l, r, h, g, u, o


def signed():
    count = 0
    for w, lo, hi, m, H, V, W, L in signed_profiles:
        out = []
        for d in range(lo, hi + 1):
            P = (H, V, W, L, None, 10320) if (w, d) == (5, 13) else (H, V, W, L)
            for r in range(w + 1 if len(P) == 6 else 1):
                for l in range(1, w // 3 + 1):
                    intervals = [(d, 1150), (1151, hmax)] if w == 6 else [(d, hmax)]
                    for x, y in intervals:
                        out.extend(signed_interval(w, d, l, r, m, P, x, y))
        print("signed", w, lo, hi, len(out), min(out))
        assert min(out)[0] > 0
        count += len(out)
    print("total signed", count)


def add(u, v):
    return tuple(a + c for a, c in zip(u, v, strict=True))


@cache
def vec(body, section_caps):
    a, d, w = body
    assert a > d > w + 2 and 7 * a < k and k * a >= n - A + 1
    out = tuple(x * C / b.factor for x in b.vector(body, section_caps))
    for i in range(3):
        u = tuple(int(i == j) for j in range(3))
        exact = diff(
            lambda x: diff(lambda y: vol(y, 5), x, section_caps), (a, d, w + 2), u
        )
        assert out[i] == C * exact / 20 and out[i] > 0
    return out


def prefix(w):
    # Every survivor contains a third jet, so reserve just three index units.
    assert w in (0, 3)
    H = height(0)[0]
    assert H == 4104
    a, d, c = H, 130, 57
    v = 2 * a * d - d * d
    assert 40 * H + B1 * v + B2 * (3 * c * (v - a * c) + c**3) < 10**30
    order2 = tuple(C * x / 4 for x in b.gradient((a, d, c)))
    for i, price in enumerate(order2):
        assert (
            price
            == C
            * diff(lambda t: vol(t, 4), (a, d, c), [int(j == i) for j in range(3)])
            / 4
        )
    s = vec(G, G)
    prices = [
        order2,
        s,
        add(s, vec(G, (30000, 339, 145))),
        add(s, vec(T, (400000, 1834, 810))),
    ]
    prices.append(vec((H, 130, 31), (9000, 217, 93)))
    for e in range(32, 56 - w):
        prices.append(vec((H, 130, e), (height(e)[0], 130, 55)))
    maximum = tuple(map(max, *prices))
    assert maximum == prices[-1]
    R = H, 130, 55 - w
    return ceil(10**30 + w * s[2] + b.dot(R, maximum)), R[2]


def graph(w, h, d, H, V, W, L):
    p = H + (h - 1) * L + h, V + (d - 1) * L + d, W + (w - 3) * L
    y = (2 * h - 2, 2 * d - 2, 5) if w == 5 else (h - 1, d - 1, w - 2)
    assert y[0] > y[1] > y[2] > 0 and k * y[0] >= n - A + 1
    v = section(y, p)
    print("graph", w, d, y, p, v)
    return v


def prices():
    results = [(prefix(0)[0], 0)]
    print("no survivor", prefix(0))
    for w, lo, hi, _, H, V, W, L in signed_profiles:
        if w < 6:
            small = graph(w, hmax, lo - 1, 40000000, 5440, 2352, 576)
            large = graph(w, hmax, hi, H, V, W, L)
            terminal = max(small, large)
        elif lo == 2:
            body = (hmax, 20, 6)
            terminal = ceil(b.dot(body, vec(body, (4000000, 2720, 1060))))
        else:
            continue
        p, e = prefix(3)
        results.append((p + terminal, w))
        print("cost", w, e, p, terminal, p + terminal)
    worst = max(results)
    print("maximum", worst, "remaining", B - worst[0])
    assert worst[0] <= B


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parts = (initial, blocks, layers, signed, prices)
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--only", choices=[f.__name__ for f in parts])
    args = parser.parse_args()
    for f in parts:
        if args.only is None or f.__name__ == args.only:
            f()


if __name__ == "__main__":
    main()
