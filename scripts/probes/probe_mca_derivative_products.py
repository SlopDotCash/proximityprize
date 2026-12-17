"""Price the graph with two auxiliary products of derivatives."""

import argparse
from fractions import Fraction as Q
from functools import cache
from itertools import pairwise, product
from math import ceil, comb

import probe_mca_mixed_graph as g
import probe_mca_pooled_degrees as br
from probe_mca_mixed_graph import dot, maximum, plus, scale, sub, vec
from probe_mca_reserved_degree import costs, debit

n, k, D, B = g.n, g.k, g.D, g.B
A = 729192939
W = 62
V = 146
indices = (0, *range(32, 63))


@cache
def height(e, A):
    assert (108 * A - 1) // D == V and e in indices
    sums = costs(W, 17, 34, 28, 57, m=108, V=V, Fcap=184)

    def net(H):
        N, J, R = [(H + 1) * u - v for u, v in zip(*sums, strict=True)]
        d = (e + 2) // 3
        loss = debit((108, H, V, W, 17, 184), (d, d, e, 1), A) if e else 0
        return 108 * A * N - D * J - n * R - (A - D) * loss

    slope = net(201) - net(200)
    assert slope > 0
    H = 200 - net(200) // slope
    assert H > 201 and net(H) > 0 >= net(H - 1)
    return H, net(H)


@cache
def vol5(v):
    # 259200 times ordinary five-volume, with all input lengths scaled by 24.
    h, d, w, *cuts = scale(24, v)
    if not cuts:
        return 10 * w**3 * (360 * (2 * h * d - d * d) - 330 * h * w + 85 * w * w)
    f, a, c = cuts
    z0 = w + d - f
    total = -1080 * z0**4 * (5 * (h - d) + z0)
    for band, (lo, hi) in enumerate([(0, 3 * a // 2), (3 * a // 2, c)]):
        for i, m in enumerate((7, 32, 12, 32, 7)):
            z = lo + (hi - lo) * i // 4
            l = z // 3 if band == 0 else 2 * a - z
            b = w - z
            x = 2 * w - l
            total += (
                15
                * (hi - lo)
                * m
                * b
                * l
                * (96 * h * d - 24 * h * x + 3 * x * x + 4 * b * b + l * l - 48 * d * d)
            )
    return total


def mix(*rows):
    assert len(rows) == 5
    acc = 0
    zero = (0,) * len(rows[0])
    for flags in product(range(2), repeat=5):
        point = plus(zero, *(v for v, i in zip(rows, flags, strict=True) if i))
        acc += (-1) ** (5 - sum(flags)) * vol5(point)
    return Q(acc, 259200 * 24**5)


def chamber(v):
    h, d, w, *cuts = v
    assert h >= d >= w >= 0
    if cuts:
        f, a, c = cuts
        assert (
            f >= 2 * w
            and w >= f - d
            and 2 * (f - d) >= w
            and 4 * (f - d) >= 4 * w - 3 * a
        )
        assert 2 * w >= 2 * c >= 3 * a and 2 * a >= c >= 0


@cache
def projected(P, U):
    size = len(P)
    R = (1, 1, 4, 3, 3, 5)[:size]
    T = (1, 1, 3, 2, 2, 3)[:size]
    G = plus(P, sub(R, T))
    E = sub(G, T)
    A2 = sub(E, T)
    G0 = sub(G, R)
    for v in (
        U,
        G,
        G0,
        E,
        sub(E, R),
        A2,
        sub(A2, R),
        sub(scale(3, E), R),
        sub(scale(2, E), A2),
    ):
        chamber(v)

    def coef(i):
        v = tuple(int(j == i) for j in range(size))

        def term(a, b):
            return mix(v, U, G0, a, b)

        return (
            mix(v, U, E, E, E)
            + term(E, E)
            + term(sub(E, R), plus(scale(2, E), G)) / 4
            + term(sub(E, R), sub(A2, R)) / 6
        )

    ans = tuple(coef(i) for i in range(size))
    assert min(ans) > 0
    return ans


G = 2300, 44, 14


# h, 100 times the weight in units D, w, last power, t+x, numerator over 300 if reduced
def c(h, d, w, l=1, g=None, b=0):
    return h, 100 * d, w, l, g or max(min(h, d), 2 * ((w + 2) // 3)), b


# zero denotes the actual primary height. Names B exempt from freeze.
rows = [
    ("B1", (0, 146, 31), 150, 7300, 87, 23, 257, [c(63, 63, 3), c(7, 7, 20)]),
    (
        "B2",
        (0, 62, 19),
        240,
        14000,
        139,
        36,
        410,
        [c(2301, 1, 3), c(45, 45, 3), c(5, 5, 15)],
    ),
    ("E1", G, 450, 65000, 261, 68, 770, [c(31, 31, 3), c(4, 4, 10)]),
    ("E2", (2300, 30, 9), 1500, 300000, 870, 225, 2565, [c(24, 24, 3), c(3, 4, 8)]),
    ("M1", (2300, 23, 7), 2600, 800000, 1560, 403, 4420, [c(23, 23, 3), c(21, 21, 4)]),
    ("M2", (2300, 20, 7), 2600, 800000, 1492, 439, 4446, [c(8, 8, 7), c(3, 8, 7, 2)]),
    (
        "I",
        (2300, 10, 7),
        2800,
        650000,
        1607,
        473,
        4788,
        [c(700, 5, 7), c(3, 4, 7, b=100)],
    ),
    ("P1", (2300, 19, 3), 7100, 2700000, 4004, 760, 12162, [c(11, 11, 6, 2)]),
    ("P0", (2300, 9, 3), 4000, 1800000, 2260, 420, 6840, [c(1, 4, 3, b=51)]),
    (
        "P2",
        (2300, 9, 3),
        9000,
        4600000,
        5076,
        963,
        15417,
        [c(2, 8, 6, 2, b=103), (400, 954, 6, 2, 4, 0)],
    ),
    ("P3", (399, 9, 3), 13000, 14600000, 7332, 1391, 22269, [(2, 954, 6, 2, 4, 0)]),
]
# w,d,lower weight, h ceiling,m,H,V,W,L
signed = [(3, d, d, 2300, 2000, 1500000, 2720, 1300, 360) for d in (21, 22)] + [
    (7, d, max(d, 5), 700, 2000, 2100000, 2720, 980, 400) for d in range(3, 8)
]


def pop2(V, W, L, F):
    if min(V, W, L, F) < 0:
        return 0, 0
    top = min(L, W // 3, V, F // 2)
    if top < 0:
        return 0, 0
    # x cut list incl end+1, (slope, intercept) on l=2u+p.
    n = j = 0
    for p in [0, 1]:
        end = (top + 2 - p) // 2
        if end <= 0:
            continue
        lines = [
            (2, p),
            (-4, W - 2 * p + 1),
            (0, min(V, F // 2) + 1),
            (-1, (W - p) // 2 + 1),
            (0, F - V + 1),
        ]
        cuts = {0, end}
        for h, (a, b) in enumerate(lines):
            for c, d in lines[:h]:
                if a == c:
                    continue
                z = (d - b) // (a - c) + 1
                if 0 < z < end:
                    cuts.add(z)

        def sample(u, p=p):
            l = 2 * u + p
            hi = min(V, W - 2 * l, F // 2) + 1
            b = (W - l) // 2 + 1
            g = F - V + 1
            x = l
            n = j = 0
            while x < hi:
                y = hi
                if x < b:
                    y = min(y, b)
                if x < g:
                    y = min(y, g)
                # j multiplicity A+B*x, t count C+E*x, t endpoints sum G+Q*x
                a, r = (1 - l, 1) if x < b else (1 + W - 2 * l, -1)
                c, e, z, q = (1 + V, -1, V, 1) if x < g else (1 + F, -2, F, 0)
                s0 = y - x
                s1 = (y + x - 1) * s0 // 2
                s2 = ((2 * y - 1) * y * (y - 1) - (2 * x - 1) * x * (x - 1)) // 6
                s3 = s1 * (y * (y - 1) + x * (x - 1)) // 2
                c0 = a * c
                c1 = a * e + r * c
                c2 = r * e
                nn = c0 * s0 + c1 * s1 + c2 * s2
                n += nn
                j += nn * z + q * (c0 * s1 + c1 * s2 + c2 * s3)
                x = y
            return n, j

        cs = sorted(cuts)
        for a, b in pairwise(cs):
            seq = [sample(u) for u in range(a, min(a + 6, b))]
            for z in range(1, len(seq) + 1):
                v = comb(b - a, z)
                n += v * seq[0][0]
                j += v * seq[0][1]
                seq = [(y - x, t - s) for (x, s), (y, t) in pairwise(seq)]
    return n, j


def debt(H, V, W, L, F):
    if min(H, V, W, L, F) < 0:
        return 0
    a, b0 = pop2(min(H, V), W, L, F)
    assert b0 % 2 == 0
    return (H + 1) * a - b0 // 2


# Local losses on the product are evaluated with the exact t+x cut.
def intermediate(A=A, rows=rows):
    for name, body, m, H, w, l, f, corners in rows:
        v = (m * 729175000 - 1) // D
        assert D * v < m * A
        P = H, v, w, l, None, f
        N, J = br.moments(*P)
        assert N == debt(H, v, w, l, f)
        R = br.rank(m, *P)
        raw = m * A * N - D * J - n * R
        worst = raw
        for h, z, index, last, cut, tight in corners:
            beta = D * tight // 300 if tight else A - D
            loss = 0
            for u in range(1, min(H // h, w // index, l // last) + 1):
                y = (m * A - 1 - u * (D * z // 100) - (u - 1) * beta) // D
                if y < 0:
                    break
                t = (H - u * h, y, w - u * index, l - u * last, f - u * cut)
                value = debt(*t)
                if u == 1:
                    assert value == br.moments(*t[:4], None, t[4])[0]
                loss += value
            worst = min(worst, raw - beta * loss)
        print(name, m, *P, body, N, J, R, raw - worst, worst)
        assert worst > 0


def singles(A=A):
    for w, d, e, hh, m, H, v, r, l in signed:
        P = H, v, r, l
        N, J = br.moments(*P)
        assert w == 3 or 3 * (l - 2) >= r - w
        Kmin = br.moments(H - hh, v - d, r - w, l - 1)[0]
        u = Kmin // (N - Kmin)
        o = (u * (735 * e + 450) + 500) // 1000
        values = []
        for h in (d, hh):
            inner = H - h, v - d, r - w, l - 1
            K, T = br.moments(*inner)
            M = N - K
            assert M > 0 and K >= M * u > 0 and m + o > u
            base = M * ((m + o) * A - u * (A - D)) + (K - M * u) * D * e - D * (J - T)
            for order in range(d + w + 1):
                q = m + o - u * order
                assert q > order
                val = base - n * (br.rank(q, *P) - br.rank(q - order, *inner))
                assert val > 0
                values.append((val // (m * M), h, order))
        print("single", w, d, u, o, len(values), min(values))


def terminal(A=A):
    count = 0
    for profile in g.profiles:
        values = []
        for row in g.rows(*profile):
            slack, slope = row[-2:]
            value = slack + (A - g.terminal_marks) * slope
            assert value > 0 and slope > 0
            values.append(value // slope)
        print("terminal", *profile[:3], len(values), min(values))
        count += len(values)
    assert count == 15294


def terminal_fee(profile, A):
    w, _lo, d, nt, _m, H, v, index, _l = profile
    if w != 6:
        return g.price(profile)
    body = (2300, d, 6)
    return ceil(dot(body, vec(body, (H, v, index), A))) + (
        2 * (2 * k - 1) * 20 * 2300 if nt else 0
    )


def pool(H, A, rows=rows):
    d, w = 146, 64
    tau = Q(k * n, A)
    C2 = 3 * tau**2 + 2 * tau + 1
    C = 4 * k**3 + 2 * C2
    j0 = (d * (2 * tau + 1), (H - d) * (2 * tau + 1), 0)
    j1 = scale(
        C2, (2 * d * w - w * w, 2 * w * (H - d), d * (2 * H - d) - 2 * H * w + w * w)
    )
    j2 = scale(
        C / 8,
        (
            6 * w * w * (2 * d - w),
            12 * w * w * (H - d),
            12 * w * (2 * H * d - d * d) - 18 * H * w * w + 7 * w**3,
        ),
    )
    S = vec((2300, 44, 14), (2300, 44, 14), A)

    opts = [j0, j1, j2, S]
    for name, (a, d, w), m, h, z, _, _, _ in rows:
        v = (m * 729175000 - 1) // D
        p = vec((a or H, d, w), (h, v, z), A)
        opts.append(p if name.startswith("B") else plus(p, S))
    for w, d, _, h, _, x, y, z, _ in signed:
        opts.append(plus(S, vec((h, max(d, 10), w), (x, y, z), A)))
    return maximum(*opts), S, 2 * C2 / C


def le(u, v):
    assert all(a <= b for a, b in zip(u, v, strict=True)), (u, v)


zero = (0,) * 6
U = [
    (1, 1, 0, 1, 0, 0),
    (1, 1, 1, 2, 0, 0),
    (1, 1, 2, 2, 1, 2),
    (1, 1, 3, 2, 2, 3),
    (1, 1, 4, 3, 3, 5),
]
h, R = U[3:]
inc = maximum(zero, *(sub(y, x) for x, y in pairwise(U)))
assert plus(h, inc) == R


def recurrence(b):
    G = plus(b, inc)
    E = sub(G, h)
    L = sub(E, h)
    for y in [R, E, L, G]:
        assert min(y) > 0
    for i in range(5):
        # ordinary shift, including action on the coefficient field
        le(sub(plus(b, inc), h), E)
        le(U[i], E)
    S = sub(b, h)
    F = sub(S, h)
    K = sub(F, h)
    assert plus(R, F) == E and plus(R, K) == L
    le(S, E)
    # J0, J1 in J0 + R J1 + R^2 F
    J0 = plus(G, inc)
    J1 = maximum(plus(S, inc), sub(b, U[2]))
    le(J0, plus(E, R))
    le(J1, E)

    # 3r + q1 + 2q2 is appended as one more grade.
    def ck(y, w, items):
        for term, cost in items:
            le(term + (cost,), plus(y, E) + (w + 1,))

    ck(zero, 0, [(S, 0), (plus(S, inc), 0), (sub(G, h), 0), (E, 1)])
    ck(R, 3, [(J0, 0), (plus(J1, R), 3), (plus(E, R), 4)])
    for a, c, y in [(F, 1, E), (K, 2, L)]:
        nxt = (L, 2) if c == 1 else (plus(R, sub(K, h)), 3)
        ck(
            y,
            c,
            [
                (plus(G, a, inc), 0),
                (plus(G, nxt[0]), nxt[1]),
                (plus(a, J0), 0),
                (plus(y, J1), c),
                (plus(y, E), c + 1),
            ],
        )
    for j in range(3):
        shift = maximum(zero, *(sub(U[t + 1], U[t]) for t in range(j + 1)))
        prior = sub(b, h)
        ss = sub(prior, U[j])
        le(ss, E)
        le(plus(ss, shift), E)
        le(sub(plus(prior, scale(2, shift)), U[j + 1]), E)
    assert 7 * b[0] < 2**29


def prices(A, verbose=True, *, primary_height=None, rows=rows, last=62):
    H = height(0, A)[0]
    if primary_height is not None:
        assert primary_height >= H
        H = primary_height
    assert 59 <= last <= 62
    P = (H, V, W)
    units, S, r = pool(H, A, rows)
    fees = [terminal_fee(row, A) for row in g.profiles]
    if verbose:
        print("charges", *fees, "units", *units, "frozen", *S)
    out = []
    surv = []
    for e in indices:
        if e > last:
            continue
        h, margin = height(e, A)
        if e:
            L = (H, V, max(58, e), 184, 34, 57) if e >= 54 else (H, V, e)
            U = (h, V, W, 184, 34, 57)[: len(L)]
            recurrence((H, V, max(58, e) if e >= 54 else e, 184, 34, 57))
            row = projected(L, U)
            assert all(2592 % x.denominator == 0 for x in row)
            if verbose:
                print("mixed", e, *row)
            x = scale((k + 4) ** 3, row)
            border = scale(r, vec(L[:3], U[:3], A))
            p = plus(x, border + (0,) * (len(L) - 3))
            a = dot(P[:2], maximum(units[:2], p[:2])) + e * p[2] + dot(L[3:], p[3:])
        else:
            a = dot(P[:2], units[:2])
        base = ceil(40 * H + a + (W - e) * units[2])
        if verbose:
            print("case", e, h, margin, base, B - base)
        out.append((base, e))
        for profile, fee in zip(g.profiles, fees, strict=True):
            w, d = profile[:2]
            if e + w <= W:
                surv.append((base + fee - (w * (units[2] - S[2])) // 1, e, w, d))
    if verbose:
        print("counts", len(out), len(surv))
    assert len(out) == last - 30 and len(surv) == 220
    assert units[2] - S[2] >= 14 * 10**35
    return A, H, max(out), B - max(out)[0], max(surv)


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    parts = (intermediate, singles, terminal)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", choices=[p.__name__ for p in parts] + ["prices"])
    args = parser.parse_args()
    for part in parts:
        if args.only is None or part.__name__ == args.only:
            part()
    if args.only in (None, "prices"):
        result = prices(A)
        print(result)
        print("first failure at least", n + 1 - A)
        assert max(result[2][0], result[4][0]) <= B
        assert result[2] == (154093407946446601496394075237470082239, 62)
        assert result[4] == (146768933178973831734261636633424080638, 54, 6, 16)
        control = prices(A - 1, False)
        assert control[2][0] > B
        print("one fewer mark", control)


if __name__ == "__main__":
    main()
