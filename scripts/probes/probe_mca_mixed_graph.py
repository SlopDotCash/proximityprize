"""Verify the half-rate interpolation, mixed graph and Newton comparisons."""

import argparse
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import ceil, comb, gcd

import probe_mca_pooled_degrees as br
from probe_mca_reserved_degree import check, costs, debit
from probe_mca_shared_price import diff, section, vol

n, k, D, B = br.n, br.k, br.D, br.B
A = 729394000
# The last comparison is replayed at a lower number of marks, with a larger price.
terminal_marks = 729200000
indices = (0, *range(30, 59))
stages = {
    "Bridge": (
        (180, 9200, 244, 105, 27, 308),
        [(2301, 1, 3, 1), (45, 45, 3, 1), (5, 5, 15, 1)],
    ),
    "Early": ((350, 100000, 475, 199, 54, 598), [(31, 31, 3, 1), (3, 4, 9, 1)]),
    "Small": ((650, 140000, 883, 370, 100, 1111), [(3, 4, 8, 1)]),
    "Degree": ((2600, 1100000, 3532, 1560, 403, 4445), [(21, 21, 3, 1)]),
    "Index": ((2600, 1100000, 3532, 1469, 416, 4445), [(3, 4, 7, 1)]),
    "Pair": ((2600, 1100000, 3532, 1469, 273, 4445), [(2, 8, 6, 2)]),
}


@cache
def height(w):
    assert w in indices and (102 * A - 1) // D == 138
    sums = costs(58, 16, 32, 26, 53, m=102, V=138, Fcap=174)

    def net(H):
        N, J, R = [(H + 1) * x - y for x, y in zip(*sums)]
        d = (w + 2) // 3
        charge = debit((102, H, 138, 58, 16, 174), (d, d, w, 1), A) if w else 0
        return 102 * A * N - D * J - n * R - (A - D) * charge

    slope = net(201) - net(200)
    assert slope > 0
    H = 200 - net(200) // slope
    assert H > 201 and net(H) > 0 >= net(H - 1)
    return H, net(H)


def initial():
    print("primary sums", costs(58, 16, 32, 26, 53, m=102, V=138, Fcap=174))
    for e in indices:
        print("index", e, *height(e))
    for name, (p, corners) in stages.items():
        m, H, V, W, L, F = p
        assert V * D < m * A
        N, J = br.moments(H, V, W, L, None, F)
        R = br.rank(m, H, V, W, L, None, F)
        losses = [debit(p, c, A) for c in corners]
        net = m * A * N - D * J - n * R - (A - D) * max(losses)
        print(name, N, J, R, losses, net)
        assert net > 0


# w, first and last degree, use Newton, m,H,V,W,L
profiles = [
    (3, 1, 13, True, 5000, 60000000, 6800, 3000, 720),
    (3, 14, 20, False, 4000, 100000000, 5440, 2960, 720),
    (4, 2, 14, True, 5000, 60000000, 6800, 3000, 720),
    (4, 15, 20, False, 6000, 140000000, 8160, 4200, 1080),
    (5, 2, 15, True, 3000, 12000000, 4080, 1788, 432),
    (5, 16, 20, False, 4000, 24000000, 5440, 2520, 720),
    (6, 2, 15, True, 1100, 1500000, 1496, 616, 158),
    (6, 16, 20, False, 1700, 2300000, 2312, 1020, 340),
]


def alpha(w, r):
    if w == 5 and r == 9:
        return Q(D, 8)
    if w == 4 and r == 10:
        return Q(D, 10)
    return min(Q(D, r - 1), Q(2 * D, 3 * [1, 2, 2, 3, 4, 4, 5, 6, 7, 7, 8, 9][r - 2]))


caps = {
    (3, 1): (0, 1),
    (4, 2): (0, 1, 2),
    (4, 3): (0, 2, 2, 3),
    (4, 4): (0, 2, 3, 3, 4),
    (5, 5): (0, 3, 4, 4, 4, 5),
    (6, 3): (0, 1, 2, 3),
    (6, 5): (0, 2, 3, 4, 4, 5),
    (6, 6): (0, 3, 4, 5, 5, 5, 6),
}


def cap(w, j):
    return caps.get((w, j), caps.get((4, j)))


@cache
def packets(r, low=(1, 1)):
    result = [()]
    for u in range(1, r):
        for v in range(1, r - u + 1):
            if (u, v) >= low and gcd(u, v) == 1:
                result.extend(((u, v),) + rest for rest in packets(r - u - v, (u, v)))
    return tuple(result)


@cache
def local(w, r):
    opts = []
    for pairs in packets(r):
        e0 = sum(u for u, v in pairs)
        e1 = r - sum(v for u, v in pairs)
        extra = sum(min(u * y, v * x) for u, v in pairs for x, y in pairs)
        for e in range(e0, e1 + 1):
            assert 0 < 2 * alpha(w, r) * (r - 1) <= n
            cost = r * D + (alpha(w, r) * (e * (e - 1) + extra - r * (r - 1) // 2)) // 1
            opts.append((e, pairs, cost))
    return opts


@cache
def merged(w, room, limit, bottom=1):
    out = {(0, ()): 0}
    for mult in range(bottom, min(limit, room // 2) + 1):
        for r in range(2, room // mult + 1):
            for (e, pairs), p in merged(w, room - mult * r, limit, mult + 1).items():
                for x, y, v in local(w, r):
                    key = e + mult * x, tuple(sorted(pairs + y * mult))
                    out[key] = min(out.get(key, 10**16), p + mult * v)
    return out


@cache
def loss(w, j, c, pairs):
    t = cap(w, j)
    a = c
    rem = sum(v for u, v in pairs)
    best = t[min(a, len(t) - 1)] + rem
    for u, v in sorted(set(pairs), key=lambda uv: Q(*uv)):
        m = pairs.count((u, v))
        a += u * m
        rem -= v * m
        best = min(best, t[min(a, len(t) - 1)] + rem)
    return best


@cache
def tab(w, j, room):
    ret = {}
    for (e, pairs), cost in merged(w, room, j).items():
        for c in range(j + 1):
            x = e + c + loss(w, j, c, pairs)
            ret[x] = min(ret.get(x, 10**16), cost + j * D + n * c)
    return tuple(ret.items())


def rows(w, first, last, nt, m, H, V, W, L):
    A = terminal_marks
    P = H, V, W, L
    N, J = br.moments(*P)
    for d in range(first, last + 1):
        for ell in range(1, w // 3 + 1):

            def inner(h, d=d, ell=ell):
                return H - h, V - d, W - w, L - ell

            Km = br.moments(*inner(2300))[0]
            u = Km // (N - Km)
            for h in (d, 2300):
                inner_caps = inner(h)
                K, T = br.moments(*inner_caps)
                M = N - K
                assert H - h >= V - d > W - w > 0 and 0 < u * M <= K and M > 0
                base = (w, d, ell, h, N, J, K, T, u)
                if not nt:
                    B = m + (u * (735 * d + 450) + 500) // 1000
                    gain = M * (B * A - u * (A - D)) + (K - u * M) * d * D - D * (J - T)
                    for g in range(d + w + 1):
                        q = B - u * g
                        assert q > g
                        R, S = br.rank(q, *P), br.rank(q - g, *inner_caps)
                        yield base + (g, B, R, S, gain - n * (R - S), M * (B - u))
                    continue
                for lam in range(d - (w + 2) // 3 + 1):
                    B = m + (
                        u * lam
                        if w == 3 and lam < 5
                        else 4 * u * lam // 5
                        if w == 3
                        else 3 * u * lam // 4
                    )
                    for t in range(lam + 1):
                        q = B - u * t
                        v = q - t - round(Q(735 * (d - lam), 1000))
                        R, S = br.rank(q, *P), br.rank(v, *inner_caps)
                        s = br.rank(v + 1, *inner_caps) - S
                        assert 0 < v <= q and 0 < s < K
                        gain = (
                            M * B * A
                            + (K - u * M) * D * lam
                            - D * (J - T)
                            - n * (R - S - (q - v - t) * s)
                        )
                        for j in [1] if w == 3 else range(2, min(w, d - lam) + 1):
                            extra = min(
                                K * cost - n * s * z
                                for z, cost in tab(w, j, d - j - lam)
                            )
                            yield base + (lam, t, j, B, R, S, s, gain + extra, M * B)


def blocks():
    count = 0
    for w in range(3, 7):
        for j in [1] if w == 3 else range(2, w + 1):
            t = cap(w, j)
            for a in range(w + 1):
                bound = t[min(a, len(t) - 1)]
                assert check(w, j, a, 0, bound) == check(w, j, a, 1, bound)
                count += 1
    print("blocks in two bases", count)


def terminal():
    seen = set()
    count = 0
    for profile in profiles:
        w, lo, hi, *_ = profile
        results = list(rows(*profile))
        tight = min(results, key=lambda z: Q(z[-2], z[-1]))
        assert all(t[-2] > 0 and t[-1] > 0 for t in results)
        print("terminal", w, lo, hi, len(results), tight[-2] // tight[-1], tight)
        count += len(results)
        for d in range(lo, hi + 1):
            assert (w, d) not in seen
            seen.add((w, d))
    assert seen == {(w, d) for w in range(3, 7) for d in range((w + 2) // 3, 21)}
    assert count == 15294
    print("all terminal comparisons", count)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def plus(*rows):
    return tuple(map(sum, zip(*rows, strict=True)))


def maximum(*rows):
    return tuple(map(max, zip(*rows, strict=True)))


def scale(x, r):
    return tuple(x * i for i in r)


def chamber(T):
    h, d, w, r, f, a, c = T
    for y in [0, r]:
        H, V, W, F, U, C = h - y, d - y, w - 4 * y, f - 3 * y, a - 3 * y, c - 5 * y
        assert (
            H > V > W > 0
            and F > 2 * W
            and W > F - V > Q(W, 2)
            and 4 * (F - V) > 4 * W - 3 * U
        )
        assert 2 * W > 2 * C > 3 * U and 2 * U > C and U > 0


# Exact polynomial extension of the six-dimensional volume.
def quad(fn):
    return sum(fn(Q(i, 4)) * w for i, w in enumerate((7, 32, 12, 32, 7))) / 90


@cache
def volume(T):
    h, d, w, r, f, a, c = T
    if not r:
        return Q(0)

    def thick(y):
        H, V, W, F, U, C = h - y, d - y, w - 4 * y, f - 3 * y, a - 3 * y, c - 5 * y

        def band(z, lo):
            length = z / 3 - lo
            span = W - z
            x = W / 2 - (z / 3 + lo) / 4
            return (
                length
                * span
                / 2
                * (H * (V - x) + (x * x + span**2 / 12 + length**2 / 48 - V * V) / 2)
            )

        cut = 3 * U / 2
        interior = cut * quad(lambda t: band(t * cut, 0))
        interior += (C - cut) * quad(
            lambda t: (
                band(cut + t * (C - cut), 0)
                - band(cut + t * (C - cut), 2 * U - cut - t * (C - cut))
            )
        )
        gap = W + V - F
        return interior - (H - V) * gap**4 / 48 - gap**5 / 240

    out = r * quad(lambda u: thick(r * u))
    assert isinstance(out, Q)
    return out


@cache
def polar(E, G, U, v):
    # inclusion-exclusion of six arguments E,E,E,G,U,v
    return sum(
        (-1) ** (i + j + l + t)
        * comb(3, i)
        * volume(plus(scale(i, E), scale(j, G), scale(l, U), scale(t, v)))
        for i, j, l, t in product(range(4), range(2), range(2), range(2))
    )


def toric(H, H2):
    E = H - 1, 137, 56, 1, 173, 31, 52
    G = H, 138, 59, 1, 175, 33, 55
    U = H2, 138, 58, 0, 174, 32, 53
    for Z in [E, G, U]:
        chamber(Z)
    out = []
    for j in [0, 1, 2, 4, 5, 6]:
        v = tuple(int(i == j) for i in range(7))
        out.append(k**3 * polar(E, G, U, v))
    assert min(out) > 0
    # Check the affine expressions used by McaMixedGraph against the
    # volume calculation for each of the seven actual section heights.
    if H == 4032:
        intercept = (
            392393694,
            11771268616,
            61271337002,
            2029099968,
            13155465190,
            7879266201,
        )
        slope = (0, 729458, 3785896, 118720, 830439, 470098)
        assert H2 >= 4034
        assert tuple(out) == scale(k**3 // 8, plus(intercept, scale(H2 - 4034, slope)))
    return tuple(out)


zero = (0,) * 7
jets = [
    (1, 1, 0, 0, 1, 0, 0),
    (1, 1, 1, 0, 2, 0, 0),
    (1, 1, 2, 0, 2, 1, 2),
    (1, 1, 3, 0, 2, 2, 3),
    (1, 1, 4, 1, 3, 3, 5),
]


def sub(u, v):
    return plus(u, scale(-1, v))


def fits(u, v):
    return all(a <= b for a, b in zip(u, v))


def recurrence():
    H = height(0)[0]
    P = H, 138, 58, 0, 174, 32, 53
    E = H - 1, 137, 56, 1, 173, 31, 52
    G = H, 138, 59, 1, 175, 33, 55
    for b in range(4):
        M = P if b == 3 else sub(P, jets[3])
        S = sub(M, jets[b])
        Z = jets[b + 1]
        # D0 differentiates the coefficient, or advances one of the jets through b.
        shift = maximum(zero, *[sub(jets[i + 1], jets[i]) for i in range(b + 1)])
        assert fits(plus(M, shift), G)
        assert fits(jets[4], G)
        term1 = plus(S, shift)
        term2 = sub(plus(M, shift, shift), Z)
        assert fits(term1, E) and fits(term2, E)
        assert fits(Z, E) and fits(S, E)
        assert fits(plus(Z, scale(k - 1, E)), scale(k, E))
        assert fits(scale(7 * H, E), scale(k, E))
        print(A, "active", b, "recurrence slack", sub(E, maximum(term1, term2)))


def vec(body, U, marks=A):
    a, d, w = body
    assert a > d > w + 2 and 7 * a < k and a * k >= n - marks + 1
    tau = Q(k * n, marks)
    cost = 4 * k**3 + 2 * (3 * tau**2 + 2 * tau + 1)
    prices = scale(cost / br.factor, br.vector(body, U))
    for i, x in enumerate(prices):
        u = [int(t == i) for t in range(3)]
        h = diff(lambda t: diff(lambda r: vol(r, 5), t, U), (a, d, w + 2), u)
        assert x == cost * h / 20 and x > 0
    return prices


def price(row):
    w, _lo, hi, nt, _m, H, V, W, L = row
    if w == 6:
        body = (2300, hi, 6)
        f = ceil(dot(body, vec(body, (H, V, W), terminal_marks)))
    else:
        y = (4598, 2 * hi - 2, 5) if w == 5 else (2299, hi - 1, w - 2)
        p = H + 2299 * L, V + (hi - 1) * L, W + (w - 3) * L
        assert y[0] > y[1] > y[2] > 0 and k * y[0] >= n - terminal_marks + 1
        f = section(y, p)
    return f + (2 * (2 * k - 1) * 20 * 2300 if nt else 0)


def prices():
    assert A >= terminal_marks
    H = height(0)[0]
    P = H, 138, 58
    tau = Q(k * n, A)
    b1 = 2 * tau + 1
    b2 = 3 * tau**2 + b1
    cost = 4 * k**3 + 2 * b2
    h, d, c = H, 138, 60
    low = maximum(
        scale(b1 / 2, (2 * d, 2 * (h - d), 0)),
        scale(
            b2 / 3,
            (
                6 * c * d - 3 * c * c,
                6 * c * (h - d),
                6 * h * d - 3 * d * d - 6 * h * c + 3 * c * c,
            ),
        ),
        scale(
            cost / 4,
            (
                6 * c * c * d - 3 * c**3,
                6 * c * c * (h - d),
                12 * c * h * d - 6 * c * d * d - 9 * h * c * c + Q(7, 2) * c**3,
            ),
        ),
    )
    G = 2300, 44, 14
    S = vec(G, G)

    def pool(w):
        return maximum(
            low,
            vec((H, 138, w), (9200, 244, 105)),
            S,
            plus(S, vec(G, (100000, 475, 199))),
            plus(S, vec((2300, 30, 8), (140000, 883, 370))),
            plus(S, vec((2300, 30, min(7, w)), (1100000, 3532, 1560))),
        )

    full = pool(29)
    small = pool(6)
    fees = [price(row) for row in profiles]
    for row, fee in zip(profiles, fees, strict=True):
        print("charge", *row[:3], fee)
    out = []
    survivors = []
    for e in indices:
        U = height(e)[0], 138, 58
        if e < 52:
            p = maximum(full, vec((H, 138, e), U)) if e else full
            amount = dot(P, p)
            assert p[1] - S[1] >= 14 * 10**34 and p[2] - S[2] >= 140 * 10**34
        else:
            p = toric(H, U[0])
            border = scale(2 * b2 / cost, vec(P, U))
            print("mixed row", e, *p)
            assert all(x >= y for x, y in zip(p[:3], small))
            amount = (
                dot((H, 138, e, 174, 32, 53), p) + (58 - e) * small[2] + dot(P, border)
            )
            assert p[1] - S[1] >= 22 * 10**34 and small[2] - S[2] >= 110 * 10**34
        base = ceil(40 * H + amount)
        out.append((base, e))
        print("prefix", e, U[0], base)
        for row, fee in zip(profiles, fees, strict=True):
            w, d = row[:2]
            if e + w > 58:
                continue
            saved = (14 * d + 140 * w if e < 52 else 22 * d + 110 * w) * 10**34
            assert saved > fee
            survivors.append((base - saved + fee, e, w, d))
    control = ceil(40 * H + dot(P, vec(P, U)))
    print("old row", control)
    print("unreserved", max(out), "reserved", max(survivors), len(survivors))
    assert control > B and max(out)[0] <= B and max(survivors)[0] < max(out)[0]
    assert len(survivors) == 204
    assert max(out) == (153812955796986742648358580844193780307, 58)
    assert max(survivors) == (153634760836510360394310642529733667757, 52, 6, 16)
    print("left", B - max(out)[0], "first failure at least", n + 1 - A)


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parts = (initial, blocks, terminal, recurrence, prices)
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--only", choices=[p.__name__ for p in parts])
    args = parser.parse_args()
    for part in parts:
        if args.only is None or args.only == part.__name__:
            part()


if __name__ == "__main__":
    main()
