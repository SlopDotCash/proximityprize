"""Replay the half-rate bounds of mca-shared-price.md at 730 million hits."""

import argparse
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, pairwise
from math import ceil, comb

import probe_mca_pooled_degrees as b

n, D, k, B = b.n, b.D, b.k, b.B
A = 730000000
tau = F(k * n, A)
C = 4 * k**3 + 2 * (3 * tau**2 + 2 * tau + 1)


# Newton sums on each parity of the third-jet exponent.
def newton(fun, N, d):
    if N <= 0:
        return 0
    a = [fun(i) for i in range(min(d + 1, N))]
    v = 0
    for r in range(1, len(a) + 1):
        v += comb(N, r) * a[0]
        a = [j - i for i, j in pairwise(a)]
    return v


def pop(h, v, w, l):
    if min(h, v, w, l) < 0:
        return 0
    assert h >= v >= w

    def z(t):
        u = w - 3 * t

        def part(x):
            return (min(x, u - x) + 1) * (v - x - t + 1) * (2 * h + 2 - v - x - t) // 2

        return newton(part, u // 2 + 1, 3) + newton(
            lambda x: part(u - x), (u + 1) // 2, 3
        )

    return sum(
        newton(lambda i, p=p: z(2 * i + p), (min(l, w // 3) + 2 - p) // 2, 5)
        for p in (0, 1)
    )


def primary():
    m = 96
    N = J = R = N1 = J1 = R1 = 0
    for l in range(14):
        for j in range(min(25 - l, 29 - 2 * l, (49 - 3 * l) // 2) + 1):
            for i in range(54 - 2 * j - 3 * l):
                x = i + j + l
                e = 53 - i - 2 * j - 3 * l
                a, c, f, g = 29 - j - 2 * l, 49 - 2 * j - 3 * l, 13 - l, 25 - j - l
                y = min(
                    2 * a,
                    a + f,
                    j + a,
                    2 * g,
                    g + f,
                    2 * (c // 2),
                    c // 2 + f,
                    2 * (c + j) // 3,
                    (c + j + f) // 2,
                )
                # direct feasible splits, independent of shape.layers
                G = [0]
                for v in range(1, e + 1):
                    G.append(
                        max(
                            G[-1],
                            v
                            + min(
                                y,
                                2 * v,
                                v + f,
                                2 * e + i - 2 * v,
                                e + i + min(j, f) - v,
                            ),
                        )
                    )
                for t in range(x, min(130, 164 - x) + 1):
                    cap = 2 * ((164 - t) // 2)
                    if x > cap:
                        continue
                    r = max(0, m - t + x - G[min(t - x, e, cap - x)])
                    N += 1
                    J += t
                    R += r
                    N1 += t
                    J1 += t * t
                    R1 += t * r
    for H in (2690, 3200):
        n0, j0, r0 = [(H + 1) * z - u for z, u in [(N, N1), (J, J1), (R, R1)]]
        if H == 2690:
            assert (n0, j0, r0) == (1332636715, 101361645074, 36296119600)
        loss = 0 if H < 3200 else b.pop(H - 12, 118, 18, 12)
        net = m * A * n0 - D * j0 - n * r0 - (A - D) * loss
        print("primary", H, n0, j0, r0, loss, net)
        assert net > 0


def check(m, H, W, L, corners):
    V = (m * A - 1) // D
    N, J, R = b.ordinary(m, H, V, W, L)
    assert pop(H, V, W, L) == N
    print("ordinary", m, H, V, W, L, N, J, R)
    for h, d, w, l in corners:
        loss = 0
        for r in range(1, min(L // l, H // h, W // w) + 1):
            v = min(H - r * h, (m * A - 1 - r * d * D - (r - 1) * (A - D)) // D)
            if v < 0:
                break
            X = (H - r * h, v, W - r * w, L - r * l)
            if v >= W - r * w:
                z = pop(*X)
                if r == 1:
                    assert z == b.pop(*X)
            else:
                z = b.moments(*X)[0]
            loss += z
        net = m * A * N - D * J - n * R - (A - D) * loss
        print((h, d, w, l), loss, net)
        assert net > 0


def initial():
    primary()
    check(160, 7000, 90, 22, [(1701, 1, 3, 1), (45, 45, 3, 1), (5, 5, 15, 1)])
    check(250, 17000, 140, 35, [(31, 31, 3, 1), (4, 4, 10, 1)])
    check(950, 180000, 532, 133, [(21, 21, 3, 1), (3, 3, 7, 1), (2, 8, 6, 2)])


# Use the original Brion implementation in probe_mca_pooled_degrees.
@cache
def rank(q, P):
    return b.rank(q, *P)


def signed_margin(w, d, l, r, m, P):
    if len(P) > 4 and d == 6:
        P = (*P[:2], 5140, 1470, None, 17300 if r < 3 else 17150)
    if len(P) > 4 and d == 9 and r >= 3:
        P = (*P[:5], 16900)
    N, J = b.moments(*P)

    def inner(h):
        return tuple(
            x - y if x is not None else None for x, y in zip(P, (h, d, w, l, 2, d + r))
        )

    z = b.moments(*inner(1700))[0]
    u = z // (N - z)
    if len(P) > 4 and d == 3:
        u -= 9
    y = (735 * max(d, 4) + 760) // 1000
    o = (
        (u * [0, 0, 200, 260, 350, 410, 475, 550, 626, 680, 780, 825][d] + 50) // 100
        if len(P) > 4
        else (u * (735 * d + 480) + 500) // 1000
        if w == 6 and d < 12
        else u * 10
        if w == 3 and d == 14
        else u * y + (u // 2 if w == 5 else 0)
    )
    vals = []
    for h in (d, 1700):
        Q = inner(h)
        R, T = b.moments(*Q)
        dim = N - R
        assert u > 0 and dim > 0 and u * dim <= R
        fixed = (
            dim * ((m + o) * A - u * (A - D))
            + (R - dim * u) * max(d, 4) * D
            - D * (J - T)
        )
        for g in range(d + w + 1):
            q = m + o - u * g
            assert q >= g
            vals.append(
                (
                    (fixed - n * (rank(q, P) - rank(q - g, Q))) // (m * dim),
                    w,
                    d,
                    h,
                    l,
                    r,
                    g,
                    u,
                    o,
                )
            )
    return min(vals)


def signed():
    for w, lo, hi, m, P in [
        (5, 2, 11, 10000, (340000000, 13600, 5190, 1470, None, 17200)),
        (5, 12, 20, 3000, (18000000, 4080, 1740, 408)),
        (6, 2, 11, 2000, (4000000, 2720, 980, 266)),
        (6, 12, 20, 2000, (4000000, 2720, 1160, 266)),
        (3, 14, 20, 10000, (500000000, 13600, 6500, 1600)),
        (4, 13, 20, 10000, (500000000, 13600, 6500, 1600)),
    ]:
        vals = []
        for d in range(lo, hi + 1):
            rows = [
                signed_margin(w, d, l, r, m, P)
                for l in range(1, w // 3 + 1)
                for r in (range(6) if len(P) > 4 else [0])
            ]
            vals.extend(rows)
            for item in rows:
                if item[0] <= 0:
                    print("failed", item, flush=True)
        print(w, lo, hi, min(vals), rank.cache_info(), flush=True)
        assert min(vals)[0] > 0


# The marked and discriminant charges are kept separate.
@cache
def dat(m, P, h, d, w):
    Q = tuple(x - y for x, y in zip(P, (h, d, w, 1)))
    N, J = b.moments(*P)
    R, T = b.moments(*Q)
    return Q, N - R, R, D * (J - T)


def coeff(r, rho):
    assert 2 <= r <= 12 and rho == F(3, 4)
    return min(rho / (r - 1), F(1, 2 * [0, 0, 1, 2, 2, 3, 4, 4, 5, 6, 7, 7, 8][r]))


m = 10000
P = (1200000000, 13600, 5880, 1440)
hmax = 1700


@cache
def groups(d, j):
    return [
        rr
        for t in range(j + 1)
        for rr in combinations_with_replacement(range(2, d + 1), t)
        if sum(rr) <= d
    ]


@cache
def masks(j):
    return [
        (c, z, min(j, c + z // (3 if j == 3 else 1) + int(j == 3)))
        for c in range(j + 1)
        for z in range(1 + (6 if j == 3 else j))
    ]


@cache
def extras(j, rs):
    target = 6 if j == 3 else j
    v = {0: 0}
    for r in rs:
        a = coeff(r, F(3, 4)) * F(4 * D, 3)
        assert 2 * a * (r - 1) <= n
        u = {}
        for k0, p in v.items():
            for z in range(target + 1):
                if j == 3 and z == 1:
                    continue
                cost = p + (a * ((z * z + 5) // 6 if j == 3 else z * z)) // 1
                u[min(target, k0 + z)] = min(u.get(min(target, k0 + z), 10**15), cost)
        v = u
    return v


def site_margin(P, h, d, w, l, o, t):
    Q, dim, R, bill = dat(m, P, h, d, w)
    _, dim0, R0, _ = dat(m, P, hmax, d, w)
    theta = R0 // dim0
    assert dim > 0 and theta * dim <= R and theta > 0
    q = m + o - t * theta
    v = q - t - round(F(735 * (d - l), 1000))
    r = b.rank(v, *Q)
    s = b.rank(v + 1, *Q) - r
    assert q > 0 and v > 0 and 0 < s <= R
    base = (
        (m + o) * A * dim
        - bill
        - n * (b.rank(q, *P) - r - (q - v) * s)
        + (R - dim * theta) * D * l
        - n * s * t
    )
    # upper round C. c contributions always nonnegative after j
    C = (n * s + R - 1) // R
    assert C < n

    def layer(r):
        a = coeff(r, F(3, 4)) * F(4 * D, 3)
        e = min(r, 1 + int(C / (2 * a)))
        return D * r - C * e + (a * (e * (e - 1) - r * (r - 1) // 2)) // 1

    val = {r: layer(r) for r in range(2, d - l)}

    def cost(j, rs):
        ex = extras(j, rs)
        return (
            j * D
            + sum(val[r] for r in rs)
            + min((n - C) * c + ex[z] - C * u for c, z, u in masks(j) if z in ex)
        )

    a, j, rs = min(
        (cost(j, rs), j, rs)
        for j in range(1, 2 if w == 3 else min(3, d - l) + 1)
        for rs in groups(d - l - j, j)
    )
    return ((base + R * a) // (m * dim), w, d, l, j, rs, t, h, C, o)


def case(w, d, l, P=P):
    y = dat(m, P, hmax, d, w)
    o = (y[2] // y[1]) * l
    if w == 4:
        o = o * 3 // 4
    elif l >= 5:
        o = o * 4 // 5
    return min(
        site_margin(P, h, d, w, l, o, t) for h in (d, hmax) for t in range(l + 1)
    )


def layers():
    for w in (3, 4):
        for d in range(w - 2, 14 if w == 3 else 13):
            vals = [case(w, d, l) for l in range(d)]
            print(
                "case",
                min(vals),
                "neg",
                [(r[3], r[0]) for r in vals if r[0] <= 0],
                flush=True,
            )
            assert min(vals)[0] > 0


# Check each gradient and Hessian using exact differences.
def vol(x, dim):
    a, t, c = x
    if dim == 5:
        return F((360 * t * (2 * a - t) - 330 * a * c + 85 * c * c) * c**3, 216)
    return 3 * c * c * (t * (2 * a - t) - a * c) + F(7 * c**4, 8)


def diff(f, x, v):
    # Degree <=5, centered finite differences
    def g(t):
        return f(tuple(a + t * c for a, c in zip(x, v)))

    return sum(F(a, 60) * g(i - 3) for i, a in enumerate([-1, 9, -45, 0, 45, -9, 1]))


def vec(l, u):
    y = (*l[:2], l[2] + 2)
    assert l[0] * k >= n - A + 1
    V = tuple(x * C / b.factor for x in b.vector(l, u))
    for i in range(3):
        assert (
            V[i] > 0
            and V[i]
            == C
            * diff(
                lambda x: diff(lambda t: vol(t, 5), x, u),
                y,
                [int(i == j) for j in range(3)],
            )
            / 20
        )
    return V


def section(y, u):
    v = b.plain(y, u)
    assert v == ceil((k + 4) ** 3 * diff(lambda t: vol(t, 4), y, u) / 4)
    return v


def total():
    P = (2690, 130, 53)
    G = (1700, 44, 14)
    T = (1700, 30, 9)
    a, d, c = 2690, 130, 55
    v = d * (2 * a - d)
    b1 = 2 * tau + 1
    b2 = 3 * tau**2 + b1
    lower = ceil(
        40 * a + v * b1 + (3 * c * (v - a * c) + c**3) * b2 + C * vol((a, d, c), 4)
    )
    x = vec(P, (3200, 130, 53))
    z = vec((2690, 130, 34), (7000, 217, 90))
    print("vectors", [[ceil(v) for v in y] for y in (x, z)])
    early = ceil(b.dot(P, tuple(map(max, x, z))))
    rest = [
        ceil(b.dot(l, vec(l, u)))
        for l, u in [(G, G), (G, (17000, 339, 140)), (T, (180000, 1291, 532))]
    ]
    pref = lower + early + sum(rest)
    print("prefix", lower, early, *rest, pref)
    last = [ceil(b.dot((1700, 20, 6), vec((1700, 20, 6), (4000000, 2720, 1160))))]
    for w, d, H, V, W, L in [
        (5, 11, 340000000, 13600, 5190, 1470),
        (5, 20, 18000000, 4080, 1740, 408),
        (4, 20, 1200000000, 13600, 6500, 1600),
        (3, 20, 1200000000, 13600, 6500, 1600),
    ]:
        Y = (3398, 2 * d - 2, 5) if w == 5 else (1699, d - 1, 2)
        u = (H + 1699 * L + 1700, V + (d - 1) * L + d, W + (w - 3) * L)
        last.append(section(Y, u))
        print("graph", w, Y, u, last[-1])
    tot = pref + max(last)
    print("six", last[0], "total", tot, "slack", B - tot, "safe", n - A)
    assert tot == 147109791207452397294650992346323765337 < B


# Coefficient rows of the normalized local Taylor blocks.
def matrix_rank(mat):
    B = {}
    for row in mat:
        r = list(map(F, row))
        for k, C in B.items():
            if r[k]:
                r = [a - r[k] * b for a, b in zip(r, C)]
        if any(r):
            k = next(i for i, x in enumerate(r) if x)
            assert max(abs(r[k].numerator), r[k].denominator) < 10**6
            B[k] = [x / r[k] for x in r]
    return len(B)


def blocks():
    for w, j in [(3, 1), (4, 1), (4, 2), (4, 3)]:
        I = 3 if j == 1 else 4
        for a in range(I + 1):
            cols = [
                (i, k, b)
                for i in range(5)
                for k in range(3)
                for b in range(2)
                if I - a <= i + 2 * k + 3 * b <= w
                and (i + 2 * k + 3 * b < 4 or i + k + b >= (4 if j == 1 else j))
            ]
            t = I - j + 1 + min(a, j) if j != 3 else (2, 4, 4, 5, 5)[a]
            mat = []
            for y in range(t):
                for z in range(t):
                    for h in range(t):
                        if y + 2 * z + 3 * h < t:

                            def el(i, k, b, y=y, z=z, h=h):
                                q = y - k
                                r = z - b
                                n = 4 - i - k - b
                                if min(q, r) < 0 or q + r + h > n:
                                    return 0
                                return (
                                    (-1) ** (q + h)
                                    * comb(n, q)
                                    * comb(n - q, r)
                                    * comb(n - q - r, h)
                                )

                            mat.append([el(*p) for p in cols])
            rows = [
                [int(p == col) for p in cols]
                for col in cols
                if sum(col) == j and col[0] + 2 * col[1] + 3 * col[2] == I
            ]
            print(w, j, a, t, matrix_rank(mat), matrix_rank(mat + rows))
            assert rows and matrix_rank(mat) == matrix_rank(mat + rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    jobs = {
        "initial": initial,
        "blocks": blocks,
        "prices": total,
        "signed": signed,
        "layers": layers,
    }
    parser.add_argument("--only", choices=jobs)
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for key, job in jobs.items():
        if not args.only or key == args.only:
            job()


if __name__ == "__main__":
    main()
