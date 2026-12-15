"""Independent six-dimensional counts for mca-shared-price.md."""

import argparse
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import gcd

assert __debug__
I = tuple(tuple(int(i == j) for j in range(6)) for i in range(6))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


@cache
def inv(rows):
    # ordinary rational elimination
    M = [list(map(F, r + e)) for r, e in zip(rows, I)]
    for i in range(6):
        j = next(j for j in range(i, 6) if M[j][i])
        M[i], M[j] = M[j], M[i]
        M[i] = [x / M[i][i] for x in M[i]]
        for j in range(6):
            if i != j and M[j][i]:
                M[j] = [x - y * M[j][i] for x, y in zip(M[j], M[i])]
    from math import lcm

    D = lcm(*(x.denominator for r in M for x in r[6:]))
    return D, tuple(tuple(int(x * D) for x in col) for col in list(zip(*M))[6:])


@cache
def edge(rows, normal):
    D, cols = inv(rows)
    return D, tuple(dot(normal, col) for col in cols)


def mul(a, b):
    return tuple(sum(a[j] * b[i - j] for j in range(i + 1)) for i in range(7))


def exp(x):
    return (720, 720 * x, 360 * x**2, 120 * x**3, 30 * x**4, 6 * x**5, x**6)


@cache
def cone(rows):
    D, cols = inv(rows)
    direction = (2, 17, 193, 2011, 21727, 290021)
    w = tuple(dot(direction, c) for c in cols)
    assert all(w)
    sums = {(0,) * 6: (1, 0, 0, 0, 0, 0, 0)}
    den = 1
    for c, x in zip(cols, w):
        r = D // gcd(D, *c)
        y = r * x
        # t*y/(1-exp(-t*y)), times 30240
        td = (30240, 15120 * y, 2520 * y * y, 0, -42 * y**4, 0, y**6)
        den *= 30240 * y * 720
        nxt = {}
        for i in range(r):
            factor = mul(td, exp(-x * i))
            for key, v in sums.items():
                h = tuple((u + i * z) % D for u, z in zip(key, c))
                term = mul(factor, v)
                nxt[h] = tuple(map(int.__add__, nxt[h], term)) if h in nxt else term
        sums = nxt
    return D, cols, w, sums, den * 720


def val(rows, rhs):
    D, cols, w, sums, den = cone(rows)
    key = tuple(dot(a, rhs) % D for a in zip(*cols))
    return F(dot(sums[key], exp(dot(w, rhs))[::-1]), den)


def count(box, cons, subtract=()):
    normals = []
    bounds = []
    for i, (lo, hi) in enumerate(box):
        normals.extend((I[i], tuple(-x for x in I[i])))
        bounds.extend((hi, -lo))
    faces = set(product(*[(2 * i, 2 * i + 1) for i in range(6)]))

    def walls(group):
        nonlocal faces
        for row, b in group:
            before = set()
            for v in faces:
                D, cf = edge(tuple(normals[i] for i in v), row)
                rem = D * b - dot(cf, [bounds[i] for i in v])
                # perturb b_i up by epsilon^(i+1)
                if rem > 0 or (rem == 0 and next(x for x in cf if x) < 0):
                    before.add(v)
            if before != faces:

                def ridges(S):
                    return {v[:i] + v[i + 1 :] for i in range(6) for v in S}

                faces = before | {
                    r + (len(bounds),) for r in ridges(before) & ridges(faces - before)
                }
            normals.append(row)
            bounds.append(b)

    walls(cons)
    initial = faces
    if subtract:
        walls(subtract)
    else:
        faces = set()
    ans = sum(
        (1 if v in initial else -1)
        * val(tuple(normals[i] for i in v), tuple(bounds[i] for i in v))
        for v in initial ^ faces
    )
    assert ans.denominator == 1 and ans >= 0
    return int(ans)


@cache
def R(m, W, L, H, V=None):
    if m <= 0:
        return 0
    # e,l,j,s,c,g. i=W-e-3l-2j. t=W-e-2l-j+s.
    box = [(0, W), (0, L), (0, W // 2), (0, m - 1), (0, H), (1, m)]
    base = [
        ((0, 0, 0, 1, 0, 1), m),
        ((1, 3, 2, 0, 0, 0), W),
        ((-1, -2, -1, 1, 1, 0), H - W),
    ]
    if V is not None:
        base.append(((-1, -2, -1, 1, 0, 0), V - W))
    return count(
        box,
        base,
        [
            ((0, 3, 1, 0, 0, 1), W),
            ((0, 4, 2, 0, 0, 1), W + L),
            ((-3, 9, 6, 0, 0, 4), 3 * W),
            ((-2, 7, 4, 0, 0, 3), 2 * W + L),
            ((-2, 1, 0, 0, 0, 1), L),
            ((-3, 0, 0, 0, 0, 1), 0),
            ((0, 1, 0, -2, 0, 1), L),
            ((0, 0, 0, -3, 0, 1), 0),
        ],
    )


@cache
def NJ(W, L, V, H):
    # i,j,l,s,c,mark. mark ranges from 1 to t for J.
    box = [(0, W), (0, W // 2), (0, L), (0, V), (0, H)]
    base = [((1, 2, 3, 0, 0, 0), W), ((1, 1, 1, 1, 0, 0), V), ((1, 1, 1, 1, 1, 0), H)]
    return count(box + [(0, 0)], base), count(
        box + [(1, V)], base + [((-1, -1, -1, -1, 0, 1), 0)]
    )


A = 730000000
n = 2**30
D = n // 2 - 1
assert __debug__


def mixed(h, v, w, l, f, m=None):
    # e,l',j,s,c,g. x=w-e-2l'-j. t=x+s. t+x<=f.
    box = [(0, w), (0, l), (0, w // 2), (0, v), (0, h)]
    con = [
        ((1, 3, 2, 0, 0, 0), w),
        ((-1, -2, -1, 1, 1, 0), h - w),
        ((-1, -2, -1, 1, 0, 0), v - w),
        ((-2, -4, -2, 1, 0, 0), f - 2 * w),
    ]
    if m is None:
        return (
            count(box + [(0, 0)], con),
            count(box + [(1, v)], con + [((1, 2, 1, -1, 0, 1), w)]),
        )
    return count(
        box + [(1, m)],
        con + [((0, 0, 0, 1, 0, 1), m)],
        [
            ((0, 3, 1, 0, 0, 1), w),
            ((0, 4, 2, 0, 0, 1), w + l),
            ((-3, 9, 6, 0, 0, 4), 3 * w),
            ((-2, 7, 4, 0, 0, 3), 2 * w + l),
            ((-2, 1, 0, 0, 0, 1), l),
            ((-3, 0, 0, 0, 0, 1), 0),
            ((0, 1, 0, -2, 0, 1), l),
            ((0, 0, 0, -3, 0, 1), 0),
            ((-6, -12, -6, 3, 0, 1), 3 * (f - 2 * w)),
            ((-4, -7, -4, 2, 0, 1), 2 * (f - 2 * w) + l),
        ],
    )


def tight():
    m = 10000
    P = (340000000, 13600, 5190, 1470, 17200)
    Q = (339999995, 13595, 5185, 1469, 17195)
    N, J = mixed(*P)
    K, T = mixed(*Q)
    M = N - K
    Z = mixed(340000000 - 1700, *Q[1:])[0]
    u = Z // (N - Z)
    o = (410 * u + 50) // 100
    q = m + o - 4 * u
    gap = mixed(*P, q) - mixed(*Q, q - 4)
    val = M * (A * (q + 4 * u) - u * (A + 4 * D)) + K * 5 * D - D * (J - T) - n * gap
    print("alternate w5", u, o, q, val // (m * M))
    assert val // (m * M) == 3409


def low():
    m = 10000
    W, L, H, V = 5880, 1440, 1200000000, 13600
    N, J = NJ(W, L, V, H)
    K, T = NJ(W - 4, L - 1, V - 12, H - 12)
    Z = NJ(W - 4, L - 1, V - 12, H - 1700)[0]
    u = Z // (N - Z)
    o = 3 * u * 2 // 4
    q = m + o - 2 * u
    v = q - 2 - 7
    y = R(v, W - 4, L - 1, H - 12, V - 12)
    s = R(v + 1, W - 4, L - 1, H - 12, V - 12) - y
    M = N - K
    C = (n * s + K - 1) // K
    a = F(D, 3)
    # r=3,j=1. Test all e and both capped z,c without the dynamic recurrence.
    z = min(
        4 * D
        + n * c
        - C * (c + e + min(1, c + t))
        + (a * (e * (e - 1) - 3)) // 1
        + (a * t * t) // 1
        for e in range(4)
        for c in range(2)
        for t in range(2)
    )
    value = (
        (m + o) * A * M
        - D * (J - T)
        - n * (R(q, W, L, H, V) - y - (q - v - 2) * s)
        + (K - u * M) * D * 2
        + K * z
    )
    print("alternate w4", u, o, q, C, value // (m * M))
    assert value // (m * M) == 455354


def layers(m, V, W, L, U, K, M, F):
    ns = [0] * (V + 1)
    rs = ns.copy()
    for j in range(K + 1):
        for l in range(L + 1):
            a, b, c, f = U - j - 2 * l, K - j - l, M - 2 * j - 3 * l, L - l
            if min(a, b, c) < 0:
                continue
            y = min(
                2 * a,
                a + f,
                j + a,
                2 * b,
                b + f,
                2 * (c // 2),
                c // 2 + f,
                2 * (c + j) // 3,
                (c + j + f) // 2,
            )
            for i in range(W - 2 * j - 3 * l + 1):
                e = W - i - 2 * j - 3 * l
                x = i + j + l
                g = min(
                    (6 * e + 3 * i) // 4,
                    (4 * e + 2 * i + f) // 3,
                    e + i + f,
                    e + i + j,
                    (2 * e + i + y) // 2,
                )
                for t in range(x, min(V, F - x) + 1):
                    p = min(t - x, F - t - x, e)
                    ns[t] += 1
                    rs[t] += max(0, m - t + x - min(3 * p, 2 * p + f, g, p + y))
    return list(zip(ns, rs))


def main():
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    tight()
    low()
    parity = [layers(96, 130, 53, 13, 29, 25, 49, F0) for F0 in (164, 163)]
    for H, N, J, R0 in [
        (2690, 1332636715, 101361645074, 36296119600),
        (3200, 1592582185, 121230180194, 43305615700),
    ]:
        tups = [parity[t % 2][t] for t in range(131)]
        assert sum((H + 1 - t) * z for t, (z, _) in enumerate(tups)) == N
        assert sum((H + 1 - t) * t * z for t, (z, _) in enumerate(tups)) == J
        assert sum((H + 1 - t) * z for t, (_, z) in enumerate(tups)) == R0
        print("mixed profile", H, N, J, R0)
    for m, H, V, W, L, N, J, R0 in [
        [160, 7000, 217, 90, 22, 27035898599, 3466249974318, 1200986960777],
        [250, 17000, 339, 140, 35, 374146492650, 74965594426620, 25874405806877],
        [
            950,
            180000,
            1291,
            532,
            133,
            788272794740246,
            602031314275734078,
            205331748209279032,
        ],
    ]:
        assert NJ(W, L, V, H) == (N, J)
        assert R(m, W, L, H, V) == R0
        print("alternate ordinary", m, H, V, W, L, N, J, R0)


if __name__ == "__main__":
    main()
