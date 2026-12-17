#!/usr/bin/env python3
"""Exact Hesse controls and all local prices for the characteristic-dependent cap 1399."""

import argparse
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


HESSE = (
    (0, 1, 2),
    (0, 3, 6),
    (0, 4, 7),
    (0, 5, 8),
    (1, 3, 8),
    (1, 4, 6),
    (1, 5, 7),
    (2, 3, 7),
    (2, 4, 8),
    (2, 5, 6),
    (3, 4, 5),
    (6, 7, 8),
)


def sts9():
    pairs = list(combinations(range(9), 2))
    idx = {p: i for i, p in enumerate(pairs)}
    triples = list(combinations(range(9), 3))
    masks = [sum(1 << idx[p] for p in combinations(t, 2)) for t in triples]
    choices = [[j for j, m in enumerate(masks) if m >> i & 1] for i in range(36)]
    canonical = {frozenset((a, b)): c for t in HESSE for a, b, c in permutations(t)}
    count = 0

    def check(sol):
        nonlocal count
        op = {frozenset((a, b)): c for j in sol for a, b, c in permutations(triples[j])}
        k = next(i for i in range(2, 9) if i != op[frozenset((0, 1))])
        image = {0: 0, 1: 1, 6: k}
        while len(image) < 9:
            old = len(image)
            for a, b in combinations(list(image), 2):
                c = canonical[frozenset((a, b))]
                v = op[frozenset((image[a], image[b]))]
                if c in image:
                    require(image[c] == v, "STS closure conflict")
                else:
                    require(v not in image.values(), "STS injectivity conflict")
                    image[c] = v
            require(len(image) > old, "STS closure stalled")
        require(
            {frozenset(image[i] for i in t) for t in HESSE}
            == {frozenset(triples[j]) for j in sol},
            "STS9 classification",
        )
        count += 1

    def search(left, sol):
        if not left:
            check(sol)
            return
        best = None
        bits = left
        while bits:
            bit = bits & -bits
            bits -= bit
            i = bit.bit_length() - 1
            opts = [j for j in choices[i] if masks[j] & left == masks[j]]
            if not opts:
                return
            if best is None or len(opts) < len(best):
                best = opts
            if len(best) == 1:
                break
        for j in best:
            search(left ^ masks[j], sol + [j])

    search((1 << 36) - 1, [])
    require(count == 840, "labelled STS9 count")
    print("STS9: all 840 labelled systems have the stated Hesse incidence.")


def cyc_add(a, b):
    return tuple(a[i] + b[i] for i in range(16))


def cyc_neg(a):
    return tuple(-x for x in a)


def cyc_mul(a, b):
    out = [0] * 16
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            k = i + j
            out[k % 16] += x * y * (-1 if k >= 16 else 1)
    return tuple(out)


def root(e):
    e %= 32
    out = [0] * 16
    out[e % 16] = 1 if e < 16 else -1
    return tuple(out)


def cyc_sub(a, b):
    return cyc_add(a, cyc_neg(b))


def cyc_conj(a):
    out = (0,) * 16
    for i, c in enumerate(a):
        out = cyc_add(out, tuple(c * x for x in root(-i)))
    return out


def bareiss(m):
    m = [r[:] for r in m]
    sign = 1
    prev = 1
    for k in range(len(m) - 1):
        if not m[k][k]:
            j = next((j for j in range(k + 1, len(m)) if m[j][k]), None)
            if j is None:
                return 0
            m[k], m[j] = m[j], m[k]
            sign = -sign
        p = m[k][k]
        for i in range(k + 1, len(m)):
            for j in range(k + 1, len(m)):
                q = m[i][j] * p - m[i][k] * m[k][j]
                require(q % prev == 0, "Bareiss divisibility")
                m[i][j] = q // prev
        prev = p
        for i in range(k + 1, len(m)):
            m[i][k] = 0
    return sign * m[-1][-1]


def real_norm(v):
    require(cyc_conj(v) == v, "real cyclotomic element")
    # Basis 1, z^j+z^-j, 1<=j<=7 for Q(z_32)^+.
    basis = [root(0)] + [cyc_add(root(j), root(-j)) for j in range(1, 8)]
    cols = [cyc_mul(v, b) for b in basis]
    return bareiss([[c[i] for c in cols] for i in range(8)])


def norm_controls():
    p = 97
    z = pow(5, 3, p)
    ids = {pow(z, i, p): i for i in range(32)}
    # a,b,c,d,e,f are images of source points 0,1,6,3,4,7.
    exceptional = tuple(ids[x] for x in (1, 28, 63, 8, 77, 20))
    tests = [
        exceptional,
        (0, 1, 2, 3, 4, 5),
        (0, 2, 7, 12, 18, 29),
        (1, 4, 9, 15, 23, 31),
    ]
    for exps in tests:
        a, b, c, d, e, f = map(root, exps)
        A = cyc_mul(cyc_mul(cyc_sub(a, d), cyc_sub(e, f)), cyc_sub(b, c))
        B = cyc_mul(cyc_mul(cyc_sub(d, c), cyc_sub(b, e)), cyc_sub(a, f))
        D = cyc_add(cyc_add(cyc_mul(A, A), cyc_mul(A, B)), cyc_mul(B, B))
        V = cyc_mul(D, root(-sum(exps)))
        norm = real_norm(V)
        require(norm != 0 and abs(norm) <= 192**8, "exact norm control")
        if exps == exceptional:
            require(norm % 97 == 0, "small-characteristic obstruction")
        print("exact norm:", exps, norm)
    require(192**8 == 1846757322198614016, "characteristic threshold")


def projection_census(p, gen, expected):
    # Source frame: P0=e1,P1=e2,P6=e3,P3=e1+e3,P4=e2+e3.
    w = pow(gen, (p - 1) // 3, p)
    s = (-w) % p
    require((s * s - s + 1) % p == 0 and s not in (0, 1), "primitive sixth root")
    pts = (
        (1, 0, 0),
        (0, 1, 0),
        (s, 1 - s, 0),
        (1, 0, 1),
        (0, 1, 1),
        (s, 1 - s, 1),
        (0, 0, 1),
        (s, 1, 1),
        (1, 1 - s, 1),
    )

    def det(a, b, c):
        return (
            a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0])
        ) % p

    require(
        tuple(t for t in combinations(range(9), 3) if det(*(pts[i] for i in t)) == 0)
        == HESSE,
        "source Hesse coordinates",
    )
    z = pow(gen, (p - 1) // 32, p)
    roots = [pow(z, i, p) for i in range(32)]
    require(len(set(roots)) == 32, "order32")
    inv = {(x - y) % p: pow((x - y) % p, -1, p) for x in roots for y in roots if x != y}
    counts = [0] * 5
    for b, d, e, c in permutations(roots[1:], 4):
        counts[0] += 1
        g0 = (d - c) * inv[(1 - d) % p] % p
        g1 = (e - c) * inv[(b - e) % p] % p
        used = {1, b, c, d, e}
        for level, j in enumerate((7, 2, 5, 8), 1):
            u, v, w = pts[j]
            D = (u * g0 + v * g1 + w) % p
            N = (u * g0 + v * b * g1 + w * c) % p
            if not D or pow(N, 32, p) != pow(D, 32, p):
                break
            x = N * pow(D, -1, p) % p
            if x in used:
                break
            used.add(x)
            counts[level] += 1
    require(counts == expected, "projection census " + str((p, counts)))
    print("projection census:", p, counts)


def balanced(w, t):
    a, b = divmod(t, w)
    return (w - b) * comb(a, 2) + b * comb(a + 1, 2)


def local_prices():
    gamma = F(121, 312)
    delta = F(2491, 4680)
    count = 0
    tight = []
    for x in range(4, 33):
        for d in range(2, x):
            r = x - d
            m = (x - 1) // 2
            cap = (
                0
                if d == 2
                else x * m // 3
                if d == 3
                else min(
                    (d * (r // 2) + r * min(m, r - 1)) // 3,
                    (comb(x, 2) - comb(d, 2)) // 3,
                )
            )
            for a in range(cap + 1):
                if d == 3 and not a:
                    continue
                if (
                    (x == 4 and a > 1)
                    or (x == 5 and a > 2)
                    or (x == 7 and d == 3 and a > 6)
                ):
                    continue
                if x == 9 and d == 3 and a > 11:
                    continue  # arithmetic Hesse exclusion
                if d <= 3:
                    q = F(3 * a * (x - 3), 29) + F((comb(x, 2) - 3 * a) * (x - 2), 30)
                else:
                    t = max(
                        comb(x - 1, 2),
                        comb(x, 3) - comb(d, 3) - min(d, r + 1) * comb(r, 2) // 3,
                    )
                    q = (
                        F(t, 10)
                        + F(a * (x - 3), 290)
                        + F(comb(d, 3) * (x - d), 10 * (32 - d))
                    )
                price = F(5, 2) * q + F(7, 29) * a * (x - 3) - 1
                for w in (
                    [0] if not a else [3] if a == 1 else range(5, min(x, 3 * a) + 1)
                ):
                    if w and (
                        3 * a > w * ((w - 1) // 2) or balanced(w, 3 * a) > comb(a, 2)
                    ):
                        continue
                    if a < 2:
                        E = 0
                    else:
                        mm = (w - 1) // 2
                        u, v = divmod(3 * a - w, mm - 1)
                        E = min(comb(a, 2), u * comb(mm, 2) + comb(v + 1, 2))
                    if w % 2:
                        defect = w * ((w - 1) // 2) - 3 * a
                        if defect in (1, 2):
                            continue
                        if defect in (3, 4, 5, 6):
                            E = min(
                                E,
                                w * comb((w - 1) // 2, 2)
                                - ((w - 3) // 2) * defect
                                + (defect == 6),
                            )
                    H = 3 * a - w
                    slack = price - gamma * H - delta * E
                    require(slack >= 0, "local price " + str((x, d, a, w, E, slack)))
                    if slack == 0:
                        tight.append((x, d, a, w))
                    count += 1
    require(
        tight == [(4, 2, 0, 0), (4, 3, 1, 3), (7, 3, 6, 7), (13, 3, 26, 13)],
        "tight profiles",
    )
    c = F(7763, 1560)
    deficits = [
        c - F(7, 3) * d + gamma * max(d - 1, 0) + delta * comb(d, 2) for d in range(16)
    ]
    require(min(deficits) == 0 and deficits.index(0) == 4, "point certificate")
    bound = 1240 + 32 * c
    require(bound == F(272852, 195) and bound < 1400, "global cap 1399")
    # The excluded nine-site Hesse configuration violates the new price.
    require(
        F(84 + 12 * 5, 4) - 1 - gamma * 27 - delta * 54 < 0,
        "Hesse assumption is essential",
    )
    print(
        "local profiles:",
        count,
        "tight:",
        tight,
        "global rational bound:",
        bound,
        "integer cap: 1399",
    )


def main():
    sts9()
    norm_controls()
    projection_census(97, 5, [755160, 213342, 59388, 15492, 2808])
    require(
        pow(31, (2013265921 - 1) // 2, 2013265921) == 2013265920, "Proth control prime"
    )
    projection_census(2013265921, 31, [755160, 0, 0, 0, 0])
    local_prices()
    print(
        "PASS: written norm/geometry proof plus exact local replay; four-hit cap 1399"
    )
    print(
        "Hypothesis: characteristic zero or p > 1846757322198614016, smooth 32-site coset."
    )


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    main()
