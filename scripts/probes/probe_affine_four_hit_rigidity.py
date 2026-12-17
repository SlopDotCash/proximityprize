#!/usr/bin/env python3
"""Exact four-hit plane prices and rigidity; standard library, explicit checks."""

import argparse
from fractions import Fraction as F
from math import comb, gcd, lcm
from itertools import combinations, product
from collections import Counter
from random import Random

QDEN = lcm(30, 29, 290, *(10 * (32 - d) for d in range(4, 32)))
S = 1566


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def balanced(w, t):
    a, b = divmod(t, w)
    return (w - b) * comb(a, 2) + b * comb(a + 1, 2)


def local_certificate():
    count = 0
    near = []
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
                else (d * (r // 2) + r * min(m, r - 1)) // 3
            )
            for a in range(cap + 1):
                if d == 3 and a == 0:
                    continue
                if x == 4 and a > 1:
                    continue
                if x == 5 and a > 2:
                    continue
                if x == 7 and d == 3 and a > 6:
                    continue
                if 3 * a + (comb(d, 2) if d > 3 else 0) > comb(x, 2):
                    continue
                if d <= 3:
                    q = 3 * a * (x - 3) * (QDEN // 29) + (comb(x, 2) - 3 * a) * (
                        x - 2
                    ) * (QDEN // 30)
                else:
                    t = max(
                        comb(x - 1, 2),
                        comb(x, 3) - comb(d, 3) - min(d, r + 1) * comb(r, 2) // 3,
                    )
                    q = (
                        t * (QDEN // 10)
                        + a * (x - 3) * (QDEN // 290)
                        + comb(d, 3) * (x - d) * (QDEN // (10 * (32 - d)))
                    )
                unions = (
                    [0] if a == 0 else [3] if a == 1 else range(5, min(x, 3 * a) + 1)
                )
                for w in unions:
                    if w and (
                        3 * a > w * ((w - 1) // 2) or balanced(w, 3 * a) > comb(a, 2)
                    ):
                        continue
                    if a < 2:
                        e = 0
                    else:
                        mm = (w - 1) // 2
                        u, v = divmod(3 * a - w, mm - 1)
                        e = min(comb(a, 2), u * comb(mm, 2) + comb(v + 1, 2))
                    h = 3 * a - w
                    residual = 5 * q * (S // 2) + QDEN * (
                        7 * (S // 29) * a * (x - 3)
                        - S
                        - 7 * (S // 27) * h
                        - 14 * (S // 27) * e
                    )
                    require(residual >= 0, "negative local price " + str((x, d, a, w)))
                    if residual == 0:
                        tight.append((x, d, a, w))
                    if h > 0 and residual * 9 <= 29 * S * QDEN:
                        near.append(((x, d, a, w), F(residual, S * QDEN)))
                    count += 1
    require(count == 219354, "local profile count")
    require(
        tight == [(4, 2, 0, 0), (4, 3, 1, 3), (9, 3, 12, 9)], "tight local profiles"
    )
    require(
        near
        == [
            ((5, 3, 2, 5), F(11, 9)),
            ((6, 3, 3, 6), F(19, 6)),
            ((6, 3, 4, 6), F(4, 3)),
            ((7, 3, 6, 7), F(175, 108)),
            ((9, 3, 11, 9), F(95, 36)),
            ((9, 3, 12, 9), F(0)),
        ],
        "near profile classification",
    )
    print(
        "local profiles:", count, "tight:", tight, "near positive H:", near, flush=True
    )


def point_certificate():
    deficits = [
        F(49, 9) - F(7, 3) * d + F(7, 27) * max(0, d - 1) + F(14, 27) * comb(d, 2)
        for d in range(16)
    ]
    require(
        min(deficits) == 0 and [d for d, v in enumerate(deficits) if v == 0] == [4, 5],
        "point deficit minimum",
    )
    gap = F(29, 9)
    require(F(5, 2) * 496 + 32 * F(49, 9) - 1411 == gap, "near allowance")
    require(3 * F(11, 9) > gap, "at most two exceptional planes")
    require(3 * deficits[2] > gap and 6 * deficits[2] > gap, "six-site exceptions")
    require(3 * deficits[2] + 4 * deficits[3] > gap, "seven-site exception")
    require(F(95, 36) + 3 * deficits[3] > gap, "eleven triples on nine sites")
    require(
        deficits[2] + deficits[3] >= 3 * deficits[3], "nine-site degree alternatives"
    )
    require(2 * F(11, 9) + 2 * deficits[2] > gap, "two five-site exceptions")
    require(F(11, 9) + deficits[2] + 4 * deficits[1] > gap, "one five-site exception")
    require(3 * min(deficits[7:]) > gap, "three noncoplanar critical stars")
    require(deficits[0] > gap and 3 * deficits[1] > gap, "uncovered and isolated sites")
    require(balanced(6, 17) > comb(6, 2), "seven-site minimum degree two")
    require(32 * 4 % 3 != 0, "final line-incidence obstruction")
    print("point deficits:", deficits, "rigidity cap: 1410", flush=True)


def star_certificate():
    # Enumerate all incidence Venn cells for one or two exceptional blocks.
    # Pair intersections <=1; every remaining block has size four.
    from functools import lru_cache

    found = []
    states = 0
    for k in (1, 2):
        masks = list(range(1, 1 << k))
        for sizes in product((2, 3), repeat=k):
            for mults in product(
                *(range(4) if m & (m - 1) == 0 else range(2) for m in masks)
            ):
                if any(
                    sum(n for m, n in zip(masks, mults) if m >> j & 1) != sizes[j]
                    for j in range(k)
                ):
                    continue
                if any(
                    sum(n for m, n in zip(masks, mults) if m >> j & 1 and m >> h & 1)
                    > 1
                    for j, h in combinations(range(k), 2)
                ):
                    continue
                mem = [m for m, n in zip(masks, mults) for _ in range(n)]
                for outside in range(16 - len(mem)):
                    allmem = mem + [0] * outside
                    d = len(allmem)
                    states += 1
                    weights = [
                        sum(sizes[j] - 1 for j in range(k) if m >> j & 1)
                        for m in allmem
                    ]
                    if any(w % 3 != (d - 1) % 3 for w in weights):
                        continue
                    remaining = [
                        (i, j)
                        for i, j in combinations(range(d), 2)
                        if not (allmem[i] & allmem[j])
                    ]
                    ids = {pair: i for i, pair in enumerate(remaining)}
                    blocks = []
                    for block in combinations(range(d), 4):
                        pairs = list(combinations(block, 2))
                        if all(pair in ids for pair in pairs):
                            blocks.append(sum(1 << ids[t] for t in pairs))

                    @lru_cache(None)
                    def cover(mask):
                        if not mask:
                            return True
                        bit = mask & -mask
                        return any(
                            cover(mask ^ b) for b in blocks if b & bit and b & mask == b
                        )

                    if cover((1 << len(remaining)) - 1):
                        found.append((sizes, mults, outside, d))
    require(
        found == [((2,), (2,), 0, 2), ((3,), (3,), 0, 3)],
        "star partition classification",
    )
    print(
        "star certificate:",
        states,
        "permissive states; only a single coplanar block",
        flush=True,
    )


def cross(a, b, p):
    return (
        (a[1] * b[2] - a[2] * b[1]) % p,
        (a[2] * b[0] - a[0] * b[2]) % p,
        (a[0] * b[1] - a[1] * b[0]) % p,
    )


def geometry(name, pts, p):
    require(len(pts) == 32 and len({t[0] for t in pts}) == 32, "injective control")
    lines = set()
    planes = {}
    for i, j in combinations(range(32), 2):
        inv = pow((pts[j][0] - pts[i][0]) % p, -1, p)
        slopes = [(pts[j][k] - pts[i][k]) * inv % p for k in (1, 2)]
        lines.add(
            frozenset(
                h
                for h, t in enumerate(pts)
                if all(
                    (t[k] - pts[i][k] - (t[0] - pts[i][0]) * slopes[k - 1]) % p == 0
                    for k in (1, 2)
                )
            )
        )
    for i, j, k in combinations(range(32), 3):
        a = tuple((pts[j][d] - pts[i][d]) % p for d in range(3))
        b = tuple((pts[k][d] - pts[i][d]) % p for d in range(3))
        n = cross(a, b, p)
        if not any(n):
            continue
        inv = pow(next(t for t in n if t), -1, p)
        n = tuple(t * inv % p for t in n)
        rhs = sum(t * s for t, s in zip(n, pts[i])) % p
        eq = (*n, rhs)
        if eq not in planes:
            planes[eq] = frozenset(
                h
                for h, t in enumerate(pts)
                if sum(v * w for v, w in zip(n, t)) % p == rhs
            )
    qsum = F(0)
    hsum = esum = ext = population = 0
    triples = [line for line in lines if len(line) == 3]
    for pts_in in planes.values():
        x = len(pts_in)
        local = [line for line in lines if line <= pts_in]
        three = [line for line in local if len(line) == 3]
        a = len(three)
        w = len(set().union(*three)) if three else 0
        h = 3 * a - w
        e = sum(bool(line & k) for line, k in combinations(three, 2))
        q = sum(
            (F(comb(len(line), 2) * (x - len(line)), 32 - len(line)) for line in local),
            F(0),
        )
        value = F(5, 2) * q + F(7, 29) * a * (x - 3) - F(7, 27) * h - F(14, 27) * e
        require(value >= (1 if x >= 4 else 0), "actual plane price")
        qsum += q
        hsum += h
        esum += e
        ext += a * (x - 3)
        population += x >= 4
    degree = Counter(i for line in triples for i in line)
    require(qsum == 496 and ext == 29 * len(triples), "pencil partition identities")
    require(esum == sum(comb(degree[i], 2) for i in range(32)), "edge partition")
    require(hsum >= sum(max(0, degree[i] - 1) for i in range(32)), "anchored cover")
    require(population <= 1410, "actual four-rich count")
    print(
        "geometry:",
        name,
        "four-rich planes:",
        population,
        "full three-lines:",
        len(triples),
        flush=True,
    )


def geometry_controls():
    p = 65537
    pts = [(a + 3 * b + 9 * c, a, b) for a, b, c in product(range(3), repeat=3)]
    pts.extend((x, x * x % p, x * x * x % p) for x in range(27, 32))
    geometry("3x3x3 plus five", pts, p)
    geometry(
        "4x4x2",
        [
            (a + 4 * b + 16 * c, a, b)
            for a, b, c in product(range(4), range(4), range(2))
        ],
        p,
    )
    rng = Random(202612171412)
    heads = [[rng.randrange(p) for _ in range(4)] for j in range(11)]
    pts = [
        (
            x,
            (heads[x // 3][0] + x * heads[x // 3][1]) % p,
            (heads[x // 3][2] + x * heads[x // 3][3]) % p,
        )
        for x in range(32)
    ]
    geometry("ten three-cores plus two", pts, p)


def characteristic_controls():
    def cross3(a, b, p):
        return (
            (a[1] * b[2] - a[2] * b[1]) % p,
            (a[2] * b[0] - a[0] * b[2]) % p,
            (a[0] * b[1] - a[1] * b[0]) % p,
        )

    def normalized(v, p):
        inv = pow(next(t for t in v if t), -1, p)
        return tuple(t * inv % p for t in v)

    for p, kind in [(2, "Fano"), (3, "affine order three")]:
        pts = (
            sorted({normalized(v, p) for v in product(range(p), repeat=3) if any(v)})
            if p == 2
            else [(a, b, 1) for a, b in product(range(3), repeat=2)]
        )
        lines = set()
        for i, j in combinations(range(len(pts)), 2):
            n = cross3(pts[i], pts[j], p)
            lines.add(
                frozenset(
                    k
                    for k, v in enumerate(pts)
                    if sum(a * b for a, b in zip(n, v)) % p == 0
                )
            )
        require(
            all(len(line) == 3 for line in lines), "characteristic control line sizes"
        )
        x = len(pts)
        a = len(lines)
        h = 3 * a - x
        e = sum(bool(line & k) for line, k in combinations(lines, 2))
        q = F(3 * a * (x - 3), 29)
        slack = F(5, 2) * q + F(7, 29) * a * (x - 3) - 1 - F(7, 27) * h - F(14, 27) * e
        require((slack < 0 if p == 2 else slack == 0), "characteristic control sign")
        print(
            "characteristic control:",
            kind,
            "points",
            x,
            "lines",
            a,
            "slack",
            slack,
            flush=True,
        )


def endpoint_witness():
    found = None
    for offset in range(1, 1000, 2):
        p = (1410 * 2**48 + offset) * 2**80 + 1
        for base in range(2, 32):
            if pow(base, p - 1, p) == 1 and gcd(pow(base, (p - 1) // 2, p) - 1, p) == 1:
                found = p, base, offset
                break
        if found:
            break
    require(found is not None, "bounded prime search")
    p, base, offset = found
    require(
        p < 2**160 and (p - 1) % 2**80 == 0 and p // 2**128 == 1410,
        "prime certificate sizes/budget",
    )
    z = pow(base, (p - 1) // 32, p)
    require(pow(z, 32, p) == 1 and pow(z, 16, p) != 1, "order32")
    xs = [pow(z, i, p) for i in range(32)]
    rng = Random(202612171412)
    u = [rng.randrange(p) for _ in xs]
    v = [rng.randrange(p) for _ in xs]
    labels = set()
    for i, j, k in combinations(range(32), 3):
        du = ((xs[j] - xs[i]) * (u[k] - u[i]) - (xs[k] - xs[i]) * (u[j] - u[i])) % p
        dv = ((xs[j] - xs[i]) * (v[k] - v[i]) - (xs[k] - xs[i]) * (v[j] - v[i])) % p
        require(dv != 0, "nonjoint detecting triple")
        label = -du * pow(dv, -1, p) % p
        require(label not in labels, "three-hit scalar collision")
        labels.add(label)
        b = (
            (u[j] + label * v[j] - u[i] - label * v[i])
            * pow((xs[j] - xs[i]) % p, -1, p)
            % p
        )
        a = (u[i] + label * v[i] - b * xs[i]) % p
        require(
            [t for t in range(32) if (u[t] + label * v[t] - a - b * xs[t]) % p == 0]
            == [i, j, k],
            "exact three-hit affine support",
        )
    require(len(labels) == 4960 and p > comb(4960, 2), "full three-hit witness")
    print(
        "endpoint prime:",
        p,
        "base:",
        base,
        "offset:",
        offset,
        "budget 1410; 4960 distinct finite nonjoint three-hit labels",
        flush=True,
    )


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

    local_certificate()
    point_certificate()
    star_certificate()
    characteristic_controls()
    geometry_controls()
    endpoint_witness()
    print("PASS: four-agreement cap 1410; written geometry required.")
