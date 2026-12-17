#!/usr/bin/env python3
"""Exact mixed-line certificate; no solver or third-party dependency."""

import argparse
from fractions import Fraction as F
from math import comb, lcm

SCALE = 474890080
A3, A4, BH, B44, B34, B33, Z = (
    28525812,
    183171888,
    605030335,
    182420875,
    68937379,
    25675440,
    2219196609,
)
QDEN = lcm(30, 29, 28, 290, 70, *(10 * (32 - d) for d in range(5, 32)))


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def balanced(w, total):
    a, b = divmod(total, w)
    return (w - b) * comb(a, 2) + b * comb(a + 1, 2)


def degree_tables(x):
    """Independent maxima of sum(g) and sum(d*g), at fixed positive d count/sum."""
    m = (x - 1) // 3
    caps = [{0: 0}]
    mixes = [{0: 0}]
    for w in range(1, x + 1):
        c = {}
        e = {}
        for total, v in caps[-1].items():
            for d in range(1, m + 1):
                g = (x - 1 - 3 * d) // 2
                c[total + d] = max(c.get(total + d, -1), v + g)
        for total, v in mixes[-1].items():
            for d in range(1, m + 1):
                g = (x - 1 - 3 * d) // 2
                e[total + d] = max(e.get(total + d, -1), v + d * g)
        caps.append(c)
        mixes.append(e)
    return caps, mixes


def profiles():
    """Necessary incidence conditions; retains geometrically impossible states."""
    for x in range(5, 33):
        cap, mix = degree_tables(x)
        m3, m4 = (x - 1) // 2, (x - 1) // 3
        for d in range(2, x):
            r = x - d
            cap3 = (
                0
                if d == 2
                else x * m3 // 3
                if d <= 4
                else (d * (r // 2) + r * min(m3, r - 1)) // 3
            )
            cap4 = (
                0
                if d < 4
                else x * m4 // 4
                if d == 4
                else (d * (r // 3) + r * min(m4, (r - 1) // 2)) // 4
            )
            for b in range(cap4 + 1):
                if d == 4 and b == 0:
                    continue
                for a in range(cap3 + 1):
                    if d == 3 and a == 0:
                        continue
                    pairs = 3 * a + 6 * b + (comb(d, 2) if d > 4 else 0)
                    if pairs > comb(x, 2):
                        continue
                    if d >= 4 and a + 3 * (b - (d == 4)) > comb(r, 2):
                        continue
                    if x == 5 and (a > 2 or (a and b)):
                        continue
                    if x == 7 and d == 3 and a > 6:
                        continue
                    if d <= 4:
                        q = (
                            3 * a * (x - 3) * (QDEN // 29)
                            + 6 * b * (x - 4) * (QDEN // 28)
                            + (comb(x, 2) - pairs) * (x - 2) * (QDEN // 30)
                        )
                    else:
                        t = max(
                            comb(x - 1, 2),
                            comb(x, 3) - comb(d, 3) - min(d, r + 1) * comb(r, 2) // 3,
                        )
                        q = (
                            t * (QDEN // 10)
                            + a * (x - 3) * (QDEN // 290)
                            + b * (x - 4) * (QDEN // 70)
                            + comb(d, 3) * (x - d) * (QDEN // (10 * (32 - d)))
                        )
                    unions = (
                        [0]
                        if b == 0
                        else [4]
                        if b == 1
                        else range(7, min(x, 4 * b) + 1)
                    )
                    for w in unions:
                        if w and (
                            4 * b > w * ((w - 1) // 3)
                            or balanced(w, 4 * b) > comb(b, 2)
                        ):
                            continue
                        if w == 13 and b in (12, 13):
                            continue
                        if (x, b, w) == (12, 9, 12) and a > 1:
                            continue
                        if 3 * a > cap[w].get(4 * b, -10000) + (x - w) * m3:
                            continue
                        if b < 2:
                            e44 = 0
                        else:
                            m = (w - 1) // 3
                            u, v = divmod(4 * b - w, m - 1)
                            e44 = min(comb(b, 2), u * comb(m, 2) + comb(v + 1, 2))
                        e34 = min(a * b, 3 * a * m4, 4 * b * m3, mix[w].get(4 * b, 0))
                        e33 = min(comb(a, 2), 3 * a * (m3 - 1) // 2)
                        yield (x, d, a, b, w), q, (4 * b - w, e44, e34, e33)


def local_certificate():
    count = 0
    tight = []
    allowance = (496 * SCALE + 32 * Z) - 643 * SCALE
    near_four = set()
    for state, q, (h, e44, e34, e33) in profiles():
        x, d, a, b, w = state
        residual = q * SCALE + QDEN * (
            A3 * a * (x - 3)
            + A4 * b * (x - 4)
            - BH * h
            - B44 * e44
            - B34 * e34
            - B33 * e33
            - SCALE
        )
        require(residual >= 0, "negative local price: " + str((state, residual)))
        if (x, b) == (7, 2):
            require(residual * 1169680 >= SCALE * QDEN * 2856153, "seven-site surplus")
        if (x, b) == (6, 1):
            require(residual * 2339360 >= SCALE * QDEN * 3147339, "six-site surplus")
        if residual == 0:
            tight.append(state)
        if residual <= allowance * QDEN and b > 0 and x >= 6:
            near_four.add(state)
        count += 1
    require(
        set(tight)
        == {
            (5, 2, 0, 0, 0),
            (5, 3, 2, 0, 0),
            (5, 4, 0, 1, 4),
            (13, 4, 2, 11, 13),
            (16, 4, 0, 20, 16),
        },
        "local equality profiles",
    )
    require(count == 4186495, "profile count changed")
    expected = {(6, 4, a, 1, 4) for a in (0, 1)} | {(7, 4, 0, 2, 7)}
    expected |= {(12, 4, a, 9, 12) for a in (0, 1)}
    expected |= {(13, 4, a, 11, 13) for a in range(5)}
    expected |= {(14, 4, 0, 14, 14), (16, 4, 0, 20, 16)}
    require(near_four == expected, "near-equality geometric profile list")
    print(
        "near equality: exactly",
        len(near_four),
        "four-line profiles at M>=643",
        flush=True,
    )
    print("local profiles:", count, "tight:", tight, flush=True)


def point_certificate():
    count = 0
    tight = []
    for b in range(11):
        for a in range((31 - 3 * b) // 2 + 1):
            residual = 3 * Z - (
                29 * A3 * a
                + 21 * A4 * b
                - 3 * BH * max(0, b - 1)
                - 3 * B44 * comb(b, 2)
                - 3 * B34 * a * b
                - 3 * B33 * comb(a, 2)
            )
            require(residual >= 0, "negative point price " + str((a, b)))
            if residual == 0:
                tight.append((a, b))
            count += 1
    require(
        count == 96 and set(tight) == {(9, 1), (0, 4), (1, 4)},
        "point equality profiles",
    )
    bound = F(496 * SCALE + 32 * Z, SCALE)
    require(bound == F(47192083, 73105) and 645 <= bound < 646, "final rational cap")
    require(
        3**80 < 642 * 2**128 < 1128 * 2**128 < 3**88, "characteristic-three exclusion"
    )
    require(all(v > 0 for v in (A3, A4, BH, B44, B34, B33, Z)), "signs")
    print(
        "point profiles:",
        count,
        "tight:",
        tight,
        "global cap:",
        bound,
        "floor:",
        int(bound),
        flush=True,
    )


def rigidity_certificate():
    gap = F(496 * SCALE + 32 * Z - 643 * SCALE, SCALE)
    require(gap == F(185568, 73105), "near equality allowance")
    beta = F(BH, SCALE)
    sigma = F(2856153, 1169680)
    tau = F(3147339, 2339360)
    gamma = F(Z - 7 * A4, SCALE)
    delta0 = F(2946311, 2339360)
    delta5 = F(258673, 2339360)
    require(beta + sigma > gap and 4 * beta > gap, "vanishing covering defect")
    require(2 * sigma > gap, "at most one exceptional plane")
    require(
        sigma + gamma > gap and sigma + tau > gap,
        "exceptional seven-site plane exclusion",
    )
    require(2 * gamma > gap and 3 * tau > gap, "isolated four-line exclusion")
    require(3 * delta0 > gap, "at most two uncovered sites")
    require(
        balanced(12, 43) > comb(11, 2), "all thirteen component degrees at least two"
    )
    for b, lower in [(0, delta0), (5, delta5)]:
        values = []
        for a in range((31 - 3 * b) // 2 + 1):
            val = F(
                3 * Z
                - (
                    29 * A3 * a
                    + 21 * A4 * b
                    - 3 * BH * max(0, b - 1)
                    - 3 * B44 * comb(b, 2)
                    - 3 * B34 * a * b
                    - 3 * B33 * comb(a, 2)
                ),
                3 * SCALE,
            )
            values.append(val)
        require(min(values) == lower, "point deficit minimum " + str(b))
    cases = []
    for u in range(3):
        for a in range(3):
            for b in range(3):
                for c in range(3):
                    for d in range(3):
                        if u + 12 * a + 13 * b + 14 * c + 16 * d != 32:
                            continue
                        cases.append((u, a, b, c, d))
                        require(
                            u * delta0 + 16 * d * delta5 > gap,
                            "closed-component point deficits",
                        )
    require(cases == [(0, 0, 0, 0, 2), (2, 0, 0, 1, 1)], "component partitions")
    require(
        gap * 2339360 == 5938176 and 16 * delta5 * 2339360 == 4138768,
        "Lean component coefficients",
    )
    print(
        "rigidity: all closed-component partitions excluded at M>=643; cap 642",
        flush=True,
    )


def cross(a, b, p):
    return (
        (a[1] * b[2] - a[2] * b[1]) % p,
        (a[2] * b[0] - a[0] * b[2]) % p,
        (a[0] * b[1] - a[1] * b[0]) % p,
    )


def geometric_control(name, points, p):
    from itertools import combinations
    from collections import Counter

    require(
        len(points) == 32 and len({a[0] for a in points}) == 32, "injective control"
    )
    lines = set()
    planes = {}
    for i, j in combinations(range(32), 2):
        vi = points[i]
        vj = points[j]
        inv = pow((vj[0] - vi[0]) % p, -1, p)
        slopes = tuple((vj[k] - vi[k]) * inv % p for k in (1, 2))
        lines.add(
            frozenset(
                h
                for h, v in enumerate(points)
                if all(
                    (v[k] - vi[k] - (v[0] - vi[0]) * slopes[k - 1]) % p == 0
                    for k in (1, 2)
                )
            )
        )
    for i, j, k in combinations(range(32), 3):
        v = points[i]
        a = tuple((points[j][d] - v[d]) % p for d in range(3))
        b = tuple((points[k][d] - v[d]) % p for d in range(3))
        n = cross(a, b, p)
        if not any(n):
            continue
        inv = pow(next(t for t in n if t), -1, p)
        n = tuple(t * inv % p for t in n)
        rhs = sum(t * s for t, s in zip(n, v)) % p
        eq = (*n, rhs)
        if eq not in planes:
            planes[eq] = frozenset(
                h
                for h, point in enumerate(points)
                if sum(t * s for t, s in zip(n, point)) % p == rhs
            )
    require(planes, "noncollinear control")
    totals = [F(0), 0, 0, 0, 0, 0, 0]
    population = 0
    for support in planes.values():
        x = len(support)
        ls = [line for line in lines if line <= support]
        threes = [line for line in ls if len(line) == 3]
        fours = [line for line in ls if len(line) == 4]
        a, b = len(threes), len(fours)
        w = len(set().union(*fours)) if fours else 0
        h = 4 * b - w
        e33 = sum(bool(line & k) for line, k in combinations(threes, 2))
        e44 = sum(bool(line & k) for line, k in combinations(fours, 2))
        e34 = sum(bool(line & k) for line in threes for k in fours)
        q = sum(
            (F(comb(len(line), 2) * (x - len(line)), 32 - len(line)) for line in ls),
            F(0),
        )
        t = comb(x, 3) - sum(comb(len(line), 3) for line in ls)
        q2 = F(t, 10) + sum(
            (
                F(comb(len(line), 3) * (x - len(line)), 10 * (32 - len(line)))
                for line in ls
            ),
            F(0),
        )
        require(q == q2, "independent pair/triple identity")
        value = (
            SCALE * q
            + A3 * a * (x - 3)
            + A4 * b * (x - 4)
            - BH * h
            - B44 * e44
            - B34 * e34
            - B33 * e33
        )
        require(value >= (SCALE if x >= 5 else 0), "actual local geometry price")
        for j, v in enumerate((q, a * (x - 3), b * (x - 4), h, e33, e34, e44)):
            totals[j] += v
        population += x >= 5
    three = [line for line in lines if len(line) == 3]
    four = [line for line in lines if len(line) == 4]
    d3 = Counter(i for line in three for i in line)
    d4 = Counter(i for line in four for i in line)
    require(totals[:3] == [496, 29 * len(three), 28 * len(four)], "global partitions")
    require(totals[3] >= sum(max(0, d4[i] - 1) for i in range(32)), "anchored cover")
    require(
        totals[4:]
        == [
            sum(comb(d3[i], 2) for i in range(32)),
            sum(d3[i] * d4[i] for i in range(32)),
            sum(comb(d4[i], 2) for i in range(32)),
        ],
        "edge partitions",
    )
    require(population <= 642, "geometric cap")
    print(
        "geometry:",
        name,
        "line sizes",
        dict(sorted(Counter(map(len, lines)).items())),
        "five-rich planes",
        population,
        flush=True,
    )


def geometric_controls():
    from itertools import product
    from random import Random

    p = 65537
    geometric_control(
        "4x4x2",
        [
            (a + 4 * b + 16 * c, a, b)
            for a, b, c in product(range(4), range(4), range(2))
        ],
        p,
    )
    pts = [(a + 3 * b + 9 * c, a, b) for a, b, c in product(range(3), repeat=3)]
    pts.extend((x, x * x % p, x * x * x % p) for x in range(27, 32))
    geometric_control("3x3x3 plus five", pts, p)
    rng = Random(20261217645)
    for block in (3, 4, 6):
        heads = [[rng.randrange(p) for _ in range(4)] for j in range(11)]
        pts = [
            (
                x,
                (heads[x // block][0] + x * heads[x // block][1]) % p,
                (heads[x // block][2] + x * heads[x // block][3]) % p,
            )
            for x in range(32)
        ]
        geometric_control("affine cores " + str(block), pts, p)


def endpoint_witness():
    from itertools import combinations
    from math import gcd

    # Bounded search with a deterministic primality certificate, never a probable-prime verdict.
    found = None
    for offset in range(1, 1000, 2):
        p = (642 * 2**48 + offset) * 2**80 + 1
        for base in range(2, 32):
            if pow(base, p - 1, p) == 1 and gcd(pow(base, (p - 1) // 2, p) - 1, p) == 1:
                found = (p, base, offset)
                break
        if found:
            break
    require(found is not None, "bounded prime search exhausted")
    p, base, offset = found
    require(p < 2**160 and (p - 1) % 2**80 == 0, "prime certificate size")
    # Each prime divisor has order divisible by 2^80, hence exceeds sqrt(p).
    require(p // 2**128 == 642, "endpoint budget")
    z = pow(base, (p - 1) // 32, p)
    require(pow(z, 32, p) == 1 and pow(z, 16, p) != 1, "order32")
    xs = [pow(z, i, p) for i in range(32)]
    constant = z * z % p
    polys = []
    for ss in combinations(range(32), 4):
        if sum(ss) % 32 != 2:
            continue
        loc = [1]
        for i in ss:
            nxt = [0] * (len(loc) + 1)
            for j, c in enumerate(loc):
                nxt[j] = (nxt[j] - xs[i] * c) % p
                nxt[j + 1] = (nxt[j + 1] + c) % p
            loc = nxt
        require(loc[0] == constant, "product class constant")
        polys.append((ss, tuple(-loc[j] % p for j in (1, 2, 3))))
    require(len(polys) == 1128, "four-subset count")
    found_anchor = False
    for anchor in range(2, 100):
        if anchor in xs:
            continue
        vals = [(f[0] + anchor * f[1] + anchor * anchor * f[2]) % p for ss, f in polys]
        if len(set(vals)) == 1128:
            found_anchor = True
            break
    require(found_anchor, "bounded anchor search exhausted")
    v = [pow((x - anchor) % p, -1, p) for x in xs]
    u = [(pow(x, 4, p) + constant) * pow(x, -1, p) * vi % p for x, vi in zip(xs, v)]
    for (ss, f), value in zip(polys, vals):
        label = -value % p
        b = f[2]
        a = (f[1] + anchor * b) % p
        hits = [
            i for i, x in enumerate(xs) if (u[i] + label * v[i] - a - b * x) % p == 0
        ]
        require(hits == list(ss), "exact four-hit support")
        i, j, k = ss[:3]
        require(
            ((xs[j] - xs[i]) * (v[k] - v[i]) - (xs[k] - xs[i]) * (v[j] - v[i])) % p
            != 0,
            "nonjoint direction",
        )
    print(
        "endpoint prime:",
        p,
        "base:",
        base,
        "offset:",
        offset,
        "anchor:",
        anchor,
        "1128 distinct nonjoint labels; budget 642",
        flush=True,
    )


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
    point_certificate()
    local_certificate()
    rigidity_certificate()
    geometric_controls()
    endpoint_witness()
    print("PASS: exact upper certificate 642; written geometry is required.")
