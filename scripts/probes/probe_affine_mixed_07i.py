#!/usr/bin/env python3
"""Independent exact replay of the 07i mixed-core certificate.

No packages, numerical LP solver, external data, or disabled assertions are used.
The finite profiles are necessary relaxations. The universal result is Lean.
"""

from itertools import combinations
from math import comb, gcd
from fractions import Fraction


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def certificate():
    count = trials = 0
    for s in range(5, 33):
        for a in range(s * ((s - 1) // 2) // 3 + 1):
            for b in range((comb(s, 2) - 3 * a) // 6 + 1):
                for w in range(s + 1):
                    trials += 1
                    n44 = min(b * (b - 1), 4 * b * max(0, (max(0, w - 1) // 3) - 1))
                    if w == 16:
                        n44 = min(n44, 4 * (4 * b - w) + 24)
                    if w == 14:
                        n44 = min(n44, 2 * (max(0, 57 * b - 12 * w) // 8))
                    n34 = min(a * b, 3 * a * ((s - 1) // 3), 4 * b * ((s - 1) // 2))
                    for m in (1, 2, 3, 4, 5):
                        residual = max(
                            (
                                max(0, j - m) * (max(0, s - 1 - 3 * j) // 2)
                                for j in range(11)
                            ),
                            default=0,
                        )
                        n34 = min(n34, 3 * a * m + w * residual)
                    n33 = min(a * (a - 1), 3 * a * ((s - 1) // 2 - 1))
                    dense = s == 5 or comb(max(0, s - 5), 2) < a + 3 * b
                    t = max(
                        comb(s - 1, 2),
                        (s - 3) * a + 2 * (s - 4) * b,
                        max(0, comb(s, 3) - a - 4 * b) if dense else 0,
                    )
                    valid = (
                        w <= 4 * b
                        and 4 * b <= w * (max(0, w - 1) // 3)
                        and 8 * b <= n44 + 2 * w
                        and 16 * b <= n44 + 6 * w
                        and (s != 5 or a + 2 * b <= 2)
                        and (s != 12 or b != 9 or a == 0)
                        and (w != 13 or b <= 10)
                        and (w != 14 or b <= 12)
                        and (w != 16 or b <= 17)
                        and (s != 13 or 3 * a + 8 * b <= 96)
                        and t + a + 4 * b <= comb(s, 3)
                    )
                    if not valid:
                        continue
                    count += 1
                    lhs = 203 * (
                        10000000
                        + 11553970 * (4 * b - w)
                        + 2477845 * n44
                        + 1783600 * n34
                        + 295805 * n33
                    )
                    rhs = 1000000 * (
                        203 * t + 7 * a * (s - 3) + 29 * b * (s - 4)
                    ) + 2030 * (61343 * a * (s - 3) + 385715 * b * (s - 4))
                    require(lhs <= rhs, f"local price failed {(s, a, b, w)}")
    best = (Fraction(-1), (-1, -1))
    states = 0
    for r in range(16):
        for j in range(11):
            if 2 * r + 3 * j > 31:
                continue
            states += 1
            lhs = 3557894 * r + 16200030 * j
            rhs = (
                26162854
                + 6932382 * max(0, j - 1)
                + 1486707 * j * (j - 1)
                + 1070160 * r * j
                + 177483 * r * (r - 1)
            )
            require(lhs <= rhs, f"point price failed {(r, j)}")
            z = (
                Fraction(29 * 61343 * r, 3)
                + 7 * 385715 * j
                - 1155397 * max(j - 1, 0)
                - 495569 * comb(j, 2)
                - 178360 * r * j
                - 59161 * comb(r, 2)
            )
            best = max(best, (z, (r, j)))
    require(496 + 32 * best[0] / 1000000 < 636, "global integer rounding failed")
    require(
        2**137 < 635 * 2**128 and 672 * 2**128 <= 2**138, "characteristic two sieve"
    )
    require(
        3**86 < 635 * 2**128 and 672 * 2**128 <= 3**87, "characteristic three sieve"
    )
    for s in range(20, 33):
        for r in range(16):
            for j in range(11):
                if 2 * r + 3 * j > s - 1:
                    continue
                lhs = 1218 * (
                    11553970 * max(0, j - 1)
                    + 2477845 * j * (j - 1)
                    + 1783600 * r * j
                    + 295805 * r * (r - 1)
                )
                rhs = 628452580 * (s - 3) * r + 1766102175 * (s - 4) * j
                require(lhs <= rhs, f"large-plane point price failed {(s, r, j)}")
    for p, e in ((5, 59), (7, 48)):
        require(
            p**e < 635 * 2**128 and 672 * 2**128 <= p ** (e + 1),
            f"characteristic {p} sieve",
        )
    print(
        f"finite local table: {count} accepted / {trials} tested; point states: {states}"
    )
    print(
        f"exact global bound: {496 + 32 * best[0] / 1000000}; attaining relaxed point: {best[1]}"
    )


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def normalize(v):
    g = 0
    for x in v:
        g = gcd(g, x)
    require(g > 0, "zero plane normal")
    if next(x for x in v if x) < 0:
        g = -g
    return tuple(x // g for x in v)


def geometry(points):
    n = len(points)
    require(n == 32 and len({p[0] for p in points}) == n, "injective 32-site grid")
    lines = set()
    for i, j in combinations(range(n), 2):
        direction = sub(points[j], points[i])
        lines.add(
            frozenset(
                k
                for k in range(n)
                if cross(direction, sub(points[k], points[i])) == (0, 0, 0)
            )
        )
    planes = {}
    for i, j, k in combinations(range(n), 3):
        normal = cross(sub(points[j], points[i]), sub(points[k], points[i]))
        if normal != (0, 0, 0):
            key = normalize((*normal, -dot(normal, points[i])))
            if key not in planes:
                planes[key] = frozenset(
                    a for a in range(n) if dot(key[:3], points[a]) + key[3] == 0
                )
    require(len(set(planes.values())) == len(planes), "full-plane uniqueness")
    threes = [k for k in lines if len(k) == 3]
    fours = [k for k in lines if len(k) == 4]
    heavy = [p for p in planes.values() if len(p) >= 5]
    total_h = total_cost = total_t = 0
    total_charge = Fraction(0)
    for p in heavy:
        s = len(p)
        local = [k for k in fours if k <= p]
        union = frozenset().union(*local)
        h = 4 * len(local) - len(union)
        full = [k for k in lines if k <= p]
        t = comb(s, 3) - sum(comb(len(k), 3) for k in full)
        c = len(local) * (s - 4)
        charge = Fraction(t) + sum(
            (Fraction(comb(len(k), 3) * (s - len(k)), 32 - len(k)) for k in full),
            Fraction(0),
        )
        edges = sum(bool(k & j) for k in local for j in local if k != j)
        small = [k for k in threes if k <= p]
        e33 = sum(bool(k & j) for k in small for j in small if k != j)
        e34 = sum(bool(k & j) for k in small for j in local)
        require(
            10000000 + 11553970 * h + 2477845 * edges + 1783600 * e34 + 295805 * e33
            <= 1000000 * charge + 613430 * len(small) * (s - 3) + 3857150 * c,
            "actual mixed plane price",
        )
        if s == 13:
            require(
                3 * len(small) + 8 * len(local) <= 96, "new mixed thirteen-site cap"
            )
        if len(union) == 14:
            require(
                4 * edges + 12 * len(union) <= 57 * len(local),
                "new fourteen-site pair cap",
            )
        require(
            (s - 3) * len(small) + 2 * (s - 4) * len(local) <= t, "mixed triple flags"
        )
        require(t + len(small) + 4 * len(local) <= comb(s, 3), "mixed triple debit")
        require(3 * len(small) + 6 * len(local) <= comb(s, 2), "mixed pair resource")
        for i in p:
            r = sum(i in k for k in small)
            j = sum(i in k for k in local)
            require(2 * r + 3 * j <= s - 1, "mixed site capacity")
        total_charge += charge
        if 3 * len(local) > comb(s - 5, 2):
            require(max(map(len, full)) <= 4, "dense cores fail to exclude large line")
            require(
                3 * comb(s, 3) <= 3 * t + comb(s, 2) + 6 * len(local), "triple envelope"
            )
        total_h += h
        total_cost += c
        total_t += t
    degrees = [sum(i in k for k in fours) for i in range(n)]
    require(sum(degrees) == 4 * len(fours), "degree identity")
    require(sum(max(d - 1, 0) for d in degrees) <= total_h, "anchored coverage")
    require(total_cost == 28 * len(fours), "exterior pencil partition")
    require(total_t + 4 * len(fours) <= comb(n, 3), "triple resource")
    require(total_charge <= 4960, "corrected-triple resource")
    require(len(heavy) <= 635, "actual weighted global bound")
    print(
        f"coordinate control: {len(lines)} cores, {len(fours)} four-cores, "
        f"{len(heavy)} five-rich planes, H={total_h}"
    )


def endpoint():
    cofactor = 81299
    p = cofactor * 2**121 + 1
    require(all(cofactor % d for d in range(2, 286)), "odd cofactor")
    require(
        pow(3, p - 1, p) == 1
        and all(pow(3, (p - 1) // d, p) != 1 for d in (2, cofactor)),
        "Lucas",
    )
    root = pow(3, (p - 1) // 32, p)
    require(root == 95537133857711971877827156682102921425540, "generator")
    require(pow(root, 16, p) == p - 1 and p // 2**128 == 635 and p < 2**256, "endpoint")


def main():
    endpoint()
    certificate()
    geometry(
        [
            (a + 4 * b + 16 * c, b, c)
            for a in range(4)
            for b in range(4)
            for c in range(2)
        ]
    )
    geometry([(x, x * x, x * x * x) for x in range(32)])
    geometry([(x, (x // 4) ** 2, x // 4) for x in range(32)])
    # Removing the small-plane premises must produce a failing relaxed profile.
    s, a, t = 5, 3, 7
    n33 = 6
    lhs = 203 * (10000000 + 295805 * n33)
    rhs = 1000000 * (203 * t + 7 * a * (s - 3)) + 2030 * 61343 * a * (s - 3)
    require(lhs > rhs, "necessary five-site premise negative control failed")
    print("PASS: exact certificate, row-coordinate controls, and negative control")


if __name__ == "__main__":
    main()
