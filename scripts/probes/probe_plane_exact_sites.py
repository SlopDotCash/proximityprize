#!/usr/bin/env python3
"""Exact site charges and the disjoint-owner branch at deficit seven."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb

from probe_affine_line_pencils import (
    near_shapes,
    plane_budget,
    profile_rows,
    price,
    require,
    upper,
)
from probe_plane_site_debits import ORDINARY
from probe_plane_external_components import LARGE, rest


def g(d):
    return F((d - 3) * (3 * d - 8), 6)


def increase(r, m):
    return g(r + m) - g(r)


def exact_identity():
    for x in range(4, 33):
        for a in range(comb(x, 2) // 3 + 1):
            s = F(comb(x, 3) - 4 + a * (x - 4), 4)
            require(s == plane_budget(x, 3, a), ("plane formula", x, a))
    for d in range(16):
        require(g(d) == 4 + comb(d, 2) - F(7 * d, 3) and g(d) >= 0, ("site", d))
        for m in range(16 - d):
            require(
                increase(d, m) == m * (d - F(7, 3)) + comb(m, 2), ("increment", d, m)
            )
    for (x, a), want in zip(sorted(LARGE), (-1, 0, 2, -1)):
        charge = plane_budget(x, 3, a) + 4 * x - 7 * a + F(comb(x, 2) - 3 * a, 4)
        require(charge == want, ("owner", x, charge))
    for h, low, p, cost in [
        (0, 1, 2, F(5, 3)),
        (1, 0, 3, F(11, 3)),
        (2, 1, 5, 6),
        (4, 2, 4, 6),
    ]:
        require(
            F(2 * h - low, 3) + p == cost and cost >= F(5 * max(1, low), 3),
            ("component", h, low),
        )
    # Nonnegative linear combination of the two inequalities at a shared line.
    # Variables are H, L, P_H, P_L, H_star, L_star.
    target = (F(2, 3), F(-1, 3), 1, 1, F(-11, 12), F(1, 6))
    first = (3, -4, 0, 2, -1, 2)
    second = (2, 0, 1, 0, -4, 0)
    difference = tuple(
        x - F(1, 12) * a - F(5, 24) * b for x, a, b in zip(target, first, second)
    )
    require(difference == (0, 0, F(19, 24), F(5, 6), 0, 0), difference)


def inventory():
    lower = {}
    records = defaultdict(set)
    for x, d, a, w, e, budget in profile_rows():
        if d > 3 or (w, a) in {(7, 7), (8, 8), (9, 11), (9, 12)} or (x, a) == (10, 13):
            continue
        if (x, a) == (9, 10):
            e = min(e, 36)
        if (x, a, w) == (10, 12, 10):
            e = min(e, 49)
        if budget - upper(a, e) > 7:
            continue
        rows = (
            [(0, (1,) * (3 * a), budget, set())]
            if a <= 1
            else near_shapes(a, w, e, budget, limit=7)
        )
        for actual, degrees, gap, opts in rows:
            key = x, a
            if key in LARGE:
                require(
                    min(degrees) >= {7: 2, 9: 3, 11: 3, 13: 6}[x] and w == x,
                    ("owner", key),
                )
                require(gap >= LARGE[key], ("owner price", key))
                if x == 7:
                    require(
                        degrees == (2, 2, 2, 3, 3, 3, 3) and opts == {(2, 3, 3)},
                        "seven-site roles",
                    )
                if x == 9:
                    require(degrees == (3, 3, 3, 3, 3, 3, 4, 4, 4), "nine-site roles")
                require(all(5 <= sum(q) - 3 <= 15 for q in opts), ("owner line", key))
                continue
            if key in ORDINARY:
                require(gap == ORDINARY[key], ("standard", key))
                if a >= 2:
                    require(
                        w == x
                        and (x, degrees, tuple(sorted(opts)))
                        in {
                            (5, (1, 1, 1, 1, 2), ((1, 1, 2),)),
                            (6, (2, 2, 2, 2, 2, 2), ((2, 2, 2),)),
                        },
                        ("standard shapes", key),
                    )
                continue
            if key == (8, 7):
                # Exact eight-site prices verified by the deficit-six replay.
                require(
                    degrees in {(1, 2, 3, 3, 3, 3, 3, 3), (2, 2, 2, 3, 3, 3, 3, 3)},
                    degrees,
                )
                gap = max(gap, F(187, 60))
            require(gap >= F(43, 20), ("exception price", key))
            require(all(0 <= sum(q) - 3 <= 15 for q in opts), ("exceptional line", key))
            lower[key] = min(gap, lower.get(key, gap))
            records[key].add(
                ((0,) * (x - w) + degrees, budget - actual, tuple(sorted(opts)))
            )
    return lower, records


def coarse(lower):
    for u, v, y, w in product(range(5), range(4), range(3), range(3)):
        owners = (7,) * u + (9,) * v + (11,) * y + (13,) * w
        if sum(owners) > 32:
            continue
        need = 3 * u + 6 * v + 7 * y
        for m in range(4 - y - w):
            for extras in combinations_with_replacement(lower, m):
                xs = sum(x for x, _ in extras)
                fixed = (
                    F(3 * v, 4)
                    + F(43 * y, 20)
                    + F(9 * w, 4)
                    + sum(lower[e] for e in extras)
                )
                for t in range(
                    min(need, sum(x % 2 for x, _ in extras) * (u + v + y)) + 1
                ):
                    z = max(0, 32 - sum(owners) - xs + 2 * t)
                    bill = fixed + F(z + need - t, 4)
                    if bill <= 7:
                        yield owners, extras, t, z, 7 - bill


def double_cases(rows):
    for owners, extras, _, _, slack in rows:
        require(
            set(owners) == {7}
            and set(extras) <= {(6, 3), (7, 5)}
            and slack <= F(7, 20),
            ("double", owners, extras, slack),
        )
    for r, minimum in [
        ((1, 2, 2), F(61, 120)),
        ((1, 3, 3), F(1, 2)),
        ((2, 2, 3), F(7, 48)),
    ]:
        require(price(sum(r) - 3) + rest(r, False) == minimum, ("unshared", r))
    require(
        min(F(61, 120), 3 * F(7, 48), F(16, 5) - F(5, 2)) > F(7, 20), "double exclusion"
    )


def meeting(owner, degrees, odd):
    """Lower bound for increments at one owner, with a parity credit."""
    k = len(degrees)
    if not k:
        return 0
    if k == 2 and owner == 13:
        return None
    parity = F(-1, 4) if k == 2 and odd else 0
    if owner == 7:
        if k < 3:
            return F(5 * sum(degrees), 3) + parity
        return min(
            F(11 * (a + b - 2) - 2 * (low - 1), 12)
            for a, b, low in permutations(degrees)
        ) + sum(comb(x - 1, 2) for x in degrees)
    r = {9: 3, 11: 3, 13: 6}[owner]
    return sum(increase(r, d - int(k == 3)) for d in degrees) + parity


@cache
def intersections(owners, degrees, odd, room, opts, touched=False):
    """Try every degree submultiset at every owner. Return minima by contact status."""
    if not owners:
        if len(degrees) > room:
            return ()
        return ((touched, sum(g(max(3, x)) for x in degrees)),)
    owner, *tail = owners
    best = {}
    for k in range(4):
        for chosen in sorted(set(combinations(degrees, k))):
            if k == 3 and chosen not in opts:
                continue
            local = meeting(owner, chosen, odd)
            if local is None:
                continue
            left = list(degrees)
            for degree in chosen:
                left.remove(degree)
            for contact, sub in intersections(
                tuple(tail), tuple(left), odd, room, opts, touched or bool(k)
            ):
                total = local + sub
                best[contact] = min(total, best.get(contact, total))
    return tuple(sorted(best.items()))


def singles(rows, records):
    survivors = []
    trials = 0
    for owners, key in sorted({(o, e[0]) for o, e, _, _, _ in rows}):
        x, _ = key
        for degrees, cost, opts in sorted(records[key]):
            base = 8 - owners.count(7) - owners.count(13) + 2 * owners.count(11) + cost
            for hit, delta in intersections(
                owners, degrees, x % 2, 32 - sum(owners), opts
            ):
                trials += 1
                if base + delta <= 7:
                    require(
                        not hit and owners == (7, 7, 7),
                        ("contact", owners, key, degrees),
                    )
                    survivors.append((key, degrees, 7 - base - delta))
    want = [
        ((7, 5), (1, 2, 2, 2, 2, 3, 3), F(1, 2)),
        ((8, 7), (1, 2, 3, 3, 3, 3, 3, 3), 1),
        ((8, 7), (2, 2, 2, 3, 3, 3, 3, 3), 0),
    ]
    require(trials == 76 and survivors == want, (trials, survivors))
    print("Single-exception degree/meeting alternatives:", trials)
    for key, degrees, s in survivors:
        print("Exterior exception:", key, degrees, "slack", s)
    # With no touching, a seven crossing alone would cost 5/3.
    # At slack <=1/2 all eleven degrees must be 3 by the incidence sum.
    candidates = [
        ds
        for ds in combinations_with_replacement(range(1, 5), 11)
        if sum(ds) % 3 == 0 and sum(g(d) for d in ds) <= F(1, 2)
    ]
    require(candidates == [(3,) * 11], candidates)
    require(
        all(4 + s + 3 * t != 6 for s in (0, 1) for t in range(3)), "133 or 223 line"
    )
    require(6 * g(4) > 1, "uniform degree increment")


def pure(rows):
    residual = []
    for owners, extras, _, z, _ in rows:
        require(not extras and z == 32 - sum(owners), "outside count")
        s = 7 - (8 - owners.count(7) - owners.count(13) + 2 * owners.count(11))
        if s < 0:
            continue
        if s > 2:
            require(
                owners == (7, 7, 7, 7) and s == 3 and z == 4, ("high slack", owners)
            )
            require(
                2 * F(5, 3) > 3 and F(11, 3) > 3 and g(0) > 3 and 5 < 2 * z,
                "four outside",
            )
        elif z % 10 == 0 or (s == 2 and z >= 6 and (z - 6) % 10 == 0):
            residual.append((owners, z, s))
    require(
        sorted(residual)
        == [((7, 7, 7, 11), 0, 0), ((7, 7, 9, 9), 0, 1), ((9, 13), 10, 0)],
        residual,
    )
    print("No-exception residuals:", sorted(residual))
    require(3 * 4 > 6 and 5 * 4 > 16, "nine-site projections")
    require(6 * 4 + 3 > 18 + 2 * 4 and 6 * 2 > 2 * 4, "extra saturated incidences")
    even_four = [
        es
        for es in combinations(list(combinations(range(4), 2)), 4)
        if all(sum(v in e for e in es) % 2 == 0 for v in range(4))
    ]
    require(
        len(even_four) == 3
        and all(
            all(sum(v in e for e in es) == 2 for v in range(4)) for es in even_four
        ),
        "four-cycle leave",
    )
    for x in (7, 11):
        for r in range(2 if x == 7 else 3, (x - 1) // 2 + 1):
            h = x - 1 - 2 * r
            t = (comb(32 - x, 2) + (31 - x) * h) % 3
            require(t == (0 if x == 7 else h // 2), ("anchors", x, r, t))
    require([t for t in range(7, 10) if (t - 7) % 3 == 0] == [7], "eleven anchors")
    require(2 * 2 * 3 > 16 - 7 and 3 < 7, "at most one nonconstant triangle")


if __name__ == "__main__":
    exact_identity()
    lower, records = inventory()
    rows = list(coarse(lower))
    sizes = Counter(len(e) for _, e, _, _, _ in rows)
    require(sizes == {0: 17, 1: 47, 2: 11}, sizes)
    print("Deficit-seven disjoint tuples by exceptional count:", sizes)
    double_cases([r for r in rows if len(r[1]) == 2])
    singles([r for r in rows if len(r[1]) == 1], records)
    pure([r for r in rows if not r[1]])
