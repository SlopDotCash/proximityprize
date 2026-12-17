#!/usr/bin/env python3
"""Exact finite checks for plane-eight-disjoint.md.

Use with the local eleven-, twelve- and thirteen-site exclusions.
"""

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
from probe_plane_exact_sites import g, meeting


def inventory():
    lower = {}
    records = defaultdict(set)
    for x, d, a, w, e, budget in profile_rows():
        if (
            d > 3
            or (w, a) in {(7, 7), (8, 8), (9, 11), (9, 12)}
            or (x, a) in {(10, 13), (11, 16), (12, 20), (13, 25), (13, 26)}
        ):
            continue
        if (x, a) == (9, 10):
            e = min(e, 36)
        if (x, a, w) == (10, 12, 10):
            e = min(e, 49)
        if budget - upper(a, e) > 8:
            continue
        rows = (
            [(0, (1,) * (3 * a), budget, {(1, 1, 1)} if a else set())]
            if a <= 1
            else near_shapes(a, w, e, budget, limit=8)
        )
        for actual, degrees, gap, opts in rows:
            key = x, a
            if key in LARGE:
                require(
                    min(degrees) >= {7: 2, 9: 3}[x] and w == x,
                    ("owner", key),
                )
                require(gap >= LARGE[key], ("owner price", key))
                continue
            if key in ORDINARY:
                require(gap == ORDINARY[key], ("standard", key))
                continue
            if key == (8, 7):
                # Delete the leaf to obtain a complete quadrangle.
                if degrees == (1, 2, 3, 3, 3, 3, 3, 3):
                    opts = {r for r in opts if 1 not in r or r == (1, 3, 3)}
                    gap = max(gap, F(187, 60))
                else:
                    require(degrees == (2, 2, 2, 3, 3, 3, 3, 3), degrees)
                    gap = max(gap, F(18, 5))
            require(gap >= F(11, 5), ("exception price", key))
            lower[key] = min(gap, lower.get(key, gap))
            records[key].add(
                ((0,) * (x - w) + degrees, budget - actual, tuple(sorted(opts)))
            )
    return lower, records


def coarse(lower):
    for u, v in product(range(5), range(4)):
        owners = (7,) * u + (9,) * v
        if sum(owners) > 32:
            continue
        need = 3 * u + 6 * v
        for m in range(4):
            for extras in combinations_with_replacement(sorted(lower), m):
                xs = sum(x for x, _ in extras)
                fixed = F(3 * v, 4) + sum(lower[e] for e in extras)
                for t in range(min(need, sum(x % 2 for x, _ in extras) * (u + v)) + 1):
                    z = max(0, 32 - sum(owners) - xs + 2 * t)
                    if fixed + F(z + need - t, 4) <= 8:
                        yield owners, extras, t


def multiset_rows(key, records):
    """Candidate line-degree multisets with exact plane prices."""
    x, a = key
    for ds, _, opts in sorted(records[key]):
        needed = Counter(r for r in ds for _ in range(r))
        available = Counter(combinations(ds, 2))
        for shapes in combinations_with_replacement(opts, a):
            if Counter(sum(shapes, ())) != needed:
                continue
            pairs = Counter(pair for shape in shapes for pair in combinations(shape, 2))
            if pairs - available:
                continue
            yield (
                ds,
                shapes,
                plane_budget(x, 3, a) - sum(price(sum(s) - 3) for s in shapes),
            )


def line_options(key, entries, owners, common):
    x, a = key
    for ds, shapes, b in entries:
        for j in range(min(x // 3, len(owners)) + 1):
            best = None
            for take in combinations(range(a), j):
                if any(a - (sum(shapes[i]) - 3) < j for i in take):
                    continue
                if Counter(sum((shapes[i] for i in take), ())) - Counter(ds):
                    continue
                costs = sorted(
                    0
                    if 9 in owners and i in take
                    else price(sum(k) - 3) + rest(k, i in take)
                    for i, k in enumerate(shapes)
                )
                require(min(costs) >= 0, ("line charge", costs))
                # A common exceptional line might have no usable line charge.
                bill = sum(costs[: a - common])
                best = bill if best is None else min(bill, best)
            if best is not None:
                usable = sum(2 * r < x - 1 for r in ds)
                max_t = min(len(owners) - j, (x - 3 * j) // 2, usable // 2) * (x % 2)
                yield b + best, j, max_t


def doubles(rows, records):
    keys = {key for _, extras, _ in rows for key in extras}
    shapes = {key: tuple(multiset_rows(key, records)) for key in keys}
    sizes = {key: len(entries) for key, entries in shapes.items()}
    require(sizes == {(6, 2): 2, (6, 3): 1, (7, 5): 2, (8, 7): 3, (9, 9): 8}, sizes)
    print("Candidate line multisets", sorted(sizes.items()))
    smallest = None
    for owners, (a, b), t in rows:
        u, v = owners.count(7), owners.count(9)
        for common in (0, 1):
            left = line_options(a, shapes[a], owners, common)
            right = line_options(b, shapes[b], owners, common)
            for (p, j, r), (q, k, s) in product(left, right):
                for h in range(max(0, t - s), min(t, r) + 1):
                    m = 3 * j + 2 * h
                    n = 3 * k + 2 * (t - h)
                    missed = max(m + n, m + 3 * common, n + 3 * common)
                    z = max(0, 32 - sum(owners) - a[0] - b[0] + missed)
                    value = p + q + F(3 * u + 9 * v + z - t, 4)
                    require(
                        value > 8,
                        ("two exceptions", owners, a, b, t, j, k, h, common, value),
                    )
                    smallest = value if smallest is None else min(value, smallest)
    require(smallest == F(49, 6), "minimum two-exception bill")
    print("Minimum two-exception bill", smallest)


@cache
def paths(owners, degrees, odd, room, opts):
    """Enumerate intersections, up to relabelling identical owners."""
    if not owners:
        if len(degrees) > room:
            return ()
        return ((sum(g(max(3, x)) for x in degrees), (), degrees),)
    owner, *tail = owners
    result = []
    for k in range(4):
        for chosen in sorted(set(combinations(degrees, k))):
            if k == 3 and chosen not in opts:
                continue
            local = meeting(owner, chosen, odd)
            if owner == 9 and 0 < k < 3 and sum(chosen):
                # Disturbance costs strictly over three, before parity credit.
                local = max(local, 3 - (F(1, 4) if odd and k == 2 else 0))
            left = list(degrees)
            for degree in chosen:
                left.remove(degree)
            for sub, path, rem in paths(tuple(tail), tuple(left), odd, room, opts):
                if path and (owner, chosen) > path[0]:
                    continue
                result.append((local + sub, ((owner, chosen),) + path, rem))
    return tuple(result)


def external(key, r, n, s):
    """Test thresholds on exceptional lines and exterior-pair capacities."""
    x, a = key
    require(s <= 5 and s - sum(g(max(3, d)) for d in r) <= 2, ("room", r, n, s))
    require(all(g(d) > 5 for d in range(7, 16)), "degree truncation")
    choices = []
    for local in sorted(set(r)):
        choices.append(
            [
                ds
                for ds in combinations_with_replacement(range(local, 7), r.count(local))
                if sum(g(d) for d in ds) <= s
            ]
        )
    for ops in product(*choices):
        ds = sum(ops, ())
        bill = sum(g(d) for d in ds)
        if bill > s:
            continue
        m = tuple(d - j for d, j in zip(ds, r))
        q = sum(m)
        for threshold in range(1, max(m) + 1):
            inside = [d for d, z in zip(r, m) if z >= threshold]
            outside = [d for d, z in zip(r, m) if z < threshold]
            max_lines = min(
                sum(inside) // 3,
                comb(len(inside), 2) // 3,
                a - max(outside, default=0),
                a - (sum(outside) + 2) // 3,
            )
            bill += sum(inside) - 3 * max_lines
        if bill > s:
            continue
        y = n - x
        require(
            s - bill <= 2 and g(0) > 2 and all(g(d) > 2 for d in range(5, 16)), "rest"
        )
        for other in combinations_with_replacement(range(1, 5), y):
            if bill + sum(g(d) for d in other) > s:
                continue
            t3 = sum(other) - 2 * q
            require(
                t3 < 0 or t3 % 3 or q + t3 > comb(y, 2),
                ("feasible external", key, r, n, s, ds, m, other, bill),
            )


def shared(shape, s):
    """Only one owner can be disturbed. Four sites remain outside."""
    quadratic = sum(comb(d - 1, 2) for d in shape)
    for a, b, c in set(permutations(shape)):
        h0, l0 = a + b - 2, c - 1
        for h in range(h0, 7):
            for lo in range(l0, 7 - h):
                edges = h + lo
                for ph, pl in product(range(3 * h - h0 + 1), range(2 * lo - l0 + 1)):
                    if (
                        4 * lo > 3 * h - h0 + 2 * pl + 2 * l0
                        or 2 * (h - h0) < 2 * h0 - ph
                    ):
                        continue
                    delta = F(2 * h - lo, 3) + ph + pl + quadratic
                    if delta > s:
                        continue
                    for t in range((6 - edges) // 3 + 1):
                        for ds in combinations_with_replacement(range(4), 4):
                            if sum(ds) == 2 * edges + 3 * t:
                                require(
                                    delta + sum(g(d) for d in ds) > s,
                                    ("shared", shape, s, h, lo, ph, pl, t, ds),
                                )


def singles(rows, records):
    contacts = set()
    exterior = set()
    for owners, key in sorted({(o, e[0]) for o, e, _ in rows}):
        x, _ = key
        room = 32 - sum(owners)
        for ds, c, opts in sorted(records[key]):
            s = owners.count(7) - c
            for delta, path, rem in paths(owners, ds, x % 2, room, opts):
                if delta > s:
                    continue
                contact = tuple(chosen for _, chosen in path if sum(chosen))
                if len(rem) == x:
                    exterior.add((key, ds, room, s))
                else:
                    require(set(owners) == {7}, ("contact", owners, key, path))
                    require(
                        all(
                            sum(t) or not t or key in {(6, 0), (6, 2)} for _, t in path
                        ),
                        path,
                    )
                    contacts.add((len(owners), key, contact, s, s - delta))
    want = {
        (3, (8, 7), ((1,),), 2, F(1, 3)),
        (4, (6, 0), (), 0, 0),
        (4, (6, 2), ((1, 1, 2),), 0, F(1, 6)),
        (4, (6, 3), ((1, 2, 2),), F(3, 2), F(3, 4)),
        (4, (7, 5), ((2, 2, 3),), F(5, 2), 0),
    }
    require(contacts == want, contacts)
    for _, _, contact, s, _ in sorted(contacts):
        if contact and len(contact[0]) == 3:
            shared(contact[0], s)
    require(len(exterior) == 15, exterior)
    for key, ds, room, s in sorted(exterior):
        external(key, ds, room, s)
    print(
        "Single-exception contact classes",
        len(contacts),
        "exterior rows",
        len(exterior),
    )
    require(2 + 3 < 4 * 3 - 1 and 3 < 4 * 3, "single low crossing or no crossings")


def pure(rows):
    small = []
    other = []
    for owners, extra, t in rows:
        require(not extra and not t, "pure")
        z = 32 - sum(owners)
        s = owners.count(7)
        if s >= 3:
            other.append((z, s))
        elif z % 10 == 0 or (s == 2 and z >= 6 and (z - 6) % 10 == 0):
            small.append((owners, z, s))
    require(small == [((7, 7, 9, 9), 0, 2)], small)
    require(other == [(11, 3), (2, 3), (4, 4)], other)
    print("No-exception residuals", small, other)
    require(F(5, 3) + 2 > 3 and F(5, 3) * 2 > 3, "lone low edge")
    require(4 * g(1) > 4 and g(0) + g(1) > 4, "four outside")
    for e in (1, 2):
        require(
            2 * e + 3 < 8 - (2 - e) and (3 - e) * g(1) + e * F(5, 3) > 4,
            "four outside crossings",
        )
    degrees = [
        (ds.count(2), ds.count(4))
        for ds in combinations_with_replacement(range(2, 5), 11)
        if sum(ds) % 3 == 0 and sum(g(d) for d in ds) <= 1
    ]
    require(sorted(degrees) == [(0, 0), (1, 1), (3, 0)], degrees)
    for r, m in [(1, 2), (2, 3), (3, 3)]:
        require(3 * m - 2 * r >= 3, "ordinary joins from one Pasch")
    for f, h in product(range(3), repeat=2):
        if not f + h:
            continue
        for r in range(2 * f + h + 1):
            upper_t = 8 - 6 * f - 7 * h + r
            if upper_t < 0:
                continue
            # A (5,0) affects at most two highs. A (5,1) affects at most four.
            # Each has at most 5-2*r affected highs when serving r demands.
            affected = min(2 * f + 4 * h, 5 * (f + h) - 2 * r)
            require(6 - affected > upper_t, ("five-plane", f, h, r))
    for r in range(9):
        require(12 - (6 + r) // 2 > 8 - r, ("transversals", r))


if __name__ == "__main__":
    lower, records = inventory()
    rows = list(coarse(lower))
    sizes = Counter(len(extras) for _, extras, _ in rows)
    require(sizes == {0: 13, 1: 77, 2: 57}, sizes)
    print("Deficit-eight disjoint tuples by exceptional count", sizes)
    doubles([r for r in rows if len(r[1]) == 2], records)
    singles([r for r in rows if len(r[1]) == 1], records)
    pure([r for r in rows if not r[1]])
