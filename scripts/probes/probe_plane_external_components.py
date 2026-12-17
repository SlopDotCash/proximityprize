#!/usr/bin/env python3
"""Exact finite checks for the external graph argument on 32 sites.

The geometric argument is in docs/research/proximity-gap/plane-overlap-exclusion.md.
Run probe_plane_overlaps.py for the full deficit-six replay.
"""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb

from probe_affine_line_pencils import (
    C,
    near_shapes,
    plane_budget,
    price,
    profile_rows,
    require,
    upper,
)
from probe_plane_site_debits import ORDINARY


LARGE = {(7, 6): 0, (9, 10): F(3, 4), (11, 16): F(43, 20), (13, 26): F(9, 4)}
EXTRA = {
    (6, 0): 4,
    (6, 1): F(9, 2),
    (6, 2): F(7, 2),
    (6, 3): F(11, 5),
    (7, 4): F(99, 20),
    (7, 5): F(5, 2),
    (8, 7): F(13, 6),
    (9, 9): F(11, 3),
    (10, 12): F(115, 24),
    (12, 20): 5,
}
SMALL_EXTRA = {(6, 3), (7, 5), (8, 7)}


def profiles():
    bounds = {}
    count = longest = 0
    rare = []
    local = set()
    regular = set()
    for x, d, a, w, e, budget in profile_rows():
        count += 1
        if d > 3:
            longest += 1
            require(
                (budget - upper(a, e)) * (32 - d) >= F(32, 5) * (x - d),
                ("long line", x, d, a),
            )
            if (budget - upper(a, e)) * (32 - d) <= 8 * (x - d):
                rare.append((x, d, a, w, e))
            continue
        if (w, a) in {(7, 7), (8, 8), (9, 11), (9, 12)} or (x, a) == (10, 13):
            continue
        if (x, a) == (9, 10):
            e = min(e, 36)
        if (x, a, w) == (10, 12, 10):
            e = min(e, 49)
        if budget - upper(a, e) > 6:
            continue
        shapes = (
            [(0, (), budget, set())] if a < 2 else near_shapes(a, w, e, budget, limit=6)
        )
        for _, ds, gap, opts in shapes:
            k = x, a
            if k in ORDINARY:
                require(gap == ORDINARY[k], ("ordinary", k, gap))
                if a >= 2:
                    require(w == x, ("ordinary coverage", k, ds))
                    regular.add((k, ds, tuple(sorted(opts))))
                continue
            if k in LARGE:
                require(w == x and min(ds) >= 3, ("large", k, ds))
                require(
                    all(7 <= sum(q) - 3 <= 15 for q in opts), ("large line", k, opts)
                )
            else:
                require(
                    all(0 <= sum(q) - 3 <= 15 for q in opts),
                    ("exceptional line", k, opts),
                )
            if k in SMALL_EXTRA:
                local.add((k, ds))
            bounds[k] = min(gap, bounds.get(k, gap))
    require((count, longest) == (218604, 205406), ("counts", count, longest))
    require(rare == [(11, 4, 14, 11, 76), (11, 5, 15, 11, 75)], rare)
    require(
        regular
        == {
            ((5, 2), (1, 1, 1, 1, 2), ((1, 1, 2),)),
            ((6, 4), (2, 2, 2, 2, 2, 2), ((2, 2, 2),)),
            ((7, 6), (2, 2, 2, 3, 3, 3, 3), ((2, 3, 3),)),
            (
                (9, 10),
                (3, 3, 3, 3, 3, 3, 4, 4, 4),
                ((3, 3, 3), (3, 3, 4), (3, 4, 4), (4, 4, 4)),
            ),
        },
        regular,
    )
    require(bounds == {**EXTRA, (11, 16): F(43, 20), (13, 26): F(9, 4)}, bounds)
    require(
        local
        == {
            ((6, 3), (1, 1, 1, 2, 2, 2)),
            ((7, 5), (1, 2, 2, 2, 2, 3, 3)),
            ((7, 5), (2, 2, 2, 2, 2, 2, 3)),
            ((8, 7), (1, 2, 3, 3, 3, 3, 3, 3)),
            ((8, 7), (2, 2, 2, 3, 3, 3, 3, 3)),
        },
        local,
    )
    # The 11/4/14 row covers every site. The 11/5/15 obstruction is geometric.
    emax = max(
        sum(comb(x, 2) for x in a + b)
        for a in combinations_with_replacement(range(1, 4), 4)
        for b in combinations_with_replacement(range(1, 6), 7)
        if sum(a) + sum(b) == 42
    )
    require(emax == 74, ("long profile", emax))
    require(4 * (plane_budget(11, 4, 14) - upper(14, emax)) == F(49, 5), "pencil")
    edges = {e for e in combinations(range(6), 2) if (e[1] - e[0]) % 6 not in (1, 5)}
    matchings = [
        set(m) for m in combinations(sorted(edges), 3) if len(set(sum(m, ()))) == 6
    ]
    partitions = [m for m in combinations(matchings, 3) if set.union(*m) == edges]
    require(
        len(partitions) == 1 and {(0, 3), (1, 5), (2, 4)} in partitions[0], partitions
    )
    print("Profiles:", count, "long:", longest, "long rows at cost <=8:", rare)


def direction_graph():
    # 0..3 high, 4..6 low. Every pair except a low-low pair extends uniquely.
    lines = [{0, 1, 4}, {2, 3, 4}, {0, 2, 5}, {1, 3, 5}, {1, 2, 6}, {0, 3, 6}]
    third = {
        frozenset((a, b)): next(iter(j - {a, b}))
        for j in lines
        for a, b in combinations(j, 2)
    }
    require(len(third) == 18, "seven-plane incidence")
    for t in combinations(range(4), 3):
        require({third[frozenset(k)] for k in combinations(t, 2)} == {4, 5, 6}, t)
    counts = Counter()
    for mask in range(1, 128):
        sites = {i for i in range(7) if mask & (1 << i)}
        highs = sum(i < 4 for i in sites)
        lows = len(sites) - highs
        if any(j <= sites for j in lines) or highs >= 3 or (highs and lows >= 2):
            continue
        counts[highs, lows] += 1
        singles = sum(len(sites & j) == 1 for j in lines)
        require(singles >= 2, ("singletons", sites))
        require(3 * singles >= 2 * len(sites), ("incidence", sites, singles))
        if (highs, lows) == (2, 1):
            colors = sites | {third[frozenset(k)] for k in combinations(sites, 2)}
            require(len(colors) == 6 and len(colors & {4, 5, 6}) == 2, ("K4", sites))
            require(singles == 2, ("K4 defects", sites))
    require(
        counts
        == {
            (1, 0): 4,
            (2, 0): 6,
            (0, 1): 3,
            (0, 2): 3,
            (0, 3): 1,
            (1, 1): 12,
            (2, 1): 12,
        },
        counts,
    )
    # e edges, s ordinary joins, h high flags. All-low components priced per edge.
    for e, s, h in [(1, 2, 0), (1, 3, 1), (3, 5, 2), (6, 4, 4)]:
        bill = F(3 * s, 4) + F(e - h, 12) + F(11 * h, 48)
        require((bill <= 2) == (e == 1 and h == 0), ("direction graph cost", e, s))
        if e == 1 and h == 0:
            require(bill == F(19, 12) and 2 * bill > 2 and bill + F(1, 2) > 2, bill)
    for s, e in [(0, 10), (1, 7), (2, 3), (3, 1)]:
        require(F(11 * e, 48) + F(3 * s, 4) > 2, ("other owner", s, e))
    print("Seven-plane vertex patterns after the two geometric exclusions:", counts)


@cache
def rest(ds, share):
    """Minimize the line remainder, allowing at most one seven-owner."""
    best = C * sum(F(1, d) for d in ds) - 7
    steps = [(0, 0, 1), (1, 1, 1)]
    if share:
        steps.append((1, 2, 2))
    for step in steps:
        for v in set(permutations(step)):
            nxt = tuple(sorted(d + u for d, u in zip(ds, v)))
            if max(nxt) <= 15:
                best = min(best, price(sum(v)) + rest(nxt, share and max(v) < 2))
    return best


def exceptional_prices():
    bills = {}
    for ds, expected in {
        (1, 2, 2): (F(61, 120), F(3, 80)),
        (1, 3, 3): (F(1, 2), F(41, 240)),
        (2, 2, 3): (F(7, 48), F(7, 240)),
        (2, 2, 2): (F(3, 20), F(1, 30)),
    }.items():
        got = tuple(price(sum(ds) - 3) + rest(ds, share) for share in (False, True))
        require(got == expected, ("line DP", ds, got))
        bills[ds] = got
    minima = []
    for x, shapes, limit in [
        (6, [(1, 2, 2)] * 3, 1),
        (7, [(1, 3, 3)] + [(2, 2, 3)] * 4, 1),
        (7, [(2, 2, 3)] * 3 + [(2, 2, 2)] * 2, 5),
    ]:
        b = plane_budget(x, 3, len(shapes)) - sum(price(sum(r) - 3) for r in shapes)
        value = min(
            b + sum(bills[r][s] for r, s in zip(shapes, choices))
            for choices in product((0, 1), repeat=len(shapes))
            if sum(choices) <= limit
        )
        minima.append(value)
    require(minima == [F(781, 240), F(781, 240), F(161, 48)], minima)
    first = plane_budget(8, 3, 7) - price(4) - 2 * price(5) - 4 * price(6)
    second = min(
        plane_budget(8, 3, 7) - sum(n * price(6 - j) for j, n in enumerate(ns))
        for ns in product(range(8), repeat=4)
        if sum(ns) == 7
        and sum(j * n for j, n in enumerate(ns)) == 6
        and sum(comb(j, 2) * n for j, n in enumerate(ns)) <= 3
    )
    require((first, second) == (F(187, 60), F(18, 5)), (first, second))
    print(
        "Exceptional plane and line minima:", [str(x) for x in minima + [first, second]]
    )
    return {(6, 3): minima[0], (7, 5): min(minima[1:]), (8, 7): min(first, second)}


def isolated_profiles(stronger):
    raw = []
    noextra = []
    rechecked = 0
    for u, v, y, w in product(range(5), range(4), range(3), range(3)):
        covered = 7 * u + 9 * v + 11 * y + 13 * w
        if covered > 32:
            continue
        need = 3 * u + 6 * v + 7 * y
        for m in range(3 - y - w):
            for extra in combinations_with_replacement(EXTRA, m):
                xs = sum(x for x, _ in extra)
                base = (
                    F(3 * v, 4)
                    + F(43 * y, 20)
                    + F(9 * w, 4)
                    + sum(EXTRA[e] for e in extra)
                )
                maxt = min(need, (u + v + y) * sum(x % 2 for x, _ in extra))
                for t in range(maxt + 1):
                    rechecked += 1
                    outside = max(0, 32 - covered - xs + 2 * t)
                    bill = base + F(outside + need - t, 4)
                    if bill > 6:
                        continue
                    if not extra:
                        noextra.append((u, v, y, w, outside, 6 - bill))
                        continue
                    raw.append((u, v, y, w, extra, t, outside))
                    require(m == 1 and extra[0] in SMALL_EXTRA, ("rare case", extra))
                    # This justifies allowing only seven-owner lines in the DP.
                    require(
                        v == y == 0 and (w == 0 or outside == 0), ("owners", raw[-1])
                    )
                    if w and extra[0] != (8, 7):
                        # Can the exception and thirteen-plane share a triple?
                        require(
                            base
                            + F(max(0, 32 - covered - xs + 2 * t + 3) + need - t, 4)
                            > 6,
                            ("possible 13 sharing", raw[-1]),
                        )
                    require(bill - EXTRA[extra[0]] + stronger[extra[0]] > 6, raw[-1])
    require(
        len(raw) == 14 and len(noextra) == 10, (len(raw), len(noextra), raw, noextra)
    )
    require(all(left <= 2 for *_, left in noextra), noextra)
    require([row[4] for row in noextra if row[-1] == 2] == [4], noextra)
    require(
        sorted(z for *_, z, _ in noextra) == [0, 2, 3, 4, 5, 6, 9, 11, 12, 18], noextra
    )
    require([row for row in noextra if row[4] == 0] == [(2, 2, 0, 0, 0, 0)], noextra)
    print(
        "Isolated owner tuples:",
        rechecked,
        "at deficit six:",
        len(raw),
        "+",
        len(noextra),
    )
    for row in noextra:
        print("No exception:", row)


def outside_degrees():
    for d in range(16):
        bill = C if not d else C + F(d * (d - 1), 2) - F(7 * d, 3)
        extra = bill - F(1, 4)
        require(extra >= 0 and (extra == 0) == (d == 3), ("site", d))
        if d == 0 or d >= 5:
            require(extra > 2, ("high or uncovered", d))
        if d in (1, 2, 4):
            require(extra == {1: F(5, 3), 2: F(1, 3), 4: F(2, 3)}[d], ("degree", d))
        if d:
            require(bill / d >= (F(11, 48) if d >= 4 else F(1, 12)), ("flag", d))
    require(comb(23, 2) % 3 == 1 and 6 * 4 > 18, "saturated projection")


if __name__ == "__main__":
    profiles()
    direction_graph()
    outside_degrees()
    isolated_profiles(exceptional_prices())
