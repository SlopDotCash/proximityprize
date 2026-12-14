"""Product census after the simultaneous active and regular cuts at half rate."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: residual_synthesis.py")


from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from math import ceil, lcm
from unittest.mock import patch

if __package__:
    from . import active_products as ap
    from . import (
        adjacent_layers,
        eight_ranges,
        higher_weights,
        isolated_low,
        lighter_factor,
        mixed_quadratic_layers,
        nine_ranges,
        residual_deletions,
        seven_linear,
        seventeen_ranges,
        sixteen_base,
        ten_ranges,
    )
else:
    import active_products as ap
    import adjacent_layers
    import eight_ranges
    import higher_weights
    import isolated_low
    import lighter_factor
    import mixed_quadratic_layers
    import nine_ranges
    import residual_deletions
    import seven_linear
    import seventeen_ranges
    import sixteen_base
    import ten_ranges

ep = ap.ep
K = 2**29
BASE = 6480995765648818804262219516799435850
ALLOW = (129200, 70700)
UPPER = {
    (1, 15): 28,
    (2, 13): 36,
    (2, 15): 28,
    (3, 12): 39,
    (3, 13): 36,
    (3, 14): 32,
    (3, 15): 28,
}
PAIRS = {7: 30, 8: 16, 9: 10, 10: 7, 11: 6}


SHORT = {**{d: 2 for d in range(3, 15)}, 15: 7, 16: 6}


def short_eight():
    """Use all retained partitions in each degree, with no signed exceptions."""
    e = eight_ranges
    e.hp.bands()
    prices = {**e.nw.ROWS, **e.hp.EXTRA}
    numerator, denominator = (e.alpha**2).as_integer_ratio()
    e.nw.polygons.cache_clear()
    try:
        with (
            patch.object(e, "COUNTS", SHORT),
            patch.multiple(
                e.nw,
                SCALE=lcm(*range(1, 18)),
                LO=e.A,
                HI=e.A,
                GAP=0,
                Q=numerator,
                DEN=denominator,
            ),
        ):
            curves = []
            for d in range(3, 17):
                for r in range(3, min(d, 8) + 1):
                    for part in e.nw.parts(d - r):
                        if 1 in Counter(part).values():
                            continue
                        row = prices[r, "".join(map(str, part))]
                        b, _ = e.nw.check_row(r, part, row)
                        curves.append((b, row[2]))
                e.intervals(d, curves)
    finally:
        e.nw.polygons.cache_clear()


def cap(q, w):
    return UPPER.get((q, w), ap.DEGREES[w - 4])


REMAINING = 146759943553630590310599705471681762236
TERMINAL = frozenset(
    (q, w, d)
    for q, lo in ((1, 8), (2, 10), (3, 14))
    for w in range(lo, 16)
    for d in range({8: 21, 9: 24}.get(w, 22), cap(q, w) + 1)
)


def admissible(q, w, d):
    if not (1 <= q <= 3 and 4 * q + 1 <= w <= 15 and w <= 3 * d + q):
        return False
    if d > cap(q, w) or d <= residual_deletions.LOW.get(w, 0):
        return False
    if (q, w) in ((2, 9), (3, 13)):
        return False
    return d >= (6, 12, 16)[q - 1] - (w - 4 * q)


@cache
def paired(w, d):
    return sixteen_base.test(d, w)[3]


@cache
def cost(row):
    q, w, d = row
    ans = ceil(isolated_low.graph(d, w, q) * (K + 4) ** 4)
    if q == 1 and w in PAIRS and d <= PAIRS[w]:
        ans = min(ans, paired(w, max(d, {7: 8, 8: 8, 9: 9, 10: 6, 11: 6}[w])))
    if w == 8 and d in SHORT:
        _, W, v, _, _ = eight_ranges.sp
        ans = min(
            ans,
            ceil(ep.GRAPH * ep.phi(max(d, 9), 8, SHORT[d] * v, SHORT[d] * W)) + d - 3,
        )
    if row == (1, 8, 17):
        ans = min(ans, seventeen_ranges.COST)
    if w <= 7:
        ans = min(ans, seven_linear.terminal(d, w))
    if w == 9 and d <= 23:
        ans = min(ans, nine_ranges.cost(d, q))
    if w == 8 and 18 <= d <= 20:
        ans = min(ans, eight_ranges.cost(d))
    if w == 10 and d <= 21:
        ans = min(ans, ten_ranges.cost(d, q))
    if w >= 11 and d <= 21:
        ans = min(ans, higher_weights.cost(d, w))
    return ans


def census(remaining):
    atoms = [
        (q, w, d)
        for q in range(1, 4)
        for w in range(5, 16)
        for d in range(1, 57)
        if admissible(q, w, d)
    ]
    found = set()
    for size in (1, 2, 3):
        vals = {}
        count = 0
        checked = 0
        for factors in combinations_with_replacement(
            [row for row in atoms if row[1] + 5 * (size - 1) <= 15], size
        ):
            q, w, d = map(sum, zip(*factors))
            if not admissible(q, w, d):
                continue
            checked += 1
            charges = sorted(map(cost, factors))
            if sum(charges) < remaining:
                continue
            assert size < 3
            vals.setdefault((q, w), set()).add(d)
            if size == 1:
                found.add(factors[0])
                continue
            count += 1
            light, heavy = sorted(factors, key=lambda t: t[1])
            assert light[0] == 1 and 5 <= light[1] <= 7 and 3 <= light[2] <= 15, factors
            assert heavy[1] >= 8 and heavy[2] >= 21, factors
        for k, v in vals.items():
            assert v == set(range(min(v), max(v) + 1)), (k, v)
            print("size, q, w, d range", size, k, min(v), max(v))
        total = sum(map(len, vals.values()))
        assert (checked, total) == {1: (605, 268), 2: (4208, 27), 3: (119, 0)}[size]
        print(
            "size, checked, triples before lighter cut, splits removed",
            size,
            checked,
            total,
            count,
        )
    assert found == TERMINAL and len(found) == 268
    print("one factor, cases, population", len(found), remaining, flush=True)


def verify():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert ap.A == 722000000 and ap.D == K - 1 and ap.N == 2 * K
    assert 3 * ap.GAMMA >= ap.D
    for (q, w), d in UPPER.items():
        value = ap.layer(
            ap.W, d + 1, w, q, (3 * (d + 1) + 1, 3), positive=(w - q + 2) // 3
        )
        print("first exclusion", q, w, d + 1, ceil(value), flush=True)
        assert value > ap.GAMMA
    aux = max(
        ceil(ep.GRAPH * ep.phi(max(d, j + 1), j, *ALLOW)) for j, d in ep.DEGREES.items()
    )
    large = max(adjacent_layers.replay().values())
    assert large == mixed_quadratic_layers.MAX_CHARGE
    other = max(
        ceil(ep.GRAPH * ep.phi(max(ap.DEGREES[j - 4], j + 1), j, *ALLOW))
        for j in range(4, 9)
    )
    print(
        "large, other, joint, allowance", large, other, large + other, aux, flush=True
    )
    assert large + other <= aux
    rest = ep.BUDGET + 1 - BASE - aux
    assert rest == REMAINING
    lighter_factor.verify()
    short_eight()
    census(rest)


if __name__ == "__main__":
    verify()
