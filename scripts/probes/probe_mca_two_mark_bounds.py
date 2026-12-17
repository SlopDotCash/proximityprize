"""Terminal determinant checks at A = 727,890,000, Python 3.12.

Run python3.12 -B scripts/probes/probe_mca_two_mark_bounds.py. This verifies
the finite inequalities of mca-two-mark-bounds.md, given the geometric
estimates and the factor bounds of mca-polar-orders.md. It generates the
case tree from the bounds. Only test choices are encoded at the end.
"""

from ast import literal_eval
from base64 import b64decode
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import groupby, product
from math import ceil
from struct import iter_unpack
from zlib import decompress

from probe_mca_nested_discriminants import (
    UNIT,
    by_degree,
    check,
    contact,
    controls,
    credit,
    ordinary,
    polar,
    roots,
    total,
)
from probe_mca_polar_orders import DEGREES, HEIGHTS, A, B, D
from probe_mca_polar_orders import K as k
from probe_mca_polar_orders import N as n

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

HEIGHT = max(HEIGHTS)
MEAN = (5, 16, 1, 19, 3, 1, ((3, 4),))
# Rows are indexed starting at j=ceil(w/3). Entries indexed by a.
CUTOFFS = {
    3: ("0111",),
    4: ("01222", "02233", "02334"),
    5: ("012222", "022333", "023344", "034445"),
    6: ("0122222", "0123333", "0233444", "0234455", "0345556"),
    7: ("01233333", "02334444", "02344555", "03455566", "03556667"),
    8: ("012333333", "023344444", "023445555", "034555666", "035566677", "035667778"),
    9: (
        "0123333333",
        "0123444444",
        "0234455555",
        "0244556666",
        "0345666777",
        "0356677788",
        "0367778889",
    ),
}


def records():
    """Zero splits a node. Every other code selects a test at that node."""
    profiles = literal_eval(decompress(b64decode(PROFILES)).decode("ascii"))
    leaves = literal_eval(decompress(b64decode(LEAVES)).decode("ascii"))
    choices = (i for (i,) in iter_unpack(">H", decompress(b64decode(CHOICES))))

    def leaf(i, key, groups=()):
        assert 1 <= i <= len(leaves)
        prof, b, nest, weights, eta = leaves[i - 1]
        assert 0 <= prof < len(profiles) and b >= 0 and nest in (0, 1)
        assert not nest or all(groups)
        assert not weights or len(groups) == 1
        assert weights != "mean" or key + (groups[0],) == MEAN
        assert not eta or isinstance(weights, tuple)
        return (*key, groups, profiles[prof], b, nest, weights, eta)

    for w, limit in enumerate(DEGREES, 3):
        low = (w + 2) // 3
        for d, ell in product(range(low, limit + 1), range(1, w // 3 + 1)):
            if 2 * d + ell < w:
                continue
            triple = w, d, ell
            if code := next(choices):
                yield leaf(code, triple + (0, 0, 0))
                continue
            for t in range(max(d, 2 * low), d + w + 1):
                if code := next(choices):
                    yield leaf(code, triple + (t, 0, 0))
                    continue
                for j in range(low, min(d, w) + 1):
                    if 2 * j + ell < w or (3 * ell == w and j != ell):
                        continue
                    room = min(t - 2 * j, d - j)
                    for lam in range(room + 1):
                        key = triple + (t, j, lam)
                        blocks = by_degree(room - lam, j)
                        if code := next(choices):
                            yield leaf(code, key, sum(blocks, ()))
                            continue
                        for block in blocks:
                            if code := next(choices):
                                yield leaf(code, key, block)
                            else:
                                for part in block:
                                    yield leaf(next(choices), key, (part,))
    assert next(choices, None) is None


@cache
def recovered(w, j):
    cap = tuple(map(int, CUTOFFS[w][j - (w + 2) // 3]))
    assert len(cap) == w + 1
    for a, v in enumerate(cap):
        assert min(a, j) <= v <= j
        assert check(w, j, a, 0, v) == check(w, j, a, 1, v)
    return cap


@cache
def layer(w, v, values, weight):
    if weight is None:
        return credit(w == 5, v, values)
    if weight == "mean":
        assert v == 4
        loc, rem = divmod(sum(values), UNIT) if len(values) == 4 else (0, 0)
        assert rem == 0
        mean = 4 * D + D * (loc - 2) // 2
        return (4 * credit(True, v, values) + mean) // 5
    assert isinstance(weight, int) and 0 <= 2 * D * weight * (v - 1) <= n * 10**6
    pairs, rem = divmod(2 * sum(i * x for i, x in enumerate(reversed(values))), UNIT)
    assert rem == 0
    return v * D + D * weight * (pairs - v * (v - 1) // 2) // 10**6


@cache
def prices(w, j, part, nest, weights):
    """Least grid credit per contact. Include all root packets and content c<=j."""
    cap = recovered(w, j)
    if nest:
        blocks = tuple(
            tuple(i for i, (m, _) in enumerate(part) if m >= a)
            for a in range(1, part[-1][0] + 1)
        )
    else:
        blocks = tuple((i,) for i, (m, _) in enumerate(part) for _ in range(m))
    if weights in (None, "mean"):
        weights = (weights,) * len(blocks)
    assert len(blocks) == len(weights)
    best = {}
    for sel in product(*(roots(v) for _, v in part)):
        charge = j * D
        for block, weight in zip(blocks, weights, strict=True):
            v = sum(part[i][1] for i in block)
            vs = tuple(sorted(x for i in block for x in sel[i]))
            charge += layer(w, v, vs, weight)
        values = tuple(
            sorted(x for (m, _), xs in zip(part, sel, strict=True) for x in xs * m)
        )
        for c, x in enumerate(contact(cap, values)):
            cost = charge + n * c
            best[x] = min(best.get(x, cost), cost)
    return tuple(best.items())


@cache
def options(w, j, groups, nest, weights):
    assert groups
    cost = {}
    for part in groups:
        for x, p in prices(w, j, part, nest, weights):
            cost[x] = min(p, cost.get(x, p))
    assert cost
    return tuple(cost.items())


@cache
def price(w, d, ell, profile):
    """Upper bounds for the section and locator exception. Use full height."""
    _, H, V, W, L, _ = profile
    ordinary((H, V, W))
    assert (H + (HEIGHT - 1) * L) * (k + 4) < 2**100
    assert 7 * HEIGHT < k and (k + 4) * (HEIGHT - 1) > n - A
    h = HEIGHT

    def charge(volume):
        return ceil((k + 4) ** 3 * volume) + 2 * (2 * k - 1) * h * max(16, d)

    if w <= 5:
        b0 = max(d, 6)
        a, b, c = (2 * h - 2, 2 * b0 - 2, 5) if w == 5 else (h - 1, b0 - 1, w - 2)
        x, y, z = H + (h - 1) * L, V + (b0 - 1) * L, W + (w - 3) * L
        ordinary((a, b, c), (x, y, z))
        volume = Fraction(
            2 * x * (6 * b - 3 * c) * c * c
            + 12 * y * c * c * (a - b)
            + z * (12 * c * b * (2 * a - b) - 18 * c * c * a + 7 * c**3),
            8,
        )
    else:
        c = max(w, 10)
        b = max(c + 2, d)
        y = h, b, c
        g = h, b, c + 1
        e = h - 1, b - 1, c - 2
        o = h - 1, b - 1, c - 3
        i = h - 2, b - 2, c - 6
        r = h - 3, b - 3, c - 9
        ordinary(
            y, g, e, o, i, r, (h - 2, b - 2, c - 5), (3 * h - 4, 3 * b - 4, 3 * c - 10)
        )

        def mixed(*rest):
            return polar((H, V, W), y, *rest)

        volume = (
            mixed(e, e, e)
            + mixed(o, e, e)
            + mixed(o, i, e) / 2
            + mixed(o, i, g) / 4
            + mixed(o, i, r) / 6
        )
    cost = charge(volume)
    if 0 < 45 * cost < w * B:
        return cost, 0
    assert w >= 5 and ell in (1, 2)
    b = max(w + 2, d)
    y = h, b, w
    e = h - 1, b - 1, w - 2
    o = h - 1, b - 1, w - 3
    ordinary(y, e, o, (h, b, w + 1))
    assert all(5 * x >= z for x, z in zip(e, (h, b, w + 1), strict=True))
    volume = polar((H, V, W), y, e, e, e)
    if ell == 2:
        volume += polar((H, V, W), y, o, e, e)
    cost = charge(volume)
    assert 0 < 45 * cost < w * B
    return cost, ell


@cache
def endpoints(w, d, ell, t, profile):
    m, H, V, W, L, F = profile
    assert m > 0 and L > ell and (F > t if F else t == 0)
    outer = profile[1:]
    N, J = total(outer), total(outer, -1)
    out = []
    for h in (HEIGHT, d):
        inner = H - h, V - d, W - w, L - ell, F - t
        assert inner[0] >= inner[1] >= inner[2] > inner[3] > 0
        K = total(inner)
        M = N - K
        assert M > 0
        if h == HEIGHT:
            u = K // M
        assert 0 < M * u <= K
        out.append((inner, K, M, D * (J - total(inner, -1)), u))
    return tuple(out)


def tests(row):
    w, d, ell, t, j, lam, groups, profile, override, nest, weights, eta = row
    m, *_ = profile
    outer = profile[1:]
    if j:
        points = options(w, j, groups, nest, weights)
        shift = (735 * (d - lam) + 500) // 1000
    else:
        assert not (lam or groups or override or nest or weights or eta)
    for inner, K, M, debit, u in endpoints(w, d, ell, t if profile[-1] else 0, profile):
        if not j:
            z = max(4, d)
            b = m + (u * (735 * z + 450) + 500) // 1000
            base = M * (b * A - u * (A - D)) + (K - u * M) * z * D - debit
            for g in range(d + w + 1):
                q = b - u * g
                assert q > g and b > u
                yield (base - n * (total(outer, q) - total(inner, q - g))) // (
                    M * (b - u)
                )
            continue
        assert 0 <= eta <= u
        b = override or m + (737 * u * lam + 500) // 1000
        assert b > eta
        base = M * (b * A - eta * (A - D)) + (K - u * M) * D * lam - debit
        for a in range(lam + 1):
            if weights is None:
                assert eta == 0
                q = b - u * a
                v = q - a - shift
                assert 0 < v <= q
                val = total(inner, v)
                sigma = total(inner, v + 1) - val
                assert 0 < sigma < K
                pay = min(K * y - n * sigma * x for x, y in points)
                yield (base - n * (total(outer, q) - val - shift * sigma) + pay) // (
                    M * b
                )
            else:
                # Each content step above j costs n and adds one to x.
                # Allowing that extension even below j can only lower the bill.
                for g in range(d + w + 1):
                    y = min(cost + n * max(0, g - a - x) for x, cost in points)
                    q = b - (u - eta) * a - eta * g
                    assert q > g
                    gain = (
                        base
                        + (K - M * eta) * y
                        - n * (total(outer, q) - total(inner, q - g))
                    )
                    yield gain // (M * (b - eta))


def main():
    controls()
    counts = Counter()
    print("index triples records partitions tests minimum price_ppb")
    for w, chunk in groupby(records(), lambda row: row[0]):
        triples = rows = parts = checks = 0
        minimum = None
        high = 0
        for tri, block in groupby(chunk, lambda row: row[:3]):
            triples += 1
            for row in block:
                *_, groups, profile, _, nest, weights, eta = row
                cost, short = price(*tri, profile)
                high = max(high, ceil(Fraction(45 * 10**9 * cost, w * B)))
                counts["graph" + str(short)] += 1
                counts["hybrid"] += int(eta > 0)
                counts["mean"] += int(weights == "mean")
                counts["custom"] += int(isinstance(weights, tuple))
                counts["nested"] += nest
                values = list(tests(row))
                if weights == "mean":
                    # Hold the section, intercept and exact inner rank fixed.
                    # The old quartic test used three copies of the discriminant.
                    before = row[:-2] + ((None,) * 3, 0)
                    assert min(tests(before)) == -398477 and min(values) == 632602
                assert values and min(values) > 0, (row, min(values, default=None))
                rows += 1
                parts += len(groups)
                checks += len(values)
                minimum = min(values) if minimum is None else min(minimum, min(values))
            total.cache_clear()
        print(w, triples, rows, parts, checks, minimum, high, flush=True)
        counts.update(triples=triples, rows=rows, parts=parts, tests=checks)
    print(dict(counts))
    assert (counts["triples"], counts["rows"], counts["mean"], counts["hybrid"]) == (
        627,
        63990,
        1,
        12,
    )


# Compressed ASCII lists of profiles (m,H,V,W,L,F) and leaves
# (profile index, intercept, nesting flag, weights, eta), followed by
# the big-endian 16-bit preorder codes. All bounds are checked above.
PROFILES = (
    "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"
)
LEAVES = (
    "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"
)
CHOICES = (
    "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"
)

if __name__ == "__main__":
    main()
