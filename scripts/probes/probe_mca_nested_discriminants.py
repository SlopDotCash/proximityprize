"""Exact half-rate MCA terminal comparisons at A = 728120000.

Run python3.12 -B scripts/probes/probe_mca_nested_discriminants.py.
Only the height endpoint tests, coefficient recoveries, Newton costs and
regular section prices are certified here. The preceding reduction to
the small-factor table and the geometric inequalities are hypotheses.
"""

from base64 import b64decode
from fractions import Fraction
from functools import cache, lru_cache
from itertools import combinations, groupby, product
from math import ceil, gcd, lcm, sumprod
from typing import NamedTuple
from zlib import decompress

from probe_mca_mixed_graph import packets
from probe_mca_reserved_degree import check
from probe_mca_shared_price_check import I, cone, edge

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

A = 728_120_000
n = 2**30
k = n // 2
D = k - 1
B = 154095187621958656428822154526901524485
HEIGHT = 1499
LIMITS = (35, 33, 32, 29, 27, 23, 19, 12)


# Six-dimensional lattice sums. For fixed normals the clipping decisions
# are linear tests in the bounds. Cache those tests and the signed vertex
# polynomials, never an approximation to a vertex or a chamber boundary.
def ridges(vertices):
    return {v[:i] + v[i + 1 :] for v in vertices for i in range(6)}


@cache
def chambers(normals, split):
    return []


def region(normals, split, rhs):
    regions = chambers(normals, split)
    # Move the latest rejecting test to the front for the next lookup.
    for pos, (tests, data) in enumerate(regions):
        for index, (form, lower) in enumerate(tests):
            if sumprod(form, rhs) < lower:
                tests[0], tests[index] = tests[index], tests[0]
                break
        else:
            regions[0], regions[pos] = regions[pos], regions[0]
            return tests, data

    # Start from coordinate lower bounds and one redundant sum bound.
    vertices = set(combinations(range(7), 6))
    tests = set()
    for h in range(7, len(rhs)):
        if h == split:
            outer = vertices
        keep = set()
        for v in vertices:
            d, coeff = edge(tuple(normals[i] for i in v), normals[h])
            form = [0] * len(rhs)
            form[h] = d
            for i, c in zip(v, coeff):
                form[i] = -c
            # Perturb bound i outward by epsilon^(i+1), preserving lattice
            # points. The first nonzero coefficient decides all ties.
            lower = int(next(c for c in form if c) < 0)
            if sumprod(form, rhs) >= lower:
                keep.add(v)
            else:
                form = [-c for c in form]
                lower = 1 - lower
            common = gcd(*form)
            tests.add((tuple(c // common for c in form), lower))
        vertices = keep | {r + (h,) for r in ridges(keep) & ridges(vertices - keep)}
    if split == len(rhs):
        outer, vertices = vertices, set()
    data = prepare(
        normals, frozenset(outer - vertices), frozenset(vertices - outer), split
    )
    entry = sorted(tests), data
    regions.insert(0, entry)
    return entry


@cache
def prepare(normals, positive, negative, split):
    # This is shared_price_check.val with a common denominator and
    # coefficients of the exponential folded in before Horner evaluation.
    terms = []
    for vertex in positive | negative:
        d, cols, w, sums, den = cone(tuple(normals[i] for i in vertex))
        terms.append(
            (
                vertex,
                d,
                tuple(zip(*cols)),
                w,
                sums,
                den if vertex in positive else -den,
            )
        )
    common = lcm(*(x[-1] for x in terms))
    result = []
    for vertex, d, rows, w, sums, den in terms:
        factor = common // den
        polys = {
            key: tuple(
                factor * a * b for a, b in zip(values, (1, 6, 30, 120, 360, 720, 720))
            )
            for key, values in sums.items()
        }
        # The redundant simplex wall cannot support a final vertex.
        assert 6 not in vertex
        column = vertex.index(split - 1) if split - 1 in vertex else None
        result.append((vertex, d, rows, w, polys, column, {}))
    return common, result


@lru_cache(maxsize=128)
def intervals(space):
    return []


def specialize(tests, data, rhs, split, q):
    """Fix the space. Each chamber cuts out an integer interval in q."""
    # The loose simplex bound and the last base bound have slope 1.
    slope = tuple(int(i in (6, split - 1)) for i in range(len(rhs)))
    lo, hi = 1, None
    for form, lower in tests:
        slack = sumprod(form, rhs) - lower
        step = sumprod(form, slope)
        if step > 0:
            lo = max(lo, q - slack // step)
        if step < 0:
            bound = q + slack // (-step)
            hi = bound if hi is None else min(hi, bound)
    assert lo <= q and (hi is None or q <= hi)

    # One vertex polynomial per residue class of q. Constant vertices
    # contribute just once for every q in this interval.
    denominator, terms = data
    fixed = 0
    moving = []
    for vertex, mod, rows, w, polys, column, cycles in terms:
        b = tuple(rhs[i] - q * slope[i] for i in vertex)
        x = sumprod(w, b)
        key = tuple(sumprod(row, b) % mod for row in rows)
        if column is None:
            a, c, d, e, f, g, h = polys[key]
            fixed += (((((a * x + c) * x + d) * x + e) * x + f) * x + g) * x + h
            continue
        if key not in cycles:
            cycles[key] = tuple(
                polys[tuple((v + i * row[column]) % mod for v, row in zip(key, rows))]
                for i in range(mod)
            )
        cycle = cycles[key]
        moving.append((x, w[column], mod, cycle))
    return lo, hi, denominator, fixed, moving


@cache
def walls(capped, mode):
    # Coordinates i,j,l,s,scalar,mark. A free mark 1..t gives J.
    # For R, count marks 1..q-s and subtract those <= gain. Expand
    # p=min(s,e,F-t-x) separately in the inequalities 3p and 2p+L-l.
    rows = [tuple(-x for x in row) for row in I]
    rows.extend(
        [
            (1, 1, 1, 1, 1, 1),
            (1, 2, 3, 0, 0, 0),
            (0, 0, 1, 0, 0, 0),
            (1, 1, 1, 1, 0, 0),
            (1, 1, 1, 1, 1, 0),
        ]
    )
    if capped:
        rows.append((2, 2, 2, 1, 0, 0))
    if mode <= 0:
        rows.append(I[5] if mode == 0 else (-1, -1, -1, -1, 0, 1))
        return tuple(rows), len(rows)
    rows.append((0, 0, 0, 1, 0, 1))
    split = len(rows)
    rows.extend(
        [
            (0, 0, 0, -3, 0, 1),
            (0, 0, 1, -2, 0, 1),
            (3, 6, 9, 0, 0, 1),
            (2, 4, 7, 0, 0, 1),
            (3, 12, 18, 0, 0, 4),
            (2, 8, 13, 0, 0, 3),
            (0, 2, 4, 0, 0, 1),
            (0, 1, 3, 0, 0, 1),
        ]
    )
    if capped:
        rows.extend([(6, 6, 6, 3, 0, 1), (4, 4, 5, 2, 0, 1)])
    return tuple(rows), split


@cache
def total(space, q=0):
    """Return N for q=0, J for q=-1 and R(q) for positive q."""
    H, V, W, L, F = space
    assert H >= V and min(V, W, L, F) >= 0 and q >= -1
    rhs = (0, 0, 0, 0, 0, -int(q != 0), H + V + max(q, 0) + 1, W, L, V, H)
    if F:
        rhs += (F,)
    rhs += (max(0, q),)
    if q > 0:
        rhs += (0, L, 3 * W, 2 * W + L, 6 * W, 4 * W + L, W + L, W)
        if F:
            rhs += (3 * F, 2 * F + L)
    normals, split = walls(bool(F), (q > 0) - (q < 0))
    assert len(normals) == len(rhs)
    if q <= 0:
        _, (denominator, terms) = region(normals, split, rhs)
        value = 0
        for vertex, mod, rows, w, polys, _, _ in terms:
            b = tuple(rhs[i] for i in vertex)
            x = sumprod(w, b)
            key = tuple(sumprod(row, b) % mod for row in rows)
            a, c, d, e, f, g, h = polys[key]
            value += (((((a * x + c) * x + d) * x + e) * x + f) * x + g) * x + h
    else:
        pieces = intervals(space)
        for lo, hi, denominator, value, moving in pieces:
            if lo <= q and (hi is None or q <= hi):
                break
        else:
            piece = specialize(*region(normals, split, rhs), rhs, split, q)
            pieces.append(piece)
            _, _, denominator, value, moving = piece
        for base, step, mod, cycle in moving:
            x = base + step * q
            a, c, d, e, f, g, h = cycle[q % mod]
            value += (((((a * x + c) * x + d) * x + e) * x + f) * x + g) * x + h
    result, rem = divmod(value, denominator)
    assert rem == 0 and result >= 0
    return result


# The certificate records *choices* only. See PROFILES and CHOICES below.
# Each zero splits a node: triple -> (t,j,lambda) -> degree -> partition.
# At a leaf bits 0..5 select a profile (one-based), bit 6 selects nested
# layers, and bit 7 introduces a two-byte big-endian intercept override.
class Record(NamedTuple):
    w: int
    d: int
    ell: int
    t: int
    j: int
    lam: int
    groups: tuple
    nested: bool
    profile: tuple
    intercept: int


@cache
def partitions(r, j):
    """Every tuple of (multiplicity, group degree) of total weight r."""
    if not j:
        return ((),) if r == 0 else ()
    return tuple(
        sorted(
            prefix + (((j, degree),) if degree else ())
            for degree in range(r // j + 1)
            if degree != 1
            for prefix in partitions(r - j * degree, j - 1)
        )
    )


@cache
def by_degree(room, j):
    # Independent generating function product over m of
    # 1 + X^(2m)/(1-X^m). Compare coefficients and verify uniqueness.
    count = [1] + [0] * room
    for m in range(1, j + 1):
        old = count.copy()
        for weight in range(2 * m, room + 1, m):
            for i in range(weight, room + 1):
                count[i] += old[i - weight]
    groups = []
    for r, num in enumerate(count):
        parts = partitions(r, j)
        assert len(set(parts)) == len(parts) == num
        for part in parts:
            assert all(1 <= m <= j and v >= 2 for m, v in part)
            assert list(dict(part).items()) == list(part) == sorted(part)
            assert sum(m * v for m, v in part) == r
        if num:
            groups.append(parts)
    return tuple(groups)


def records():
    choices = iter(decompress(b64decode(CHOICES)))

    def leaf(code, key, groups=()):
        index = code & 63
        assert 1 <= index <= len(PROFILES)
        nested = bool(code & 64)
        assert not nested or (len(groups) == 1 and groups[0])
        b = 256 * next(choices) + next(choices) if code & 128 else 0
        return Record(*key, groups, nested, PROFILES[index - 1], b)

    for w, limit in enumerate(LIMITS, 3):
        low = (w + 2) // 3
        for d, ell in product(range(low, limit + 1), range(1, w // 3 + 1)):
            if w > 2 * d + ell:
                continue
            code = next(choices)
            if code:
                yield leaf(code, (w, d, ell, 0, 0, 0))
                continue
            for t in range(max(d, 2 * low), d + w + 1):
                for j in range(low, min(d, w) + 1):
                    if (w == 3 and j != 1) or (w == 6 and ell == 1 and j == 2):
                        continue
                    bound = min(d - j, t - 2 * j)
                    for lam in range(bound + 1):
                        key = w, d, ell, t, j, lam
                        blocks = by_degree(bound - lam, j)
                        code = next(choices)
                        if code:
                            yield leaf(code, key, sum(blocks, ()))
                            continue
                        for block in blocks:
                            code = next(choices)
                            if code:
                                yield leaf(code, key, block)
                            else:
                                for part in block:
                                    yield leaf(next(choices), key, (part,))
    assert next(choices, None) is None


# Each string gives the proposed t_j(a) for successive a starting at
# zero. Extend by j. Verify recovery by integer elimination in both bases.
CUTOFFS = {
    3: ("01",),
    4: ("012", "0223", "02334"),
    5: ("012", "0223", "02334", "034445"),
    6: ("012", "0123", "02334", "023445", "0345556"),
    7: ("0123", "02334", "023445", "0345556", "03556667"),
    8: ("0123", "02334", "023445", "0345556", "03556667", "035667778"),
    9: ("0123", "01234", "023445", "0244556", "03456667", "035667778", "0367778889"),
}


@cache
def cutoffs(w, j):
    digits = CUTOFFS[w][j - (w + 2) // 3]
    cap = tuple(map(int, digits)) + (j,) * (w + 1 - len(digits))
    for a, bound in enumerate(cap):
        assert min(a, j) <= bound <= j
        assert check(w, j, a, 0, bound) == check(w, j, a, 1, bound)
    return cap


# Denominators of all clipped valuations divide this common unit.
UNIT = lcm(*range(1, max(LIMITS) + 1))


@cache
def roots(degree):
    """Sorted positive valuations. Unused slots have valuation zero."""
    ans = []
    for pairs in packets(degree):
        fractional = tuple(
            sorted(UNIT * u // (u + v) for u, v in pairs for _ in range(u + v))
        )
        ans.extend(
            fractional + (UNIT,) * i for i in range(degree - len(fractional) + 1)
        )
    return tuple(ans)


@cache
def credit(five, degree, values):
    # alpha = 2D/den. Floor after subtracting the central value.
    if degree >= 14:
        den = 2 * degree
    elif (five and degree == 9) or degree == 10:
        den = 2 * (degree - 1)
    else:
        index = (1, 2, 2, 3, 4, 4, 5, 6, 7, 7, 8, 9)[degree - 2]
        den = max(2 * (degree - 1), 3 * index)
    assert 4 * D * (degree - 1) <= n * den
    # Each root contributes its valuation once per larger or equal
    # root later in the list, twice for ordered pairs.
    pairs, rem = divmod(2 * sum(i * v for i, v in enumerate(reversed(values))), UNIT)
    assert rem == 0
    return degree * D + D * (2 * pairs - degree * (degree - 1)) // den


@cache
def vertices(values):
    """(sum below, count at or above) at whole packet boundaries."""
    result = []
    below = 0
    for i, v in enumerate(values):
        if i == 0 or values[i - 1] != v:
            assert below % UNIT == 0
            result.append((below // UNIT, len(values) - i))
        below += v
    if not values or values[-1] < UNIT:
        assert below % UNIT == 0
        result.append((below // UNIT, 0))
    return result


@cache
def contact(cap, values):
    j = cap[-1]
    return tuple(
        min(c + x + y + cap[min(c + x, j)] for x, y in vertices(values))
        for c in range(j + 1)
    )


@cache
def group_prices(five, cap, part, nested):
    """Minimize credit separately at each contact bound for fixed global data."""
    j = cap[-1]
    best = {}
    for selected in product(*(roots(v) for m, v in part)):
        groups = tuple(zip(part, selected))
        all_roots = tuple(sorted(x for ((m, _), vs) in groups for x in vs * m))
        charge = j * D
        if nested:
            for i in range(1, part[-1][0] + 1):
                layer = [(v, vs) for (m, v), vs in groups if m >= i]
                degree = sum(v for v, _ in layer)
                values = tuple(sorted(x for _, vs in layer for x in vs))
                charge += credit(five, degree, values)
        else:
            charge += sum(m * credit(five, v, vs) for (m, v), vs in groups)
        for c, x in enumerate(contact(cap, all_roots)):
            cost = charge + n * c
            if x not in best or cost < best[x]:
                best[x] = cost
    return tuple(best.items())


@cache
def prices(w, j, groups, nested):
    best = {}
    cap = cutoffs(w, j)
    for part in groups:
        for x, cost in group_prices(w == 5, cap, part, nested):
            if x not in best or cost < best[x]:
                best[x] = cost
    return tuple(best.items())


def ordinary(*points):
    for a, b, c in points:
        assert a >= b >= c >= 0


@cache
def polar(*directions):
    """[v1,...,v5] by inclusion-exclusion in the diagonal quintic."""
    assert len(directions) == 5
    result = 0
    for size in range(1, 6):
        for chosen in combinations(directions, size):
            a, b, c = map(sum, zip(*chosen))
            result += (
                (-1) ** (5 - size)
                * c**3
                * (360 * b * (2 * a - b) - 330 * a * c + 85 * c**2)
            )
    return Fraction(result, 216 * 120)


@cache
def price(w, d, profile):
    _, H, V, W, L, _ = profile
    ordinary((H, V, W))
    assert (H + 1498 * L) * (k + 4) < 2**100
    if w <= 5:
        d = max(6, d)
        a, b, c = (2996, 2 * d - 2, 5) if w == 5 else (1498, d - 1, w - 2)
        x, y, z = H + 1498 * L, V + (d - 1) * L, W + (w - 3) * L
        ordinary((a, b, c), (x, y, z))
        # One fourth of the directional derivative of P4.
        volume = Fraction(
            2 * x * (6 * b - 3 * c) * c * c
            + 12 * y * c * c * (a - b)
            + z * (12 * c * b * (2 * a - b) - 18 * c * c * a + 7 * c**3),
            8,
        )
    else:
        d = max(12, d)
        y = (1499, d, 10)
        g = (1499, d, 11)
        e = (1498, d - 1, 8)
        o = (1498, d - 1, 7)
        i = (1497, d - 2, 4)
        j = (1496, d - 3, 1)
        # Include E-u, E-(E-u)/2 and E-rho/3, clearing denominators.
        ordinary(
            y, g, e, o, i, j, (1497, d - 2, 5), (1499, d, 11), (4493, 3 * d - 4, 20)
        )
        assert 7 * HEIGHT < k and (k + 4) * (HEIGHT - 1) > n - A

        def mixed(*triple):
            return polar((H, V, W), y, *triple)

        volume = (
            mixed(e, e, e)
            + mixed(o, e, e)
            + mixed(o, i, e) / 2
            + mixed(o, i, g) / 4
            + mixed(o, i, j) / 6
        )
    cost = ceil((k + 4) ** 3 * volume) + 2 * (2 * k - 1) * 1499 * d
    assert 0 < 48 * cost < w * B
    return cost


@cache
def endpoints(w, d, ell, t, profile):
    _, H, V, W, L, F = profile
    assert L > ell and (F > t if F else t == 0)
    P = profile[1:]
    N, J = total(P), total(P, -1)
    result = []
    for h in (HEIGHT, d):
        C = H - h, V - d, W - w, L - ell, F - t
        K, T = total(C), total(C, -1)
        M = N - K
        assert M > 0
        if h == HEIGHT:
            theta = K // M
        assert 0 < theta * M <= K
        result.append((C, K, M, D * (J - T), theta))
    return result


def comparisons(row):
    """Yield (surplus, normalizer) for every local order at both heights."""
    w, d, ell, t, j, lam, groups, nested, profile, override = row
    m, *_ = profile
    P = profile[1:]
    if j:
        options = prices(w, j, groups, nested)
        offset = (735 * (d - lam) + 500) // 1000
    else:
        assert not (t or groups or nested or override or P[-1])
    for C, K, M, debit, theta in endpoints(w, d, ell, t if P[-1] else 0, profile):
        if not j:
            z = max(4, d)
            b = m + (theta * (735 * z + 450) + 500) // 1000
            base = M * (b * A - theta * (A - D)) + (K - theta * M) * z * D - debit
            for g in range(d + w + 1):
                q = b - theta * g
                assert q > g and b > theta
                yield base - n * (total(P, q) - total(C, q - g)), M * (b - theta)
            continue

        b = override or m + (737 * theta * lam + 500) // 1000
        base = M * b * A + (K - theta * M) * D * lam - debit
        for a in range(lam + 1):
            q = b - theta * a
            v = q - a - offset
            assert 0 < v <= q
            inner = total(C, v)
            sigma = total(C, v + 1) - inner
            assert 0 < sigma < K
            local = min(K * cost - n * sigma * x for x, cost in options)
            yield base - n * (total(P, q) - inner - offset * sigma) + local, M * b


def controls():
    # Compare the lattice sum directly against every small jet monomial.
    for F in (0, 9):
        H, V, W, L = 15, 8, 7, 2
        P = H, V, W, L, F
        values = [0] * 10
        for s, i, j, ell in product(
            range(V + 1), range(W + 1), range(W // 2 + 1), range(L + 1)
        ):
            x = i + j + ell
            t = s + x
            e = W - i - 2 * j - 3 * ell
            if e < 0 or t > V or (F and t + x > F):
                continue
            a = L - ell
            p = min(s, e, F - t - x) if F else min(s, e)
            gain = min(
                3 * p,
                2 * p + a,
                (6 * e + 3 * i) // 4,
                (4 * e + 2 * i + a) // 3,
                e + i + a,
                e + i + j,
            )
            values[0] += H + 1 - t
            values[-1] += t * (H + 1 - t)
            for q in range(1, 9):
                values[q] += (H + 1 - t) * max(q - s - gain, 0)
        for q in range(-1, 9):
            assert values[q] == total(P, q)

    # Change only the global grouping. Taking the better credit at each
    # site separately would be invalid.
    row = Record(
        4,
        13,
        1,
        15,
        2,
        1,
        (((1, 2), (2, 4)),),
        False,
        (6000, 220000000, 8139, 4200, 1140, 10440),
        6157,
    )
    assert [
        min(x // y for x, y in comparisons(row._replace(nested=b)))
        for b in (False, True)
    ] == [-299565, 123850]


def main():
    controls()
    print("w  triples  records  partitions  tests  nested  min_margin  max_price_ppm")
    triples = records_checked = partitions_checked = comparisons_checked = nested = 0
    for w, batch in groupby(records(), key=lambda row: row.w):
        shapes = set()
        count = parts = tests = layers = largest = 0
        least = None
        for row in batch:
            shapes.add((row.d, row.ell))
            largest = max(largest, price(w, row.d, row.profile))
            count += 1
            parts += len(row.groups)
            layers += int(row.nested)
            for surplus, scale in comparisons(row):
                assert surplus > 0 and scale > 0, (row, surplus, scale)
                tests += 1
                margin = surplus // scale
                if least is None or margin < least:
                    least = margin
        ppm = (48 * largest * 10**6 + w * B - 1) // (w * B)
        print(w, len(shapes), count, parts, tests, layers, least, ppm, flush=True)
        triples += len(shapes)
        records_checked += count
        partitions_checked += parts
        comparisons_checked += tests
        nested += layers
        total.cache_clear()
        intervals.cache_clear()
    assert cutoffs.cache_info().currsize == sum(map(len, CUTOFFS.values()))
    assert (
        triples,
        records_checked,
        partitions_checked,
        comparisons_checked,
        nested,
    ) == (319, 45468, 393903, 474380, 62)
    print(f"A={A} passed {comparisons_checked} comparisons across {triples} triples")


# (m,H,V,W,L,F), with F=0 denoting an omitted facet. The compressed
# byte stream contains no ranks, prices, test outcomes or case ranges.

PROFILES = (
    (3300, 9500000, 4476, 1980, 528, 0),
    (3300, 8400000, 4476, 2145, 561, 5610),
    (3300, 6300000, 4476, 2145, 561, 5610),
    (3300, 11083333, 4476, 2145, 561, 5610),
    (3300, 7350000, 4476, 2145, 561, 5610),
    (4100, 12666666, 5562, 2665, 697, 6970),
    (3300, 9500000, 4476, 2145, 561, 5610),
    (5000, 42000000, 6782, 3250, 850, 8500),
    (6000, 220000000, 8139, 4200, 1140, 10440),
    (3300, 12666666, 4476, 2145, 561, 5610),
    (2600, 4666666, 3527, 1690, 442, 4420),
    (3300, 9450000, 4476, 2145, 561, 5610),
    (3300, 14250000, 4476, 2145, 561, 5610),
    (6000, 300000000, 8139, 3900, 1020, 10200),
    (3300, 9500000, 4476, 1914, 561, 5742),
    (5000, 42000000, 6782, 3500, 950, 8700),
    (4100, 14250000, 5562, 2050, 574, 0),
    (3300, 6300000, 4476, 2310, 627, 5742),
    (4100, 15833333, 5562, 2050, 574, 0),
    (6000, 300000000, 8139, 4380, 1140, 0),
    (3300, 6300000, 4476, 2079, 594, 5792),
    (6000, 220000000, 8139, 4380, 1140, 0),
    (2600, 4666666, 3527, 1638, 468, 4563),
    (5000, 42000000, 6782, 3650, 950, 0),
    (2600, 4000000, 3527, 1898, 494, 0),
    (3300, 7350000, 4476, 2079, 594, 5792),
    (4100, 12666666, 5562, 2050, 574, 0),
    (5000, 42000000, 6782, 3150, 900, 8775),
    (2600, 2900000, 3527, 1898, 494, 0),
    (3300, 9450000, 4476, 1848, 495, 0),
    (6000, 220000000, 8139, 3900, 1020, 10200),
    (2600, 4666666, 3527, 1898, 494, 0),
    (3300, 8400000, 4476, 2079, 594, 5792),
    (3000, 5700000, 4070, 2160, 540, 4980),
    (2600, 3383333, 3527, 1898, 494, 0),
    (2600, 5333333, 3527, 1612, 442, 0),
    (6000, 220000000, 8139, 4440, 1230, 10560),
    (5000, 26000000, 6782, 3650, 950, 0),
    (3300, 9500000, 4476, 2079, 594, 5792),
    (2600, 4666666, 3527, 1768, 468, 0),
    (4100, 14250000, 5562, 2296, 615, 0),
    (3300, 11083333, 4476, 1518, 396, 0),
    (2600, 5333333, 3527, 1768, 468, 0),
    (3300, 14250000, 4476, 1848, 495, 0),
    (6000, 300000000, 8139, 4620, 1200, 0),
    (4700, 42000000, 6376, 3384, 981, 0),
    (3000, 5700000, 4070, 2160, 626, 4980),
    (3000, 5700000, 4070, 2070, 600, 5100),
    (3300, 6300000, 4476, 2244, 512, 5643),
    (3300, 7350000, 4476, 2046, 512, 5577),
)
CHOICES = """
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
WoO2bt18Aa95rfG3NolWnLH9P3HPskc=
"""

if __name__ == "__main__":
    main()
