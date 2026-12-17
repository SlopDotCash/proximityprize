"""Exact half-rate MCA replay at 728,120,000 agreements (Python 3.10+, stdlib).

Run python3 probe_mca_clipped_rank.py. The inputs are the two interpolation
shapes, seven inverse-rank rows and fourteen lower corners below. Recompute
the moments, mixed intersections, exceptional charges and quotient counts.
The printed rank sums and price ceilings are upper bounds.

For scalar and jet exponents (c,s,i,j,l), write x=i+j+l, t=s+x and
I=i+2j+3l. The linear grades are c+t, t, I, t+x, j+2l and 2j+3l.
Only the full index-86 rank row needs all six graph grades.

This checks arithmetic conditional on the mixed pivots, rank filtration,
intersection and graph arguments. It stops at the compact regular product.
It does not bound the remaining regular assignments or prove MCA safety.
"""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, pairwise
from math import ceil, isqrt, prod
from typing import NamedTuple

N = 2**30
K = N // 2
D = K - 1
A = 728_120_000
GAMMA = A - D
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
B = P // 2**128
THETA = Q(N * K, A)
C1 = 2 * THETA + 1
C2 = 3 * THETA**2 + C1
H = 7635
GLOBAL = Q(926, 1000)
RESERVE = Q(1, 500)


class Shape(NamedTuple):
    """Order and caps on t, index, l, j+2l, j+l, 2j+3l, t+2 ceil(x/2)."""

    m: int
    v: int
    w: int
    last: int
    double: int
    pair: int
    high: int
    rounded: int

    def grades(self, h):
        """Linear caps for the intersection estimates after interpolation."""
        return h, self.v, self.w, self.rounded, self.double, self.high


PRIMARY = Shape(150, 203, 86, 24, 47, 39, 79, 256)
AUX = Shape(1000, 1356, 574, 157, 315, 259, 528, 1704)


def pairs(w, last, double, pair, high):
    """Yield (j, l, maximum i) surviving the five upper jet constraints."""
    for ell in range(last + 1):
        top = min(
            (w - 3 * ell) // 2, double - 2 * ell, pair - ell, (high - 3 * ell) // 2
        )
        for j in range(top + 1):
            yield j, ell, w - 2 * j - 3 * ell


def gain_prefixes(shape):
    """For each slack, prefix sums over y of counts and t moments.

    For y=x+q, the valid t interval starts at y and ends at the least
    of V, F-2 ceil(y/2) and y+slack. Thus two lookups sum a whole i range.
    """
    m, v, w, *_, cap = shape
    limits = [min(v - y, cap - 2 * y - y % 2) for y in range(w + 1)]
    assert min(limits) >= 0
    table = []
    for slack in range(m + 1):
        counts, sums = [0], [0]
        for y, limit in enumerate(limits):
            size = min(limit, slack) + 1
            counts.append(counts[-1] + size)
            sums.append(sums[-1] + size * (2 * y + size - 1) // 2)
        table.append((counts, sums))
    return table


@cache
def moments(shape):
    """Compute sums of 1, t, local rank, t² and t times local rank.

    Start with (m-s)_+ at each column, s=t-x. Subtract one per attained
    gain level r <= m-s. Inverting the mixed pivot minimum gives the least
    q below. All remaining constraints get weaker as q decreases. They
    require r <= w'+min(j,f), i+q <= w'-max(0,r-w'), and the t interval
    in gain_prefixes with slack m-r-q. Here w'=W-2j-3l.
    """
    m, v, w, last, double, pair, high, cap = shape
    table = gain_prefixes(shape)
    diff = [0] * (w + 2)
    rank = weighted = 0
    for j, ell, width in pairs(w, last, double, pair, high):
        start = j + ell
        diff[start] += 1
        diff[start + width + 1] -= 1
        f, a, b, d = (
            last - ell,
            double - j - 2 * ell,
            pair - start,
            high - 2 * j - 3 * ell,
        )
        extra = min(
            2 * a,
            a + f,
            j + a,
            2 * b,
            b + f,
            2 * (d // 2),
            d // 2 + f,
            2 * (d + j) // 3,
            (d + j + f) // 2,
        )
        for r in range(1, width + min(j, f) + 1):
            q = max((r + 2) // 3, (r - f + 1) // 2, r - extra)
            left = start + q
            stop = start + width + 1 - max(0, r - width)
            if left >= stop or r + q > m:
                break
            sizes, sums = table[m - r - q]
            rank -= sizes[stop] - sizes[left]
            weighted -= sums[stop] - sums[left]

    # At fixed x every triple contributes the same initial t interval.
    triples = count = first = second = 0
    for x in range(w + 1):
        triples += diff[x]
        for t in range(x, min(v, cap - x - x % 2) + 1):
            loss = triples * max(0, m + x - t)
            count += triples
            first += triples * t
            second += triples * t * t
            rank += loss
            weighted += loss * t
    return count, first, rank, second, weighted


def system(shape, h):
    """Restore the h+1-t scalar choices and return population and net."""
    count, first, rank, second, weighted = moments(shape)
    assert h >= shape.v and D * shape.v < shape.m * A < P
    population = (h + 1) * count - first
    net = (
        shape.m * A * population
        - D * ((h + 1) * first - second)
        - N * ((h + 1) * rank - weighted)
    )
    return population, net


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def add(a, b, scale=1):
    return tuple(x + scale * y for x, y in zip(a, b, strict=True))


def volume4(y):
    """Normalized ordinary four-volume, including the scalar coordinate."""
    h, v, w = y
    assert h >= v >= w >= 0
    return 3 * w * w * (2 * h * v - v * v - h * w) + Q(7 * w**4, 8)


def volume5(y):
    """Normalized ordinary five-volume in the same chamber."""
    h, v, w = y
    assert h >= v >= w >= 0
    return Q(360 * (2 * h * v - v * v) * w**3 - 330 * h * w**4 + 85 * w**5, 216)


# Outward normals for nonnegative exponents and the linear grades.
NORMALS = tuple(tuple(-int(i == j) for j in range(5)) for i in range(5)) + (
    (1, 1, 1, 1, 1),
    (0, 1, 1, 1, 1),
    (0, 0, 1, 2, 3),
    (0, 1, 2, 2, 2),
    (0, 0, 0, 1, 2),
    (0, 0, 0, 2, 3),
)


@cache
def determinant(matrix):
    if not matrix:
        return 1
    return sum(
        (-1) ** j * a * determinant(tuple(r[:j] + r[j + 1 :] for r in matrix[1:]))
        for j, a in enumerate(matrix[0])
        if a
    )


@cache
def cones(size):
    """Enumerate simple vertices once for each of the two primary fans.

    For active matrix M, use columns of |det M| M^-1. A generic linear
    functional on those columns gives the vertex formula for 5! volume.
    The common determinant scaling cancels in the fifth power quotient.
    """
    normals = NORMALS[: 5 + size]
    rhs = (0,) * 5 + PRIMARY.grades(H)[:size]
    direction = (1, 7, 49, 343, 2401)
    result = []
    for active in combinations(range(len(rhs)), 5):
        matrix = tuple(normals[i] for i in active)
        det = determinant(matrix)
        if not det:
            continue
        columns = []
        for i in range(5):
            minor = matrix[:i] + matrix[i + 1 :]
            columns.append(
                tuple(
                    (-1) ** (i + j)
                    * (1 if det > 0 else -1)
                    * determinant(tuple(r[:j] + r[j + 1 :] for r in minor))
                    for j in range(5)
                )
            )
        # Linear maps from grade caps to scaled vertex coordinates.
        mapping = [
            columns[active.index(i)] if i in active else (0,) * 5
            for i in range(5, len(rhs))
        ]
        point = tuple(dot(row, rhs[5:]) for row in zip(*mapping))
        slack = [
            abs(det) * rhs[i] - dot(normal, point)
            for i, normal in enumerate(normals)
            if i not in active
        ]
        if min(slack) < 0:
            continue
        assert min(slack) > 0
        form = tuple(dot(direction, col) for col in mapping)
        divisor = abs(det) * prod(dot(direction, col) for col in columns)
        assert divisor
        result.append((mapping, abs(det), form, divisor))
    assert len(result) == {3: 16, 6: 38}[size]
    return result


@cache
def chamber(caps):
    """Check every old vertex remains feasible, allowing coincident vertices."""
    rhs = (0,) * 5 + caps
    for mapping, den, _, _ in cones(len(caps)):
        point = tuple(dot(row, caps) for row in zip(*mapping))
        assert all(
            dot(n, point) <= den * b
            for n, b in zip(NORMALS[: len(rhs)], rhs, strict=True)
        )


@cache
def row(*vectors):
    """Polarize 5! volume, leaving one unrestricted linear slot.

    A vertex contributes form(caps)^5/divisor. In its polarization each
    slot uses the same form. Only the other four slots must be nef.
    """
    assert len(vectors) == 4
    for v in vectors:
        chamber(v)
    result = (Q(0),) * len(vectors[0])
    for _, _, form, divisor in cones(len(result)):
        result = add(result, form, Q(prod(dot(form, v) for v in vectors), divisor))
    assert min(result) > 0
    return result


@cache
def graph(base):
    """Five terms of the projected cubic W with all residual directions checked."""
    size = len(base)
    jet = (1, 1, 3, 2, 2, 3)[:size]
    rho = (1, 1, 4, 3, 3, 5)[:size]
    outer = add(base, jet, -1)
    g = add(outer, rho)
    e = add(g, jet, -1)
    last = add(e, jet, -1)
    inner = add(e, rho, -1)
    assert base[2] >= 10 and 7 * base[0] < K
    for v in (
        base,
        g,
        e,
        last,
        outer,
        inner,
        add(last, rho, -1),
        add(e, rho, Q(-1, 3)),
        add(e, last, Q(-1, 2)),
    ):
        chamber(v)
    return (
        (Q(1), (e, e, e)),
        (Q(1), (outer, e, e)),
        (Q(1, 2), (outer, inner, e)),
        (Q(1, 4), (outer, inner, g)),
        (Q(1, 6), (outer, inner, add(last, rho, -1))),
    )


def price(caps, height, degree, index):
    """Cheaper of the graph cubic and the ordinary shifted Segre bound."""
    y = height, degree, max(index, 10)
    shifted = height, degree, index + 2
    cubic = sum(c * dot(caps, row(y, *xs)) for c, xs in graph(y))
    ordinary = dot(caps, row(*(shifted,) * 4))
    return min((K + 4) ** 3 * cubic, 4 * K**3 * ordinary)


def exceptional(h):
    """One surface allowance per rank contradiction, with one slot at 1/5."""
    y = add(add(PRIMARY.grades(H)[:3], AUX.grades(h)[:3]), (0, 0, 2))
    assert all(5 * b <= v for b, v in zip(PRIMARY.grades(H)[:3], y, strict=True))
    fee = ceil(40 * h + 3 * C2 * volume5(y) / 5)
    assert fee < RESERVE * B
    return fee


def lower(unused):
    """All lower orders at the unused primary index, including both shifts."""
    y = H, PRIMARY.v, unused + 2
    return ceil(
        1000 * H
        + (4 * K**3 + 2 * C2) * volume4(y)
        + 6 * C2 * prod(y)
        + 2 * C1 * H * PRIMARY.v
    )


# Rank rows give (graph index, auxiliary height, alpha, number of bins).
# The last four deduct a strict upper bound for the exceptional charge.
ROWS = (
    (86, 51000, Q(920, 1000), 420),
    (75, 51000, Q(808, 1000), 140),
    (44, 51000, Q(665, 1000), 80),
    (42, 80000, Q(28, 45) - RESERVE, 90),
    (27, 100000, Q(21, 45) - RESERVE, 140),
    (20, 130000, Q(18, 45) - RESERVE, 270),
    (17, 160000, Q(17, 45) - RESERVE, 420),
)
S = 2**34
ODDS = range(1, 24, 2)


def floor_root(value, degree):
    """Compute floor(S value^(1/degree)) by integer Newton iteration."""
    target = value.numerator * S**degree // value.denominator
    assert target > 0
    x = 1 << ((target.bit_length() + degree - 1) // degree)
    while x**degree > target:
        x = ((degree - 1) * x + target // x ** (degree - 1)) // degree
    assert x**degree <= target < (x + 1) ** degree
    return x


def rank_terms(index, h):
    """Set up Hodge bounds for each term of the graph cubic.

    z is the full auxiliary allowance including the unit cube. delta
    is the minimum cost per spent index. For each of the three factors
    of the term, store its normalized volume and two affine minorants.
    """
    size = 6 if index == PRIMARY.w else 3
    base = (H, PRIMARY.v, index, *PRIMARY.grades(H)[3:])[:size]
    cube = (5, 4, 6, 7, 3, 5)[:size]
    caps = add(AUX.grades(h)[:size], cube)
    # Divide this vector by 3 for the minimum spend per index unit.
    spend = (1, 1, 3, 2, 0, 0)[:size]
    for c, xs in graph(base):
        normal = row(base, *xs)
        norm = dot(normal, base)
        z = dot(normal, caps) / norm
        delta = dot(normal, spend) / (3 * norm)
        lines = []
        for x in xs:
            pure = row(x, x, x, x)
            ratios = [a / b for a, b in zip(pure, normal, strict=True)]
            offset = dot(pure, caps) / norm - max(ratios) * z
            lines.append(
                (
                    dot(pure, x) / norm,
                    S * min(ratios) // 1,
                    S * max(ratios) // 1,
                    S * offset // 1,
                )
            )
        assert S * delta >= 1
        yield c * norm * (K + 4) ** 3 / B, norm, ceil(S * z), S * delta // 1, lines


def switches(t, lines, low, high):
    """Round every affine minorant down. Enclose each switch in a grid cell.

    At X=S*x the three alternatives for S²*y are aX, bX+c and f.
    Between switches the geometric mean with one constant argument is
    concave, so the convex objective takes its maximum at an endpoint.
    """
    affine = []
    points = {low}
    for volume, a, b, offset in lines:
        assert b >= a > 0
        c = offset * S
        f = S * floor_root(t * volume**4, 5)
        affine.append((a, b, c, f))
        points.update((f // a, (f - c) // b))
        if b > a:
            points.add(-c // (b - a))
    return affine, sorted(x for x in points if low <= x <= high)


def bills(terms, r, top):
    """Upper bounds on S*g*H_q(r,u), indexed by u then q, g=2q+1.

    For each cubic term bound the maximum of
        g(z-x-u*delta/2) + x² - (t*y1*y2*y3)^(1/4)
    for (t²*v1*v2*v3)^(1/10) <= x <= z-u*delta. Here each y is the
    maximum of two affine minorants and (t*v^4)^(1/5).
    Use integer X in units 1/S. Enlarge the interval at both ends, round
    the fixed debit down, and round each subtracted fourth root down.
    For a switch in [X,X+1] take the square at X+1 and the negative
    linear and root terms at X. The latter root is nondecreasing.
    Decreasing u expands the interval, so its old candidates remain valid.
    """
    costs = [[0] * len(ODDS) for _ in range(top + 1)]
    for weight, norm, z, delta, lines in terms:
        t = 120 * r / norm
        low = floor_root(t * t * prod(line[0] for line in lines), 10)
        if low > z:
            return []
        top = min(top, (z - low) // delta)
        affine, points = switches(t, lines, low, z)
        num, den = t.numerator * S * S, t.denominator
        # The objective before the fixed debit is nonnegative at a
        # feasible point after maximization. Clamping at zero is safe.
        best = [0] * len(ODDS)
        start = 0
        for u in range(top, -1, -1):
            end = z - u * delta
            stop = start
            while stop < len(points) and points[stop] <= end:
                stop += 1
            for x in points[start:stop] + [end]:
                radicand = num
                for a, b, c, f in affine:
                    radicand *= max(a * x, b * x + c, f)
                # Three factors scaled by S² and t by S² give S^8.
                root = isqrt(isqrt(radicand // den))
                linear = (z - x) * S
                square = (x + 1) ** 2 - root
                for q, g in enumerate(ODDS):
                    value = g * linear + square
                    best[q] = max(best[q], value)
            start = stop
            debit = u * delta * S
            for q, g in enumerate(ODDS):
                numerator = weight.numerator * (2 * best[q] - g * debit)
                costs[u][q] -= (-numerator) // (2 * S * weight.denominator)
    return costs[: top + 1]


def column_limits(h):
    """Count relaxed quotient columns after spending u units of index.

    The generating function for i+2j+3l counts triples and tracks their
    total x=i+j+l. For each triple there are v+1-x choices of jet degree
    and at most h+1 scalar choices.
    """
    w = AUX.w
    counts = [1] + [0] * w
    sums = [0] * (w + 1)
    for weight in (1, 2, 3):
        for i in range(weight, w + 1):
            counts[i] += counts[i - weight]
            sums[i] += sums[i - weight] + counts[i - weight]
    limits = []
    for u in range(w + 1):
        v = AUX.v - (u + 2) // 3
        assert v >= w - u
        limits.append(
            (h + 1) * ((v + 1) * sum(counts[: w - u + 1]) - sum(sums[: w - u + 1]))
        )
    assert all(a >= b for a, b in pairwise(limits))
    return limits


def inverse_sum(index, h, alpha, bins):
    """Bound the number of (L,r) with 1 <= r <= rank_L.

    In each rank bin test only its first r. Every level reaching any r
    in the bin reaches that first r. Minimize over q separately for each
    feasible fixed index u, then maximize over u and round L down.
    """
    population, net = system(AUX, h)
    terms = tuple(rank_terms(index, h))
    limits = column_limits(h)
    a, d = alpha.numerator, alpha.denominator
    total = left = 0
    top = AUX.w
    for j in range(1, bins + 1):
        r = left + 1
        right = population * j // bins
        assert r <= right and r <= limits[0]
        while limits[top] < r:
            top -= 1
        level = 0
        for u, charges in enumerate(bills(terms, r, top)):
            # alpha*(gL-q(q+1)) <= g*H_q + g*u/45.
            best = min(
                (45 * S * a * q * (q + 1) + d * (45 * charges[q] + S * g * u))
                // (45 * S * a * g)
                for q, g in enumerate(ODDS)
            )
            level = max(level, best)
        total += (right - left) * level
        left = right
    assert left == population and GAMMA * total < net
    return total, net - GAMMA * total


def ranks():
    """Pay lower orders, then exclude clipped products above index 16."""
    covered = set()
    excluded = set()
    # Regression values are compared only after recomputing every bin.
    reference = (
        2960457033111006,
        2843164757631179,
        2459619016812133,
        4051375901436494,
        5971992446145255,
        8554480145301634,
        10897668827674714,
    )
    for (index, h, alpha, bins), expected in zip(ROWS, reference, strict=True):
        total, gap = inverse_sum(index, h, alpha, bins)
        assert total == expected
        fee = exceptional(h)
        print(
            "rank",
            index,
            h,
            alpha,
            "sum",
            total,
            "surplus",
            gap,
            "extra",
            fee,
            flush=True,
        )
        cap = alpha * B + fee
        if index >= 44:
            unused = {86: 10, 75: 41, 44: 86}[index]
            small = lower(unused)
            charge = ceil(cap) + small
            assert charge < GLOBAL * B
            covered.update(range(PRIMARY.w - unused, index + 1))
            print("  lower", small, "combined", charge)
        else:
            excluded.update(s for s in range(17, index + 1) if cap < Q(s, 45) * B)
    assert covered == set(range(PRIMARY.w + 1))
    # Each capped factor has clipped mass e*B/45, even at mixed labels.
    assert GLOBAL < Q(42, 45) and set(range(17, 43)) <= excluded


def singular():
    """Pay the singular pair in full and the mixed pair at half weight.

    The two pairs use full boundary allowances. The complement and lower
    orders already cost less than (GLOBAL-s/45) B. Check room for sB/48
    more regular labels, independently at each possible exceptional index.
    """
    y = 2 * H, 2 * PRIMARY.v, 2 * PRIMARY.w + 2
    fee = ceil(100 * H + 4 * C2 * volume5(y))
    print("singular boundaries", fee)
    margins = {}
    for s in range(3, 17):
        caps = H - 1, PRIMARY.v - 1, Q(PRIMARY.w + s, 2) - 3
        charge = ceil(price(caps, H, PRIMARY.v, s)) + fee
        room = 1 - GLOBAL + Q(s, 45) - Q(charge, B)
        assert room > Q(s, 48)
        margins[s] = room / s
        print(
            "singular",
            s,
            "charge",
            charge,
            "room per index (ppm, floor)",
            10**6 * room // s,
        )
    assert min(margins, key=margins.get) == 16 and margins[16] > Q(20850, 10**6)


def quotient(h, height, degree, index, power):
    """Count scalar columns after division by the product to this power.

    Only here relax t+2 ceil(x/2) to t+x. For each (j,l) add its interval
    of possible x to a difference array. Prefix it to recover multiplicities
    and sum the h'+1-t scalar choices over x <= t <= min(v', h', F'-x).
    """
    _m, v, w, last, double, pair, high, cap = AUX
    h -= power * height
    v -= power * degree
    w -= power * index
    cap -= power * max(degree, 2 * ((index + 2) // 3))
    last -= power
    double -= 2 * power
    pair -= power
    high -= 3 * power
    if min(h, v, w, cap, last, double, pair, high) < 0:
        return 0
    diff = [0] * (w + 2)
    for j, ell, width in pairs(w, last, double, pair, high):
        diff[j + ell] += 1
        diff[j + ell + width + 1] -= 1
    result = triples = 0
    for x in range(min(w, v, h, cap // 2) + 1):
        triples += diff[x]
        end = min(v, h, cap - x)
        result += triples * (end - x + 1) * (2 * h + 2 - x - end) // 2
    return result


class Corner(NamedTuple):
    """Auxiliary height, lower corner, multiplicity, current product caps."""

    h: int
    height: int
    degree: int
    index: int
    mu: int
    max_height: int
    max_degree: int
    max_index: int


CORNERS = (
    Corner(160000, 71, 71, 3, 4, H, 203, 16),
    Corner(160000, 43, 43, 3, 2, H, 70, 16),
    Corner(160000, 4, 4, 12, 1, H, 42, 16),
    Corner(31000, 1500, 1, 3, 1, H, 42, 16),
    *(
        Corner(1200000, d, d, w, 1, 1499, 42, 11)
        for w, d in enumerate((36, 34, 33, 30, 28, 24, 20, 19), 3)
    ),
    Corner(3000000, 4, 4, 11, 1, 1499, 18, 11),
    Corner(3000000, 13, 13, 10, 1, 1499, 18, 11),
)


def compact():
    """Check all missed-factor prices and propagate the fourteen exclusions.

    Track degree and height ceilings separately for each product index.
    A corner drops out if either lower bound is impossible. Height is at
    least degree, which in turn is at least ceil(index/3).
    """
    remaining = {s: (H, PRIMARY.v) for s in range(3, 17)}
    assert len(CORNERS) == 14
    largest = Q(0)
    for h, height, degree, index, mu, m, v, w in CORNERS:
        population, net = system(AUX, h)
        # Every further power would have last exponent above AUX.last.
        debit = sum(
            quotient(h, height, degree, index, a) for a in range(1, AUX.last + 1)
        )
        surplus = net - GAMMA * ((mu - 1) * population + debit)
        assert surplus > 0
        if mu > 1:
            exceptional(h)
        # For mu=1 regularity allows a direct open count with zero extra.
        ratios = []
        for e in range(3, w + 1):
            cost = price(AUX.grades(h)[:3], m, v, e)
            ratios.append(cost / (mu * (Q(e, 48) - RESERVE) * B))
        ratio = max(ratios)
        assert ratio < 1
        largest = max(largest, ratio)
        print(
            "compact",
            h,
            height,
            degree,
            index,
            mu,
            "debit",
            debit,
            "surplus",
            surplus,
            "maximum price ratio (ppm, ceil)",
            ceil(10**6 * ratio),
        )
        for s, (old_h, old_d) in list(remaining.items()):
            if s < index or old_h < height or old_d < degree:
                continue
            assert old_h <= m and old_d <= v and s <= w
            minimum = (s + 2) // 3
            # Every corner either tests height alone or has height=degree.
            if degree == 1:
                old_h = height - 1
            else:
                assert height == degree
                old_d = degree - 1
            if min(old_h, old_d) < minimum:
                del remaining[s]
            else:
                remaining[s] = old_h, min(old_h, old_d)
    assert ceil(10**6 * largest) == 888059
    expected = dict(enumerate((35, 33, 32, 29, 27, 23, 19, 12), 3))
    assert remaining == {s: (1499, d) for s, d in expected.items()}
    assert max(remaining) // 3 == 3
    print("remaining height <= 1499, factors <= 3, degree ceilings by index", expected)


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all arithmetic checks are enabled.")
    assert B == 154095187621958656428822154526901524485
    print("agreements", A, "gamma", GAMMA, "budget", B)
    assert moments(PRIMARY) == (3131601, 375453523, 130592985, 52273729297, 10389317177)
    assert moments(AUX) == (
        5607590891,
        4491281880287,
        1543719613942,
        4170991647646899,
        819668124451492,
    )
    for shape in (PRIMARY, AUX):
        print("moments (1,t,rank,t^2,t*rank)", shape.m, *moments(shape))
    population, net = system(PRIMARY, H)
    assert system(PRIMARY, H - 1)[1] <= 0 and net == 25306024916267
    print("primary height", H, "population", population, "net", net, flush=True)
    for h in sorted({h for _, h, _, _ in ROWS} | {c.h for c in CORNERS}):
        population, net = system(AUX, h)
        assert net > 0 and H * (h + H) < P
        print("auxiliary height", h, "population", population, "net", net)
    ranks()
    singular()
    compact()
    print("Passed 7 rank rows, 14 singular cases and 14 compactness tests.")


if __name__ == "__main__":
    main()
