"""Regular factor exclusion at 727,690,000 agreements, Python 3.12.

Replay the 414 triples from the polar reduction with assertions enabled.
The stream records choices only. The loops generate the data to cover.
Zero codes invoke the independent comparisons, including two supplemental
resultant checks. See docs/research/proximity-gap/mca-polar-terminal.md.
"""

from base64 import b64decode
from collections import Counter
from fractions import Fraction
from functools import cache, lru_cache
from itertools import combinations, groupby, product
from json import loads
from lzma import decompress
from math import ceil, comb, gcd, lcm, sumprod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

A = 727_690_000
n = 2**30
k = n // 2
D = k - 1
B = 154095187621958656428822154526901524485
HEIGHTS = (1393, 1357, 1327, 1295, 1254, 1218, 1180, 1131, 1088, 1042)
LIMITS = (37, 36, 34, 32, 30, 27, 24, 19, 13, 5)
I = tuple(tuple(int(i == j) for j in range(6)) for i in range(6))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


@cache
def inv(rows):
    # ordinary rational elimination
    M = [list(map(Fraction, r + e)) for r, e in zip(rows, I)]
    for i in range(6):
        j = next(j for j in range(i, 6) if M[j][i])
        M[i], M[j] = M[j], M[i]
        M[i] = [x / M[i][i] for x in M[i]]
        for j in range(6):
            if i != j and M[j][i]:
                M[j] = [x - y * M[j][i] for x, y in zip(M[j], M[i])]

    D = lcm(*(x.denominator for r in M for x in r[6:]))
    return D, tuple(tuple(int(x * D) for x in col) for col in list(zip(*M))[6:])


@cache
def edge(rows, normal):
    D, cols = inv(rows)
    return D, tuple(dot(normal, col) for col in cols)


def mul(a, b):
    return tuple(sum(a[j] * b[i - j] for j in range(i + 1)) for i in range(7))


def exp(x):
    return (720, 720 * x, 360 * x**2, 120 * x**3, 30 * x**4, 6 * x**5, x**6)


@cache
def cone(rows):
    D, cols = inv(rows)
    direction = (2, 17, 193, 2011, 21727, 290021)
    w = tuple(dot(direction, c) for c in cols)
    assert all(w)
    sums = {(0,) * 6: (1, 0, 0, 0, 0, 0, 0)}
    den = 1
    for c, x in zip(cols, w):
        r = D // gcd(D, *c)
        y = r * x
        # t*y/(1-exp(-t*y)), times 30240
        td = (30240, 15120 * y, 2520 * y * y, 0, -42 * y**4, 0, y**6)
        den *= 30240 * y * 720
        nxt = {}
        for i in range(r):
            factor = mul(td, exp(-x * i))
            for key, v in sums.items():
                h = tuple((u + i * z) % D for u, z in zip(key, c))
                term = mul(factor, v)
                nxt[h] = tuple(map(int.__add__, nxt[h], term)) if h in nxt else term
        sums = nxt
    return D, cols, w, sums, den * 720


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
def walls(capped, mode, u, z):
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
    if u:
        rows.append((0, 1, 2, 0, 0, 0))
    if z:
        rows.append((0, 1, 1, 0, 0, 0))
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
    if u or z:
        for j, l in ([(2, 4), (1, 3), (0, 2)] if u else []) + (
            [(2, 2), (1, 2)] if z else []
        ):
            rows.extend(
                [
                    (0, j, l, -1, 0, 1),
                    (1, 2 + j, 3 + l, 0, 0, 1),
                    (1, 4 + j, 6 + l, 0, 0, 2),
                ]
            )
            if capped:
                rows.append((2, 2 + j, 2 + l, 1, 0, 1))
    return tuple(rows), split


@cache
def total(space, q=0):
    """Return N for q=0, J for q=-1 and R(q) for positive q."""
    H, V, W, L, F, U, Z = space
    assert H >= V and min(V, W, L, F) >= 0 and q >= -1
    rhs = (0, 0, 0, 0, 0, -int(q != 0), H + V + max(q, 0) + 1, W, L, V, H)
    if F:
        rhs += (F,)
    if U:
        rhs += (U,)
    if Z:
        rhs += (Z,)
    rhs += (max(0, q),)
    if q > 0:
        rhs += (0, L, 3 * W, 2 * W + L, 6 * W, 4 * W + L, W + L, W)
        if F:
            rhs += (3 * F, 2 * F + L)
        if U or Z:
            for v in ((2 * U, U + L, U) if U else ()) + ((2 * Z, Z + L) if Z else ()):
                rhs += (v, W + v, 2 * W + v)
                if F:
                    rhs += (F + v,)
    normals, split = walls(bool(F), (q > 0) - (q < 0), bool(U), bool(Z))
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


def block_rank(rows):
    pivots = {}
    for row in rows:
        v = list(row)
        for i, p in pivots.items():
            if v[i]:
                v = [p[i] * x - v[i] * y for x, y in zip(v, p)]
        if any(v):
            common = gcd(*v)
            assert 0 < common < 10**40
            v = [x // common for x in v]
            t = next(i for i, x in enumerate(v) if x)
            assert 0 < abs(v[t]) < 10**40
            pivots[t] = v
    return len(pivots)


def check(w, j, a, basis, cap):
    assert min(a, j) <= cap <= j
    cols = [
        (i, k, l)
        for i, k, l in product(range(w + 1), range(w // 2 + 1), range(w // 3 + 1))
        if w - a <= i + 2 * k + 3 * l <= w and (i + 2 * k + 3 * l < w or i + k + l >= j)
    ]
    target = [
        [int(t == c) for c in cols]
        for t in cols
        if sum(t) == j and t[0] + 2 * t[1] + 3 * t[2] == w
    ]
    assert target
    h = w - j + cap
    rows = []
    for y, z, r in product(range(h + 1), range(h // 2 + 1), range(h // 3 + 1)):
        if y + 2 * z + 3 * r > h:
            continue

        def entry(i, k, l, y=y, z=z, r=r):
            a1, a2 = y - k, z - l
            t = i if basis == 0 else w - i - k - l
            if min(a1, a2) < 0 or a1 + a2 + r > t:
                return 0
            return (
                (-1) ** (a2 if basis == 0 else a1 + r)
                * comb(t, a1)
                * comb(t - a1, a2)
                * comb(t - a1 - a2, r)
            )

        rows.append([entry(*c) for c in cols])
    assert block_rank(rows) == block_rank(rows + target)
    return len(cols), block_rank(rows)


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
def packets(r, low=(1, 1)):
    result = [()]
    for u in range(1, r):
        for v in range(1, r - u + 1):
            if (u, v) >= low and gcd(u, v) == 1:
                result.extend(((u, v),) + rest for rest in packets(r - u - v, (u, v)))
    return tuple(result)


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
            assert values[q] == total(P + (0, 0), q)


@cache
def terminal_cost(w, d, l, P, height=None, *, agreements=A):
    H, V, W, L, _F, _U, _Z = P
    h = height or HEIGHTS[w - 3]
    assert d <= h <= HEIGHTS[w - 3]
    ordinary((H, V, W))
    assert H >= V + h and 7 * h < k and (k + 4) * (h - 1) > n - agreements
    assert (H + (h - 1) * L) * (k + 4) < 2**100
    if w < 5:
        a, b, c = h - 1, max(6, d) - 1, w - 2
        x, y, z = H + a * L, V + b * L, W + (w - 3) * L
        ordinary((a, b, c), (x, y, z))
        v = Fraction(
            2 * x * (6 * b - 3 * c) * c * c
            + 12 * y * c * c * (a - b)
            + z * (12 * c * b * (2 * a - b) - 18 * c * c * a + 7 * c**3),
            8,
        )
    else:
        c = w if l <= 2 else max(10, w)
        b = max(d, c + 2)
        y, g = (h, b, c), (h, b, c + 1)
        e, o = (h - 1, b - 1, c - 2), (h - 1, b - 1, c - 3)
        ordinary(y, g, e, o)
        assert all(5 * i >= j for i, j in zip(e, g))

        def mix(*xs):
            return polar((H, V, W), y, *xs)

        v = mix(e, e, e)
        if l >= 2:
            v += mix(o, e, e)
        if l >= 3:
            i, r = (h - 2, b - 2, c - 6), (h - 3, b - 3, c - 9)
            ordinary(i, r, (h - 2, b - 2, c - 5), (3 * h - 4, 3 * b - 4, 3 * c - 10))
            v += mix(o, i, e) / 2 + mix(o, i, g) / 4 + mix(o, i, r) / 6
    cost = ceil((k + 4) ** 3 * v) + 2 * (2 * k - 1) * HEIGHTS[w - 3] * max(d, 16)
    return cost


def bill(w, d, l, P, height=None):
    cost = terminal_cost(w, d, l, P, height)
    assert 0 < 31 * cost < w * B, (w, d, l, cost, P)
    return cost


@cache
def local(w, j, part, nest, weights):
    cap = cutoffs(w, j)
    pairs = list(combinations(range(len(part)), 2))
    if weights is not None:
        assert not nest and len(weights) == 2 * len(part) + len(pairs)
        assert all(type(x) == int and x >= 0 for x in weights)
        r = len(part)
        disc, mean, cross = weights[:r], weights[r : 2 * r], weights[2 * r :]
        for i, (m, v) in enumerate(part):
            spend = (v - 1) * disc[i] + v * mean[i]
            spend += sum(
                x * part[a + b - i][1] for (a, b), x in zip(pairs, cross) if i in (a, b)
            )
            assert spend <= 10**6 * m
    best = {}
    for sel in product(*(roots(v) for m, v in part)):
        values = tuple(sorted(x for (m, v), xs in zip(part, sel) for x in xs * m))
        cost = j * D
        if weights is not None:
            num = 0
            for i, ((m, v), xs) in enumerate(zip(part, sel)):
                cost += m * v * D
                L = 2 * sum(a * x for a, x in enumerate(reversed(xs)))
                M = sum(xs) if len(xs) == v else 0
                num += disc[i] * (L - UNIT * (v * (v - 1) // 2)) + mean[i] * (
                    2 * M - UNIT * v
                )
            for (a, b), x in zip(pairs, cross):
                num += x * (
                    2 * sum(min(i, z) for i in sel[a] for z in sel[b])
                    - UNIT * part[a][1] * part[b][1]
                )
            cost += D * num // (UNIT * 10**6)
        elif nest:
            assert part
            for a in range(1, part[-1][0] + 1):
                block = [(v, xs) for (m, v), xs in zip(part, sel) if m >= a]
                cost += credit(
                    w == 5,
                    sum(v for v, _ in block),
                    tuple(sorted(x for _, xs in block for x in xs)),
                )
        else:
            cost += sum(m * credit(w == 5, v, xs) for (m, v), xs in zip(part, sel))
        for c, x in enumerate(contact(cap, values)):
            y = cost + n * c
            best[x] = min(y, best.get(x, y))
    return tuple(best.items())


@cache
def maxima(w, l, j, U, Z):
    # Full enumeration, with no assumption of simultaneous attainment.
    terms = [
        (i, b, c)
        for i, b, c in product(range(w + 1), range(w // 2 + 1), range(l + 1))
        if i + 2 * b + 3 * c < w or (i + 2 * b + 3 * c == w and i + b + c >= j)
    ]
    result = []
    for u in range(2 * l, (w + l) // 2 + 1) if U else (0,):
        for z in range(l, w // 2 + 1) if Z else (0,):
            keep = [
                (i, b, c)
                for i, b, c in terms
                if (not U or b + 2 * c <= u) and (not Z or b + c <= z)
            ]
            if not any(c == l for _, _, c in keep):
                continue
            if j and not any(
                i + 2 * b + 3 * c == w and i + b + c == j for i, b, c in keep
            ):
                continue
            if U and max(b + 2 * c for _, b, c in keep) != u:
                continue
            if Z and max(b + c for _, b, c in keep) != z:
                continue
            result.append((u, z))
    assert result
    return result


@cache
def corners(tr, t, u, z, P, band=None):
    w, d, l = tr
    H, V, W, L, F, U, Z = P
    assert L > l and (not F or F > t > 0) and (not U or U > u) and (not Z or Z > z)
    assert min(P) >= 0
    N, J = total(P), total(P, -1)
    result = []
    for h in band or (HEIGHTS[w - 3], d):
        C = H - h, V - d, W - w, L - l, F - t if F else 0, U - u, Z - z
        assert C[0] >= C[1] >= C[2] > C[3] > 0
        K = total(C)
        result.append((C, K, N - K, D * (J - total(C, -1))))
    return result


def evaluate(key, parts, choice, dims=None, band=None, *, agreements=A):
    w, d, l, t, j, a = key
    P, b, r, nest, we, e = choice
    assert b > r > 0 and 0 <= e <= r and nest in (0, 1)
    assert bool(parts) == bool(j)
    if j:
        pts = {}
        for pt in parts:
            for x, y in local(w, j, pt, nest, we):
                pts[x] = min(y, pts.get(x, y))
        assert pts
    else:
        assert not (a or e or nest or we)
    for u, z in [dims] if dims else maxima(w, l, j, bool(P[5]), bool(P[6])):
        for C, K, M, loss in corners(key[:3], t, u, z, P, band):
            assert 0 < M * r <= K
            if not j:
                base = (
                    M * (b * agreements - r * (agreements - D))
                    + (K - r * M) * max(d, 4) * D
                    - loss
                )
                for g in range(d + w + 1):
                    q = b - r * g
                    assert q > g
                    yield (base + n * (total(C, q - g) - total(P, q))) // (M * (b - r))
                continue
            base = (
                M * (b * agreements - e * (agreements - D)) + (K - r * M) * a * D - loss
            )
            for i in range(a + 1):
                if e:
                    for g in range(d + w + 1):
                        q = b - (r - e) * i - e * g
                        assert q > g
                        cost = min(y + n * max(0, g - i - x) for x, y in pts.items())
                        yield (
                            base
                            + (K - e * M) * cost
                            + n * (total(C, q - g) - total(P, q))
                        ) // (M * (b - e))
                else:
                    q = b - r * i
                    off = (735 * (d - a) + 500) // 1000
                    v = q - i - off
                    assert v > 0
                    R = total(C, v)
                    s = total(C, v + 1) - R
                    assert 0 < s < K
                    val = (
                        base
                        - n * (total(P, q) - R - off * s)
                        + min(K * y - n * s * x for x, y in pts.items())
                    )
                    if val < M * b:
                        assert all(q > i + x for x in pts)
                        val = (
                            base
                            - n * total(P, q)
                            + min(
                                K * y + n * total(C, q - i - x) for x, y in pts.items()
                            )
                        )
                    yield val // (M * b)


def records():
    profiles, choices, stream = loads(decompress(b64decode(DATA)))

    def pick(code, a=0):
        assert type(code) == int and 0 < code <= len(choices)
        pid, b, u, nest, we, eta = choices[code - 1]
        assert 0 <= pid < len(profiles)
        return (
            tuple(profiles[pid]),
            b + (737 * u * a + 500) // 1000,
            u,
            nest,
            (None if we is None else tuple(we)),
            eta,
        )

    it = iter(stream)
    for w, hi in enumerate(LIMITS, 3):
        lo = (w + 2) // 3
        for d, l in product(range(lo, hi + 1), range(1, w // 3 + 1)):
            if w > 2 * d + l:
                continue
            tr = w, d, l
            node = next(it)
            if type(node) == int:
                yield (*tr, 0, 0, 0), (), pick(node)
                continue
            nodes = iter(node)
            for t in range(max(2 * lo, d), d + w + 1):
                js = [
                    j
                    for j in range(lo, min(w, d, t // 2) + 1)
                    if 2 * j + l >= w and (3 * l != w or j == l)
                ]
                if not js:
                    continue
                row = next(nodes)
                if row:
                    yield (*tr, t, 0, 0), (), pick(row)
                    continue
                for j in js:
                    room = min(t - 2 * j, d - j)
                    for a in range(room + 1):
                        key = (*tr, t, j, a)
                        pts = sum(by_degree(room - a, j), ())
                        leaf = next(nodes)
                        if type(leaf) == int:
                            yield key, pts, pick(leaf, a)
                        else:
                            buckets = {}
                            for pt, code in zip(pts, leaf, strict=True):
                                if type(code) == list:
                                    dims = maxima(w, l, j, True, True)
                                    assert len(dims) == len(code)
                                    yield (
                                        key,
                                        (pt,),
                                        {
                                            uv: (pick(h, a) if h else None)
                                            for uv, h in zip(dims, code)
                                        },
                                    )
                                else:
                                    buckets.setdefault(code, []).append(pt)
                            for code, group in buckets.items():
                                yield key, tuple(group), pick(code, a) if code else None
            assert next(nodes, "end") == "end"
    assert next(it, "end") == "end"


CERTIFICATES = (
    (
        (7, 20, 1, 25, 3, 0),
        1,
        (
            (115492129, 22000, 10696, 3649, 27766, 0, 0),
            18063,
            334,
            100,
            225,
            (38461, 669323, 0),
        ),
    ),
    (
        (7, 20, 2, 24, 3, 0),
        1,
        (
            (54986945, 29161, 14193, 4193, 37416, 0, 0),
            23626,
            444,
            111,
            313,
            (60060, 667992, 0),
        ),
    ),
    (
        (7, 20, 2, 25, 3, 0),
        1,
        (
            (59870821, 17000, 8265, 2339, 21455, 0, 0),
            13956,
            257,
            77,
            173,
            (38888, 668660, 0),
        ),
    ),
)


def deviation(xs, r):
    v = sum(i * x for i, x in enumerate(reversed(xs)))
    assert (2 * v) % UNIT == 0
    return 2 * v // UNIT - r * (r - 1) // 2


def quadratic_credits(w, d, a, m, alpha, beta):
    cap = cutoffs(w, 3)
    assert cap == tuple(min(3, i) for i in range(w + 1))
    points = {}
    for p, r in product(roots(2), roots(5)):
        e, rem = divmod(sum(p), UNIT)
        assert rem == 0 and 0 <= e <= 2
        seq = tuple(sorted(m * p + 3 * r))
        y = (18 + 2 * m) * D + D * (
            alpha * deviation(p, 2) + beta * deviation(r, 5)
        ) // 10**6
        for c, x in enumerate(contact(cap, seq)):
            for z in range(-a, w + d + 1):
                val = y + n * (c + max(0, z - x))
                if (e, z) not in points or points[e, z] > val:
                    points[e, z] = val
    return points


def quadratic_mark(key, m, cert):
    w, d, l, t, _j, a = key
    P, b, u, eta, s, (alpha, beta, rho) = cert
    assert w in (7, 8) and m in (1, 2) and 0 <= a <= 2
    assert 18 + 2 * m + a <= d <= LIMITS[w - 3] and 21 + 2 * m + a <= t <= w + d
    assert rho == 0 and min(alpha, beta) >= 0 and 4 * beta <= 3 * 10**6
    assert b > u > eta >= 0 and s > 0
    assert (u - eta) * alpha <= (m * (u - eta) - s) * 10**6
    assert P[5:] == (0, 0) and P[4] > t
    cost = bill(w, d, l, P)
    prices = quadratic_credits(w, d, a, m, alpha, beta)
    result = []
    for C, K, M, loss in corners(key[:3], t, 0, 0, P):
        assert 0 < u * M <= K
        base = M * (b * A - eta * (A - D) - 2 * s * D) + (K - u * M) * a * D - loss
        margins = []
        for e, i, g in product(range(3), range(a + 1), range(d + w + 1)):
            q = b - u * i - eta * (g - i) - s * e
            assert q > g
            surplus = (
                base
                + (K - eta * M) * prices[e, g - i]
                - n * (total(P, q) - total(C, q - g))
            )
            assert surplus > 0
            margins.append((surplus // (M * (b - eta)), e, g, i))
        result.append((P[0] - C[0], 0, min(margins)))
    return result, 2 * len(margins), cost


def index_seven():
    """Check all extra tests, independently of which dimension pair uses them."""
    proof = {}
    for key, m, cert in CERTIFICATES:
        assert m == 1 and key[0:2] == (7, 20) and key[-2:] == (3, 0)
        rows, count, _cost = quadratic_mark(key, m, cert)
        assert count == 2 * 3 * (20 + 7 + 1)
        proof[key, ((1, 2), (3, 5))] = min(h[2][0] for h in rows)
    key = (7, 19, 2, 24, 3, 1)
    part = ((3, 5),)
    start = 19
    floors = []
    for lo, hi, H, b, alpha in [
        (19, 100, 70290593, 18379, 653158),
        (101, 400, 68167481, 18389, 653803),
        (401, 800, 65336665, 18452, 657863),
        (801, 1050, 63567405, 18464, 659105),
        (1051, 1254, 62123688, 18465, 659615),
    ]:
        assert start == lo <= hi
        P = H, 22294, 10487, 2645, 27949, 0, 0
        bill(*key[:3], P, hi)
        test = P, b, 322, 0, (alpha, 0), 129
        floors.append(min(evaluate(key, (part,), test, band=(lo, hi))))
        start = hi + 1
    assert start == HEIGHTS[7 - 3] + 1
    proof[key, part] = min(floors)
    key = (7, 20, 2, 25, 3, 2)
    split = {
        (4, 2): (
            (61895320, 12011, 5802, 1460, 15162, 3133, 2611),
            9887,
            177,
            0,
            (663581, 0),
            52,
        ),
        (4, 3): (
            (61861224, 12017, 5852, 1512, 15059, 3160, 2458),
            9694,
            176,
            0,
            (665355, 0),
            38,
        ),
    }
    assert set(split) == set(maxima(7, 2, 3, True, True))
    vals = []
    for dims, test in split.items():
        bill(*key[:3], test[0])
        vals.extend(evaluate(key, (part,), test, dims))
    proof[key, part] = min(vals)
    assert len(proof) == 5 and min(proof.values()) > 0
    return proof


def supplements():
    from probe_mca_double_quintic import double_checks
    from probe_mca_simple_resultant import simple_checks

    proof = index_seven()
    for key, margin in double_checks().items():
        assert key[:3] == (4, 12, 1) and key[4:] == (2, 0)
        proof[key, ((2, 5),)] = margin
    for key, margin in simple_checks().items():
        assert key[0] == 5 and key[1] in (14, 15) and key[2] == 1 and key[4:] == (3, 0)
        proof[key, ((1, key[1] - 3),)] = margin
    assert min(proof.values()) > 0
    return proof


def main():
    controls()
    proof = supplements()
    stats = Counter()
    print("w triples direct tDirect records parts comparisons margin supplementary")
    for w, batch in groupby(records(), lambda row: row[0][0]):
        c = Counter()
        margin = 10**50
        for tr, rows in groupby(batch, lambda row: row[0][:3]):
            c["triples"] += 1
            for key, parts, choice in rows:
                pairs = choice.items() if isinstance(choice, dict) else [(None, choice)]
                for dims, test in pairs:
                    if test is None:
                        assert len(parts) == 1
                        margin = min(margin, proof[key, parts[0]])
                        c["supplementary"] += 1
                        continue
                    P, _b, _r, nest, we, e = test
                    if dims:
                        assert P[5] and P[6]
                    bill(*tr, P)
                    vals = list(evaluate(key, parts, test, dims))
                    assert vals and min(vals) > 0, (
                        key,
                        parts,
                        test,
                        min(vals, default=0),
                    )
                    margin = min(margin, min(vals))
                    c.update(
                        records=1,
                        parts=len(parts),
                        comparisons=len(vals),
                        direct=int(not key[3]),
                        tDirect=int(key[3] > 0 and not key[4]),
                        hybrid=int(e > 0),
                        nested=nest,
                        dual=int(we is not None),
                        U=int(P[5] > 0),
                        Z=int(P[6] > 0),
                    )
            total.cache_clear()
        print(
            w,
            *(
                c[k]
                for k in (
                    "triples",
                    "direct",
                    "tDirect",
                    "records",
                    "parts",
                    "comparisons",
                )
            ),
            margin,
            c["supplementary"],
            flush=True,
        )
        stats.update(c)
    assert stats["triples"] == 414 and stats["supplementary"] == 10
    print("PASS", dict(stats))


DATA = (
    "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"
    "AAG8twSrw1ZNhio0scRn+wIAAAAABFla"
)

if __name__ == "__main__":
    main()
