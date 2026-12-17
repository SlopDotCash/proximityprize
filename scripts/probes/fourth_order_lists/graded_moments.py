"""Shared exact cone, quotient, band and moment counts for combined_722298.

Numerical certificate files are treated as input and checked by substitution.
"""

import itertools
import json
import math
from collections import Counter
from contextlib import contextmanager
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, gcd
from pathlib import Path

if __package__:
    from . import flag_count_722349 as fc
else:
    import flag_count_722349 as fc
N, D, A, M = 2**30, 2**29 - 1, 722340000, 10**9
P_BLS = 52435875175126190479447740508185965837690552500527637822603658699938581184513
BUDGET = P_BLS // 2**128
REMAINING = 146759943553630590310599705471681762236
G, alpha = A - D + 4, F(A, N)
BANDS = {
    3: (3, 2, 1),
    4: (4, 2, 1, 1),
    5: (5, 3, 2, 1, 1),
    6: (6, 3, 2, 1, 1, 1),
    7: (7, 4, 2, 2, 1, 1, 1),
    8: (8, 4, 3, 2, 1, 1, 1, 1),
    9: (9, 5, 3, 2, 2, 1, 1, 1, 1),
    10: (10, 6, 3, 2, 2, 2, 1, 1, 1, 1),
    11: (11, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1),
    12: (12, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1),
}
SPEC = (320000, 235968, 429120, 43904, 1510720)
GRADE_SPEC = (20000000, 14769060, 26902140, 2766780, 94102130)
P = (20000000, 14860000, 26910000, 2760000, 94120000)
T = (20000000, 14734000, 26910000, 2760000, 94278000)
CUTS = {
    8: (38, P),
    9: (35, P),
    10: (33, (20000000, 14818000, 26910000, 2760000, 94160000)),
    11: (29, (26000000, 19214000, 34983000, 3595800, 122605600)),
    12: (25, T),
    13: (22, T),
}
ORIGINAL_CUTS = {w: (32 if w == 10 else d) for w, (d, _) in CUTS.items()}
UPPER = {(1, 15): 28, (2, 13): 36, (2, 15): 28, (3, 14): 32, (3, 15): 28}
DEGREES = {8: 49, 9: 47, 10: 45, 11: 42, 12: 40, 13: 37, 14: 33, 15: 29}
TERMINAL = frozenset(
    (q, w, d)
    for q, low in ((1, 8), (2, 10), (3, 14))
    for w in range(low, 16)
    for d in range({8: 21, 9: 24}.get(w, 22), UPPER.get((q, w), DEGREES[w]) + 1)
)
y, i, j, s, r, shift_variable = (fc.LinearForm(e + (0,)) for e in fc.IDENTITY)
x = i + j + s + r
t = y + x
p = i + 2 * j + 3 * s + 4 * r


def require(ok, message="exact arithmetic condition"):
    if not ok:
        raise ArithmeticError(message)


def read(name):
    return json.loads(Path(__file__).with_name(name + ".json").read_text())


@contextmanager
def marking(hits):
    global A, G, alpha
    old = A, G, alpha
    A, G, alpha = hits, hits - D + 4, F(hits, N)
    local_prices.cache_clear()
    try:
        yield
    finally:
        A, G, alpha = old
        local_prices.cache_clear()


def parts(m, low=1):
    if m == 0:
        yield ()
    for t in range(low, m // 2 + 1):
        for d in range(2, m // t + 1):
            for x in parts(m - t * d, t + 1):
                yield ((t,) * d + x)


def params(part):
    groups = Counter(part)
    lam = tuple(groups)
    ds = tuple(groups.values())
    indices = range(len(ds))
    pairs = tuple(((i, j) for i in indices for j in indices if i <= j))
    return (lam, ds, pairs)


@cache
def slopes(d, low=F(0)):
    yield_list = [()]
    for t in range(2, d + 1):
        for u in range(1, t):
            if math.gcd(u, t) != 1 or u * low.denominator < t * low.numerator:
                continue
            for tail in slopes(d - t, F(u, t)):
                yield_list.append(((u, t - u),) + tail)
    return yield_list


@cache
def dot(a, b):
    return sum((min(x * v, u * y) for x, y in a for u, v in b))


def configs(ds, pairs):
    for f in itertools.product(*(slopes(d) for d in ds)):
        U = tuple((sum((u for u, v in fs)) for fs in f))
        V = tuple((sum((v for u, v in fs)) for fs in f))
        charges = [dot(f[i], f[j]) for i, j in pairs]
        chain = []
        for u, v in sorted(set(sum(f, ())), key=lambda a: F(*a)):
            counts = [fs.count((u, v)) for fs in f]
            chain.append((u, v, counts))
        yield (U, V, charges, chain)


def data(r, part):
    """Prune by equal loss runs and coordinatewise dominance at fixed (g,h,a)."""
    lam, ds, pairs = params(part)
    L = BANDS[r] + (0,) * (1 + sum(part))
    n = len(ds)
    indices = range(n)
    rows = {}
    for U, V, c, chain in configs(ds, pairs):
        u = 0
        v = sum((lam[i] * V[i] for i in indices))
        faces = [(u, v)]
        for t, s, ct in chain:
            pl = sum((lam[i] * ct[i] for i in indices))
            if sum(ct) == 1:
                faces.extend(((u + t * z, v - s * z) for z in range(1, pl)))
            u += pl * t
            v -= pl * s
            faces.append((u, v))
        loss = [max((L[h + a] - b for a, b in faces)) for h in range(r + 1)]
        cuts = [(h, x) for h, x in enumerate(loss) if not h or x != loss[h - 1]]
        for a in itertools.product(*(range(U[i], ds[i] + 1 - V[i]) for i in indices)):
            x = sum((a[i] * lam[i] for i in indices))
            cc = tuple((a[i] * (a[j] - (i == j)) + z for (i, j), z in zip(pairs, c)))
            for h, loss0 in cuts:
                g = x + h + r - loss0
                key = (g, h, a)
                cur = rows.setdefault(key, [])
                if n == 1:
                    if not cur or cur[0] > cc:
                        cur[:] = [cc]
                elif not any((all((v <= w for v, w in zip(k, cc))) for k in cur)):
                    cur[:] = [
                        k for k in cur if not all((v <= w for v, w in zip(cc, k)))
                    ]
                    cur.append(cc)
    return [(g, h, c, a) for (g, h, a), cs in rows.items() for c in cs]


def row(r, part, coeff, states):
    lam, ds, pairs = params(part)
    c0, s, q, *y = coeff
    require(
        all((type(x) is int and (i == 1 or x >= 0) for i, x in enumerate(coeff))),
        "exact arithmetic condition",
    )
    z, b = (y[: len(pairs)], y[len(pairs) :])
    require(len(b) == len(ds), "exact arithmetic condition")
    bill = c0 * N + s * A + q * alpha**2 * N
    price = b[:]
    for (i, j), a in zip(pairs, z):
        bill += a * ds[i] * (ds[j] - (i == j)) * D
        price[i] += a * (ds[j] - (i == j))
        price[j] += a * (ds[i] - (i == j))
    bill += sum((x * y * D for x, y in zip(b, ds)))
    require(
        all((p <= shift_variable * M for p, shift_variable in zip(price, lam))),
        "exact arithmetic condition",
    )
    nstates = 0
    for g, h, cs, aa in states:
        value = c0 + M * h + sum((x * y for x, y in zip(z, cs, strict=True)))
        T = s - M * g + sum((x * y for x, y in zip(b, aa, strict=True)))
        require(
            value >= 0
            and value + T + q >= 0
            and (T >= 0 or T <= -2 * q or T * T <= 4 * q * value),
            (r, part, coeff, g, h, cs, aa),
        )
        nstates += 1
    B = (r + sum(part) - 1) * D + A - 5 - bill / M
    return (B, F(q, M), nstates)


def default(part, states):
    """Use the full height allowance on each individual discriminant."""
    lam, ds, pairs = params(part)
    z = [M * lam[i] // (2 * (ds[i] - 1)) if i == j else 0 for i, j in pairs]
    by_order = {}
    for g, h, cs, _ in states:
        debit = h * M + sum((i * j for i, j in zip(z, cs, strict=True)))
        by_order[g] = min(by_order.get(g, debit), debit)
    q = 29 * M

    def price(i):
        s = i * M // 100

        def need(g):
            a = M * g - s
            return 0 if a <= 0 else a - q if a >= 2 * q else -(-a * a // (4 * q))

        intercept = max((need(g) - y for g, y in by_order.items()))
        return (N * intercept + A * s, intercept, s)

    lo, hi = (-6000, 1000)
    while lo < hi:
        mid = (lo + hi) // 2
        if price(mid)[0] < price(mid + 1)[0]:
            hi = mid
        else:
            lo = mid + 1
    _, intercept, s = price(lo)
    return [intercept, s, q, *z, *[0] * len(ds)]


@cache
def states(r, p, j, zero):
    lam, ds, pairs = params(p)
    indices = range(len(ds))
    L = BANDS[r] + (0,) * (1 + sum(p))
    rows = set()
    for U, V, charges, chain in configs(ds, pairs):
        u = 0
        v = sum((lam[i] * V[i] for i in indices))
        faces = [(u, v)]
        for t, s, ct in chain:
            pl = sum((lam[i] * ct[i] for i in indices))
            if sum(ct) == 1:
                faces.extend(((u + t * z, v - s * z) for z in range(1, pl)))
            u += pl * t
            v -= pl * s
            faces.append((u, v))
        loss = [max((L[h + a] - b for a, b in faces)) for h in range(r + 1)]
        cuts = [(h, x) for h, x in enumerate(loss) if not h or x != loss[h - 1]]
        for a in itertools.product(*(range(U[i], ds[i] + 1 - V[i]) for i in indices)):
            full = tuple((int(a[i] + V[i] == ds[i]) for i in indices))
            if zero and a[j] + V[j] == ds[j] - 1:
                continue
            cc = (
                tuple(
                    (
                        a[i] * (a[k] - (i == k)) + z
                        for (i, k), z in zip(pairs, charges, strict=True)
                    )
                )
                + full
            )
            if j >= 0:
                cc += (0 if zero else full[j] * a[j],)
            x = sum((t * y for t, y in zip(lam, a, strict=True)))
            rows.update(((x + h + r - loss0, h, cc) for h, loss0 in cuts))
    return rows


@cache
def local_prices(r, p, j, zero, co):
    lam, ds, pairs = params(p)
    require(all((type(x) is int and x >= 0 for x in co)), "exact arithmetic condition")
    require(j == -1 or (0 <= j < len(ds) and ds[j] >= 2), "exact arithmetic condition")
    require(
        len(co) == len(pairs) + len(ds) + int(j >= 0) + 1, "exact arithmetic condition"
    )
    H = co[-1]
    prices = list(co[len(pairs) : len(pairs) + len(ds)])
    bill = (N - A + D) * sum(prices)
    for (i, k), v in zip(pairs, co):
        bill += D * ds[i] * (ds[k] - (i == k)) * v
        prices[i] += (ds[k] - (i == k)) * v
        prices[k] += (ds[i] - (i == k)) * v
    if j >= 0:
        bill += D * ds[j] * co[-2]
        prices[j] += ds[j] * co[-2]
    require(
        all(
            (
                v <= H * shift_variable
                for v, shift_variable in zip(prices, lam, strict=True)
            )
        ),
        "exact arithmetic condition",
    )
    best = {}
    for g, h, cc in states(r, p, j, zero):
        charge = h * H + sum((v * t for v, t in zip(cc, co[:-1], strict=True)))
        best[g] = min(best.get(g, charge), charge)
    return (bill, best)


def independent(basis, row):
    """Eliminate over the integers, checking all scalars used as units."""
    while row:
        i = min(row)
        if i not in basis:
            require(0 < abs(row[i]) < 2**200, "exact arithmetic condition")
            basis[i] = row
            return True
        other = basis[i]
        a, b = (other[i], row[i])
        g = gcd(a, b)
        require(0 < abs(a // g) < 2**200, "exact arithmetic condition")
        if a != g:
            row = {k: a // g * v for k, v in row.items()}
        for k, v in other.items():
            value = row.get(k, 0) - v * (b // g)
            if value:
                row[k] = value
            else:
                row.pop(k, None)
        if row:
            h = gcd(*row.values())
            require(0 < h < 2**200, "exact arithmetic condition")
            if h > 1:
                row = {k: v // h for k, v in row.items()}
    return False


def weight(e):
    return sum((i * x for i, x in enumerate(e, 1)))


def expand(e):
    """Expand V^e in H with H_0 = 1."""
    letters = [range(i + 1) for i, x in enumerate(e, 1) for _ in range(x)]
    return Counter(
        (tuple((term.count(i) for i in range(1, 5))) for term in product(*letters))
    )


@cache
def dimensions(W, V, c, H=None, k=101):
    box = [(0, V), (0, W), (0, W), (0, W), (0, c), (1, max(V, W, 1))]
    cuts = [t - V, p - W] + ([] if H is None else [3 * t + 2 * x - H])
    return tuple(fc.count(box, cuts + [shift_variable - z], k) for z in (1, t, p))


@cache
def rank(order, W, V, c, H=None, k=101):
    if order <= 0:
        return 0
    return fc.rank(order, W, V, c, () if H is None else ((3, 2, H),), k)[2]


def source(sp, hits, k=101):
    m, W, V, c, H = sp
    Z, P, U = dimensions(W, V, c, H, k)
    R = rank(m, W, V, c, H, k)
    return Z, P, U, R, m * hits * Z - D * P + U - N * R


def mass(sp, d, w, grade, k=101):
    _, W, V, c, H = sp
    box = [
        (0, V),
        (0, W),
        (0, W),
        (0, W),
        (0, c),
        (1, min(V // d, W // w, c, H // grade)),
    ]
    return fc.count(
        box,
        [
            t + d * shift_variable - V,
            p + w * shift_variable - W,
            r + shift_variable - c,
            3 * t + 2 * x + grade * shift_variable - H,
        ],
        k,
    )


def phi(d, w, V, W):
    return F(fc.phi288(max(d, w + 1), w + 1, d, w, V, W), 288)


def charge(d, w, V, W):
    return ceil(F(8, 3) * (D + 81) ** 3 * phi(d, w, V, W))


def source_guards(sp, hits):
    m, W, V, c, H = sp
    require(0 < 4 * c <= W <= V < D + 1 - 2600 and H >= 3 * V, "source caps")
    require(
        m * N + 5 < BUDGET and 6 * hits >= N and 10 * (hits - D - 1) >= N,
        "geometry guards",
    )


def primary(w, d, grade, sp, scope):
    source_guards(sp, A)
    a = fc.comparison(sp, A, d, w, grade, 1, 3, 101)
    require(
        a == fc.comparison(sp, A, d, w, grade, 1, 3, 100003), "primary specializations"
    )
    cost = max(charge(dd, ww, sp[2], sp[1]) for ww, dd in scope)
    require(a[-1] > 0 and cost < REMAINING, ("primary", w, d, grade, a[-1], cost))
    record = {
        "w": w,
        "d": d,
        "grade": grade,
        "support": sp,
        "Z": a[0],
        "P": a[1],
        "U": a[2],
        "rank": a[3],
        "surplus": a[4],
        "mass": a[5],
        "charge": cost,
        "margin": a[-1],
    }
    print("primary", w, d, grade, a[-1], cost, flush=True)
    return record


def affine(q, w, d, sp=(140000, 120492, 188109, 24727), jj=24, rho=1842, k=101):
    m, W, V, c = sp
    b = m + jj * rho
    require(
        4 * c <= W <= V < D + 1 - 2600 and 4 * (c - q) <= W - w <= V - d,
        "affine source caps",
    )
    require((rho + 1) * (d + w) < b and b * N + 5 < BUDGET, "affine positive orders")
    Z, T, U = dimensions(W, V, c, None, k)
    Y, tt, uu = dimensions(W - w, V - d, c - q, None, k)
    z = Z - Y
    require(0 < rho * z < Y, "affine nonnegative height coefficient")
    delta = d * D - w
    left = (A * b - rho * (delta + G)) * z - D * (T - tt) + U - uu + delta * Y
    debits = [
        N
        * (
            rank(b - rho * g, W, V, c, None, k)
            - rank(b - (rho + 1) * g, W - w, V - d, c - q, None, k)
        )
        for g in range(d + w + 1)
    ]
    worst = max(debits)
    floor = (left - worst) // ((b - rho) * z)
    require(floor > 0, ("affine comparison", q, w, d, floor))
    cost = charge(d, w, V, W)
    require(cost < REMAINING, "affine regular graph charge")
    return {
        "q": q,
        "w": w,
        "d": d,
        "support": sp,
        "j": jj,
        "rho": rho,
        "Z": Z,
        "Y": Y,
        "height_coefficient": Y - rho * z,
        "surplus": left - worst,
        "worst_contacts": [g for g, v in enumerate(debits) if v == worst],
        "margin": floor,
        "charge": cost,
    }


def moment_bank(early=False):
    bank = {}
    names = (
        ("nine_ranges", "signed_7225", "higher_7224", "higher_weights")
        if early
        else ("signed_7225", "higher_7224")
    )
    for name in names:
        obj = read(name)
        for r, part, co in obj if isinstance(obj, list) else obj["moment"]:
            bank[r, tuple(part)] = co
    return bank
