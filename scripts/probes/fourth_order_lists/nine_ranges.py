"""Exact checks for the weight-nine comparison in nine-ranges.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: nine_ranges.py")


import itertools
import json
import math
from collections import Counter
from fractions import Fraction as F
from functools import cache
from pathlib import Path
from types import SimpleNamespace

if __package__:
    from . import eliminant_population as ep
    from . import nine_moment_half as nm
    from . import weighted_curvature as wc
    from .graded_hit_orders import length, weight
else:
    import eliminant_population as ep
    import nine_moment_half as nm
    import weighted_curvature as wc
    from graded_hit_orders import length, weight

N, A, D = ep.N, ep.A, ep.D
alpha = F(A, N)
M = 10**9
G = A - D + 4
k = D + 1
BANDS = nm.BANDS
SPEC = (320000, 235968, 429120, 43904, 1510720)
m, W, v, c, C = SPEC
COST = 14850062631570099135919586964409548820
SECTIONS = ((8, 2), (10, 3), (11, 4), (14, 6), (19, 14), (23, 59))


def parts(m, low=1):
    if m == 0:
        yield ()
    for t in range(low, m // 2 + 1):
        for d in range(2, m // t + 1):
            for x in parts(m - t * d, t + 1):
                yield (t,) * d + x


def params(part):
    groups = Counter(part)
    lam = tuple(groups)
    ds = tuple(groups.values())
    I = range(len(ds))
    pairs = tuple((i, j) for i in I for j in I if i <= j)
    return lam, ds, pairs


@cache
def slopes(d, low=F(0)):
    yield_list = [()]
    for t in range(2, d + 1):
        for u in range(1, t):
            if math.gcd(u, t) != 1 or u * (low.denominator) < t * low.numerator:
                continue
            for tail in slopes(d - t, F(u, t)):
                yield_list.append(((u, t - u),) + tail)
    return yield_list


@cache
def dot(a, b):
    return sum(min(x * v, u * y) for x, y in a for u, v in b)


def configs(ds, pairs):
    for f in itertools.product(*(slopes(d) for d in ds)):
        U = tuple(sum(u for u, v in fs) for fs in f)
        V = tuple(sum(v for u, v in fs) for fs in f)
        charges = [dot(f[i], f[j]) for i, j in pairs]
        chain = []
        for u, v in sorted(set(sum(f, ())), key=lambda a: F(*a)):
            counts = [fs.count((u, v)) for fs in f]
            chain.append((u, v, counts))
        yield U, V, charges, chain


def data(r, part):
    """Prune by equal loss runs and coordinatewise dominance at fixed (g,h,a)."""
    lam, ds, pairs = params(part)
    L = BANDS[r] + (0,) * (1 + sum(part))
    n = len(ds)
    I = range(n)
    rows = {}
    for U, V, c, chain in configs(ds, pairs):
        u = 0
        v = sum(lam[i] * V[i] for i in I)
        faces = [(u, v)]
        for t, s, ct in chain:
            pl = sum(lam[i] * ct[i] for i in I)
            if sum(ct) == 1:
                faces.extend((u + t * z, v - s * z) for z in range(1, pl))
            u += pl * t
            v -= pl * s
            faces.append((u, v))
        loss = [max(L[h + a] - b for a, b in faces) for h in range(r + 1)]
        cuts = [(h, x) for h, x in enumerate(loss) if not h or x != loss[h - 1]]
        for a in itertools.product(*(range(U[i], ds[i] + 1 - V[i]) for i in I)):
            x = sum(a[i] * lam[i] for i in I)
            cc = tuple(a[i] * (a[j] - (i == j)) + z for (i, j), z in zip(pairs, c))
            for h, loss0 in cuts:
                g = x + h + r - loss0
                key = g, h, a
                cur = rows.setdefault(key, [])
                if n == 1:
                    if not cur or cur[0] > cc:
                        cur[:] = [cc]
                elif not any(all(v <= w for v, w in zip(k, cc)) for k in cur):
                    cur[:] = [k for k in cur if not all(v <= w for v, w in zip(cc, k))]
                    cur.append(cc)
    return [(g, h, c, a) for (g, h, a), cs in rows.items() for c in cs]


def setup(sp, steps=8):
    m, W, v, c, C = sp
    Z, T, U = ep.hl.dimensions(SimpleNamespace(W=W, v=v, c=c), ((3, 2, C),))
    R = ep.hl.rank(m, W, v, c, ((3, 2, C),), k=100003)[2]
    S = m * A * Z - D * T + U - N * R
    with wc.parameters(A):
        wc.support(sp)
        assert wc.p.source(sp) == (Z, R, S)
    box = [(0, 0), (0, W), (0, W), (0, W), (0, c), (0, 0)]
    P = wc.h.tc.count(box, [weight - W])
    H = (C - 3 * v) // 2
    X = [
        min(H, (v + 3 * H - m - m * i * (N - A) // (N * steps) - 1) // 4)
        for i in range(1, steps + 1)
    ]
    for i, x in enumerate(X, 1):
        assert x <= H and v + 3 * H - 4 * x > m + m * i * (1 - alpha) / steps
    counts = [wc.h.tc.count(box, [weight - W, length - x]) for x in X]
    J = F(9 * P, 7) - F(2, 7) * sum(
        F((2 * steps - 2 * i + 1) * s, steps**2) for i, s in enumerate(counts, 1)
    )
    K = 3 * P - 2 * counts[-1]
    ell = round(Z / J)
    assert 0 < ell <= m and m + ell < ep.BUDGET
    assert (J, K, ell) == (F(48212266267941704879, 8), 12202524895087203112, 289547)
    print(
        "support, jets, surplus, rank, thresholds, counts, J, K, scale",
        sp,
        Z,
        S,
        R,
        X,
        counts,
        J,
        K,
        ell,
        flush=True,
    )
    return Z, S, J, K, ell


@cache
def mass(d, mu, q=1):
    last = min(v // d, W // 9, c // q, C // mu)
    b, i, j, a, r, l = (ep.hl.LinearForm(e + (0,)) for e in ep.hl.I)
    x = i + j + a + r
    t = x + b
    box = [(0, v), (0, W), (0, W), (0, W), (0, c), (1, last)]
    cuts = [
        t + l * d - v,
        i + 2 * j + 3 * a + 4 * r + 9 * l - W,
        r + l * q - c,
        3 * t + 2 * x + mu * l - C,
    ]
    v1 = ep.hl.count(box, cuts, k=100003)
    assert v1 == ep.hl.count(box, cuts, k=100019)
    return v1


def row(r, part, coeff, states):
    lam, ds, pairs = params(part)
    c0, s, q, *y = coeff
    assert all(type(x) == int and (i == 1 or x >= 0) for i, x in enumerate(coeff))
    z, b = y[: len(pairs)], y[len(pairs) :]
    assert len(b) == len(ds)
    bill = c0 * N + s * A + q * alpha**2 * N
    price = b[:]
    for (i, j), a in zip(pairs, z):
        bill += a * ds[i] * (ds[j] - (i == j)) * D
        price[i] += a * (ds[j] - (i == j))
        price[j] += a * (ds[i] - (i == j))
    bill += sum(x * y * D for x, y in zip(b, ds))
    assert all(p <= l * M for p, l in zip(price, lam))
    nstates = 0
    for g, h, cs, aa in states:
        I = c0 + M * h + sum(x * y for x, y in zip(z, cs, strict=True))
        T = s - M * g + sum(x * y for x, y in zip(b, aa, strict=True))
        assert (
            I >= 0 and I + T + q >= 0 and (T >= 0 or T <= -2 * q or T * T <= 4 * q * I)
        ), (r, part, coeff, g, h, cs, aa)
        nstates += 1
    B = (r + sum(part) - 1) * D + A - 5 - bill / M
    return B, F(q, M), nstates


def schedule(source, B, q, L, safety=10000):
    Z, S, J, K, ell = source
    U = G - S // L + safety
    assert U < G and q > 0
    if U <= 0:
        return [(0, 0, None, (S - G * L) // (m * Z))]
    rows = [(0, U, None, (S - (G - U) * L) // (m * Z))]
    while U > 0 and len(rows) < 59:
        t = min(60000, ((B - U - safety) * 10**7) // (N * q))
        if t <= 0:
            return []
        V0 = F(t, 10**7)
        assert V0 <= F(1, 144)
        cutoff = (m - 1) * A + int(N * ell * V0)
        debit = N * (J * ell**2 * V0 / 2 + F(K * ell, 12))
        old = U
        T = S + (cutoff - m * A) * Z - debit
        U = max(0, G - T // L + safety)
        if U >= old:
            return []
        assert T > (G - U) * L and B - N * q * V0 > old
        rows.append((t, U, int(B - N * q * V0 - old), (T - (G - U) * L) // (m * Z)))
    return rows if U == 0 else []


def default(part, states):
    """Use the full height allowance on each individual discriminant."""
    lam, ds, pairs = params(part)
    z = [M * lam[i] // (2 * (ds[i] - 1)) if i == j else 0 for i, j in pairs]
    by_order = {}
    for g, h, cs, _ in states:
        debit = h * M + sum(i * j for i, j in zip(z, cs, strict=True))
        by_order[g] = min(by_order.get(g, debit), debit)
    q = 29 * M

    def price(i):
        s = i * M // 100

        def need(g):
            a = M * g - s
            return 0 if a <= 0 else a - q if a >= 2 * q else -(-a * a // (4 * q))

        intercept = max(need(g) - y for g, y in by_order.items())
        return N * intercept + A * s, intercept, s

    lo, hi = -6000, 1000
    while lo < hi:
        mid = (lo + hi) // 2
        if price(mid)[0] < price(mid + 1)[0]:
            hi = mid
        else:
            lo = mid + 1
    _, intercept, s = price(lo)
    return [intercept, s, q, *z, *([0] * len(ds))]


BOARDS = {
    2: (50000, 40466, 66434, 8022),
    3: (50000, 42013, 67994, 8482),
    5: (100000, 89574, 137610, 20121),
}


@cache
def profile(d, q, i):
    m, W, v, c = BOARDS[i]
    assert m > d + 9 and W <= SPEC[1] and v <= SPEC[2]

    def counts(W, v, c):
        assert 0 < 4 * c <= W < v
        Z, T, U = ep.hl.dimensions(SimpleNamespace(W=W, v=v, c=c))
        R = ep.hl.rank(m, W, v, c, k=100003)[2]
        return Z, T, U, R

    Z, T, U, R = counts(W, v, c)
    Y, t, u, r = counts(W - 9, v - d, c - q)
    F0 = m * A * (Z - Y) - D * (T - t) + U - u + (d * D - 9) * Y - N * (R - r)
    z = r - ep.hl.rank(m - 1, W - 9, v - d, c - q, k=100003)[2]
    return F0, Y, z


def signed(d, q, r, p, states, i, co):
    lam, ds, pairs = params(p)
    U, Y, z = profile(d, q, i)
    assert 0 < z < Y
    low = d - r - sum(p)
    assert (
        low >= 0
        and len(co) == len(pairs) + 2
        and all(type(x) == int and x >= 0 for x in co)
    )
    b, *cost, H = co
    assert H <= M and H * Y >= M * z
    bill = N * b + low * D * H
    prices = [0] * len(lam)
    for (j, k), val in zip(pairs, cost):
        bill += D * ds[j] * (ds[k] - (j == k)) * val
        prices[j] += (ds[k] - (j == k)) * val
        prices[k] += (ds[j] - (j == k)) * val
    assert all(val <= H * x for val, x in zip(prices, lam))
    count = 0
    for g, h, cs, _ in states:
        assert (
            b + sum(v * x for v, x in zip(cost, cs, strict=True)) + H * h
        ) * Y >= M * z * g
        count += 1
    return (M * U - Y * bill) // (M * Y), count


def cost(d, q):
    assert q in (1, 2) and 3 <= d <= 23
    count = next(n for end, n in SECTIONS if d <= end)
    return math.ceil(count * q * (k + 80) ** 3 * ep.phi(max(d, 10), 9, v, W)) + d - 3


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert (N, A, D, G) == (2**30, 722000000, 2**29 - 1, 185129093)
    assert 6 * A >= N and 10 * (A - k) >= N and 10000 < k and k + 1300 < ep.BUDGET
    assert max(v, W) < k - 2600
    nm.bands(2)
    source = setup(SPEC)
    certs = json.loads(Path(__file__).with_suffix(".json").read_text())
    moment = {(r, tuple(p)): co for r, p, co in certs["moment"]}
    extra = {(d, q, r, tuple(p)): (i, co) for d, q, r, p, i, co in certs["signed"]}
    assert len(moment) == len(certs["moment"]) and len(extra) == len(certs["signed"])
    print("extra moment prices, signed", len(moment), len(extra), flush=True)
    checks = total = 0
    unresolved = []
    largest = 0
    minimum = gap = 10**10
    for d in range(3, 24):
        for r in range(3, min(9, d) + 1):
            for p in parts(d - r):
                states = data(r, p)
                co = moment.pop((r, p), None)
                B, Q, count = row(
                    r, p, co if co is not None else default(p, states), states
                )
                checks += count
                total += 1
                sc = schedule(source, B, Q, mass(d, 3 * d + 2 * r))
                if not sc:
                    unresolved.append((r, p, states))
                    continue
                largest = max(largest, len(sc))
                minimum = min(minimum, *(x[3] for x in sc))
                gap = min([gap] + [x[2] for x in sc if x[2] is not None])
        assert largest == next(n for end, n in SECTIONS if d <= end)
        print(
            "retained degree, partitions, states, cumulative maximum sections",
            d,
            total,
            checks,
            largest,
            flush=True,
        )
    assert len(unresolved) == 8 and not moment and (total, checks) == (1321, 364764)
    assert 0 < largest <= 59 and min(minimum, gap) > 0
    print("minimum normalized interpolation and moment floors", minimum, gap)
    # For each unsolved retained partition put back all possible singleton groups.
    for d in (22, 23):
        tests = []
        for r, p, states in unresolved:
            retained = r + sum(p)
            left = d - retained
            if left < 0:
                continue
            assert retained >= 22 and left <= 1 and 1 in p
            # The only possible singleton would have multiplicity 1, already used.
            for q in (1, 2):
                tests.append(signed(d, q, r, p, states, *extra.pop((d, q, r, p))))
        assert (len(tests), sum(y for _, y in tests), min(x for x, _ in tests)) == {
            22: (4, 3144, 21893075),
            23: (16, 10868, 1368047),
        }[d]
        print(
            "signed degree, rows, states, minimum",
            d,
            len(tests),
            sum(y for _, y in tests),
            min(x for x, _ in tests),
        )
    assert not extra
    assert max(cost(d, q) for d in range(3, 24) for q in (1, 2)) == COST < ep.BUDGET
    print("maximum charge", COST)
    return COST


if __name__ == "__main__":
    verify()
