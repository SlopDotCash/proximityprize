"""Replay shortened-seven.md using the mixed rank recurrence from shortened-five.md."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: probe_shortened_seven.py")

from fractions import Fraction as F
from math import ceil

if __package__:
    from .probe_shortened_five import B, N, P, data, rank, vol
else:
    from probe_shortened_five import B, N, P, data, rank, vol

C = 43


def jet_price(R, j, b, U, V):
    """Price per graph degree including the two common proper sections."""
    L = R - 1 - j
    J = C * L
    if b < 3:
        return J**b
    assert 1 <= U <= 6 and 17 <= L <= 99
    M = 2 * L - U + 1
    t = ceil(F(4 * L, 41))
    assert M >= 1 and V >= C
    assert 1 <= t and L + 1 <= 2 * L <= 2 * L + t - 1 <= J and 2 * L + t <= 500
    assert 2 * L * (2 * L + t) <= J * t
    assert 2 * L * (2 * L + t - 1) * (2 * L + t) <= J**2
    return F(2 * L + 1, M) * J ** (b - 1)


def count(R, s, V, W, auW, auV, cw, pw):
    # cw, pw first certified weight in auxiliary and primary
    def cost(j, W, term=False):
        J = (R - 1 - j) * C
        if j == 0:
            return F(V)
        a = vol(j, V, W + 1)
        reg = (j + 1) * jet_price(R, j, j, 1, V) * a
        if term:
            return reg
        sing = j * jet_price(R, j, j - 1, 1, V) * a
        extra = sum((i + 1) * J**i for i in range(j - 1)) * a
        return sing + extra + (reg if j != s else 0)

    lead = sum(cost(j, W) for j in range(s))
    sing = cost(s, W)
    term = cost(s, cw - 1, True)

    def deleted(a, u, ww):
        G = max(a + 1, (ww + u - 1) // u)
        return u * vol(s, V, G) * s * jet_price(R, s, s - 1, u, V)

    price = [0] * s + [
        min(deleted(a, u, auW) for u in range((auV + V - 1) // V, 7))
        for a in range(s, W + 1)
    ]
    pprice = [0] * s + [
        min(deleted(a, u, W) for u in range(1, 7)) for a in range(s, W + 1)
    ]
    price = list(map(ceil, price))
    pprice = list(map(ceil, pprice))
    term = ceil(term)
    best = [0] * s
    for w in range(s, W + 1):
        pr = price if w < pw else pprice
        best.append(
            term if w < cw else max(best[w - a] + pr[a] for a in range(s, w + 1))
        )
    return lead, sing, term, max(best)


s = 7
spec = [
    (25, 1345331, 1342904, 280, 1368, 2885),
    (32, 1336804, 1334393, 224, 1104, 2320),
    (40, 1328410, 1326012, 192, 917, 2008),
    (50, 1319025, 1316651, 160, 774, 1686),
    (64, 1307471, 1305094, 136, 645, 1435),
    (80, 1295186, 1292826, 120, 547, 1282),
    (100, 1281958, 1279608, 104, 468, 1117),
]

assert P // 2**128 == B
assert N == 2**30 - (2**29 - 1)
assert 10**4 * 3000**8 * 500**2 * 100**7 < P
assert s == 7 and len(spec) == 7


def cross_check():
    # Independently enumerate small order-seven supports and local savings.
    w = 21
    tab = data(s, w, 16)

    def tuples(i, r):
        if i > s:
            yield ()
            return
        for e in range(1 + r // i):
            for tail in tuples(i + 1, r - i * e):
                yield (e,) + tail

    for b in [7, 13, 21]:
        p, x, y, _ = tab
        es = list(tuples(1, b))
        assert (p[b], x[b], y[b]) == (
            len(es),
            sum(map(sum, es)),
            sum(sum(e) ** 2 for e in es),
        )
        for m in (5, 10, 16):
            cost = 0
            for e in es:
                z = b - sum(i * t for i, t in enumerate(e, 1))
                for ell in range(m):
                    best = 0
                    for gain in range(1, m - ell + 1):
                        r = gain
                        heads = []
                        for i, ei in enumerate(e):
                            a = max(0, (r + s - i - 1) // (s - i))
                            heads.append(a)
                            r -= a + ei
                        if heads[0] <= ell and sum(heads) <= z:
                            best = gain
                    cost += m - ell - best
            assert cost == rank(s, m, b, tab)


def parameters(m, b, v, tab):
    p, x, y, _ = tab
    assert v >= b + m - 1 and m <= 350 and b <= 1710
    Z = (v + 1) * p[b] - x[b]
    T = (v * (v + 1) * p[b] + x[b] - y[b]) // 2
    A = rank(s, m, b, tab)
    assert T + A > m * Z
    return Z, T, A


def first_weight(m, b, v, E, g, tab):
    Z, T, A = parameters(m, b, v, tab)
    surplus = m * (g + E) * Z - E * T - (N + E) * A
    assert surplus > 0
    p, x, _, _ = tab

    def enough(w):
        return g * sum((v + 1) * p[q] - x[q] for q in range(b - w, -1, -w)) < surplus

    low, high = 0, b + 1
    while low + 1 < high:
        mid = (low + high) // 2
        if enough(mid):
            high = mid
        else:
            low = mid
    assert enough(high) and (high == 1 or not enough(high - 1))
    return high, surplus


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cross_check()
    tab = data(s, 1710, 350)
    totals = []
    for R, E, E2, m, W, V in spec:
        assert 25 <= R <= 100 and 43 <= V <= 3000 and s <= W < V
        aux = (5 * m // 4, 5 * W // 4, 5 * V // 4)
        _, ww, vv = aux
        bounds = []
        Z, T, A = parameters(m, W, V, tab)
        for g in (12583044, 12571044):
            assert N < C * g and g + (2**29 - 1) in (549453955, 549441955)
            e = (m * g * Z - N * A - 1) // (T + A - m * Z)
            assert m * g * Z - N * A - (e + 1) * (T + A - m * Z) <= 0
            assert e == (E if g == 12583044 else E2)
            assert R <= e < P
            pw, sp = first_weight(m, W, V, e, g, tab)
            cw, sa = first_weight(*aux, e, g, tab)
            assert s < cw <= pw <= W
            bounds.append((cw, pw))
            print("R", R, "g", g, "E", e, "cw", cw, "pw", pw, "surpluses", sp, sa)
        cw = max(h for h, k in bounds)
        pw = max(k for h, k in bounds)
        lead, sing, terminal, regular = count(R, s, V, W, ww, vv, cw, pw)
        assert type(lead) is F and type(sing) is F and type(regular) is int
        total = ceil(lead + sing + regular)
        print(
            "lead",
            ceil(lead),
            "sing",
            ceil(sing),
            "terminal",
            terminal,
            "regular",
            regular,
            "total",
            total,
            "slack",
            B - total,
        )
        totals.append(total)

    assert max(totals) == 149434088182005743450470237499834562951 < B
    assert B - max(totals) == 4661099439952912978351917027066961534
    return max(totals)


if __name__ == "__main__":
    verify()
