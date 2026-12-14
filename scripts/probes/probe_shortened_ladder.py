"""Exact replay of the dimension-free list estimates in shortened-ladder.md."""
if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: probe_shortened_ladder.py")

from fractions import Fraction as F
from functools import cache
from math import ceil, factorial

if __package__:
    from .fourth_order_lists.all_order_rank import local_rank
    from .probe_shortened_five import B, N, P, data, rank, vol
else:
    from fourth_order_lists.all_order_rank import local_rank
    from probe_shortened_five import B, N, P, data, rank, vol

g = 12583044


def need(a, d, C0):
    if d == 1:
        return a if a <= C0 else None
    return max((a + d - 1) // d, (a - C0 + d - 2) // (d - 1))


def capped(s, m, b, cap):
    # Fix exponent of slot s. Each suffix table has this exponent removed.
    p, x, y, _ = data(s - 1, b, 1)
    Z = X = Y = R = 0
    for j in range(1 + min(cap, b // s)):
        w = b - s * j
        C0 = cap - j
        Z += p[w]
        X += x[w] + j * p[w]
        Y += y[w] + 2 * j * x[w] + j * j * p[w]
        h = [[1] * (w + 1)]
        for i in range(s, 0, -1):
            d = s + 1 - i
            row = h[0][:]
            if i < s:
                for q in range(i, w + 1):
                    row[q] += row[q - i]
            out = [row]
            prev = 0
            for a in range(1, 1 + m * d // s):
                n = need(a, d, C0)
                if n is None:
                    out.append([0] * (w + 1))
                    continue
                if a - n > prev:
                    prev += 1
                    row = [
                        b0 + b1
                        for b0, b1 in zip(
                            h[prev], ([0] * i + row)[: w + 1], strict=True
                        )
                    ]
                assert prev == a - n
                out.append(([0] * n + row)[: w + 1])
            h = out
        assert h[0][w] == p[w]
        R += m * (m + 1) // 2 * p[w] - sum(
            max(0, m + 1 - a - need(a, s, C0)) * h[a][w] for a in range(1, m + 1)
        )
    return Z, X, Y, R


def cross():
    for s in (5, 6):
        for b in (6, 10, 13):
            for cap in range(b // s + 1):
                for m in (4, 8):
                    assert capped(s, m, b, cap)[-1] == local_rank(
                        s, m, b + m - 1, b, cap
                    )


def vertices(V, G, c):
    """Scaled vertices, allowing duplicates if the last cap is zero."""
    assert V > G > 5 * c >= 0
    for z in (0, 60 * c):
        for i in range(5):
            positive = [0] * 4
            if i:
                positive[i - 1], rem = divmod(60 * G - 5 * z, i)
                assert rem == 0
            for value in (0, 60 * V - sum(positive) - z):
                yield (value, *positive, z)


def slacks(vertex, V, G, c):
    return (
        *vertex,
        60 * V - sum(vertex),
        60 * G - sum(i * x for i, x in enumerate(vertex)),
        60 * c - vertex[-1],
    )


def chart_checks(V, a, c):
    """Every active constraint at a vertex stays active at its partner."""
    base = (V, a - 4, c)
    shifted = [(V, a - 5 * i, c - i) for i in range(c + 1)]
    next_cap = (V, a + 1, c + 1)
    for direction in shifted[1:]:
        for v, u in zip(vertices(*base), vertices(*direction), strict=True):
            for x, y in zip(slacks(v, *base), slacks(u, *direction), strict=True):
                assert min(x, y) >= 0 and (x or not y)
    for j in range(1, c):
        for i in range(1, j + 1):
            for r in range(3):
                assert (
                    shifted[j + 1][r] + (j - i + 1) * next_cap[r] + (i - 1) * base[r]
                    == shifted[i][r] + j * base[r]
                )


def bound(table, E, m0, W, V, c, tight_caps=False):
    p, x, y, _ = table
    k = E + 1
    C = 43
    L = k + 4900
    M = k + 224900
    assert B == P // 2**128 and g + 2**29 - 1 == 549453955
    assert N < C * g and C**4 <= k * 4 and 6000 * V**6 * M**5 < P
    for b, n in [(4, 110000), (3, 2300), (2, 55), (1, 2)]:
        assert ((k if b == 4 else M) + 2 * n) * C ** (b - 1) <= n * k
    assert (1000 + 2 * 500000) * C**3 <= 500000 * k and 2 * 500000 + 1000 < k
    assert 2 * (2300 + 55 + 2) < L - k and L + 2 * 110000 == M
    profiles = [(m0, W, V), (78, 290, 995), (540, 1980, 6702)]
    if tight_caps:
        for a in range(200, W + 1):
            chart_checks(V, a, c)
    sur = []
    print("Endpoint", E, "profiles", profiles, "cap", c)
    for i, (m, b, v) in enumerate(profiles):
        if not i:
            pp, xx, yy, A = capped(5, m, b, c)
        else:
            pp, xx, yy, A = p[b], x[b], y[b], rank(5, m, b, table)
        assert v >= b + m - 1
        Z = (v + 1) * pp - xx
        T = (v * (v + 1) * pp + xx - yy) // 2
        sur.append(m * (E + g) * Z - E * T - (N + E) * A)
        print("Z,T,A,S", Z, T, A, sur[-1])
        assert sur[-1] > 0

    @cache
    def ok(i, w, h=1, d=0):
        _m, b, v = profiles[i]
        loss = 0
        for j in range(1, b // w + 1):
            q, r = b - j * w, v - j * d
            if r < 0:
                break
            loss += (r + 1) * p[q] - (x[q] if r >= q else 0)
        return sur[i] > h * g * loss

    reg = F(65, 24) * L**4
    J = sum((i + 1) * (C * k) ** i for i in range(4))
    bd = F(8, 3) * (C * k) ** 3 + 3 * (C * k) ** 2 + 2 * C * k + 1
    lead = ceil(
        vol(4, V, W + 1) * ((reg if tight_caps else 5 * L**4) + J)
        + vol(3, V, W + 1) * J
    )

    @cache
    def cost(i, a, allroots):
        _m, b, v = profiles[i]
        if tight_caps and i == 0 and a >= 200:
            G = a - 4
            assert V > W >= a and G > 5 * c and c >= 1
            A = vol(5, V, G) - vol(5, V - c, G - 5 * c)
            assert 1 <= F(a, G) <= 2 and 1 <= F(W, G) <= 2
            return ceil(F(a * W, G * G) * A * (reg + bd * allroots))
        G = a + 1
        A = vol(5, V, G)
        if i == 0 and G >= 5 * (c + 2):
            A -= vol(5, V - c - 1, G - 5 * (c + 1))
        u = max(F(v, V), F(b, G))
        assert 1 <= u <= 1000
        return ceil(u * A * (reg + bd * allroots))

    terminals = {}

    def stop(w):
        if ok(2, w):
            return 0
        d = max([0] + [i for i in range(1, V + 1) if not ok(2, w, d=i)])
        if not d:
            return 0
        D = max(w + 1, d)
        q = min(6, w // 5)
        s = sum(F(1, factorial(j)) for j in range(q))
        result = ceil(s * vol(5, D, w + 1) * max(k * M**4, F(k**4 * C**5, D)))
        terminals[w] = d
        return result

    # Separate regular roots from the price allowing all roots, including singular ones.
    P0 = [0] * 5
    P1 = [0] * 5
    for w in range(5, W + 1):
        i = next((i for i in range(3) if ok(i, w)), 2)
        P0.append(
            max(stop(w), max(cost(i, a, False) + P0[w - a] for a in range(5, w + 1)))
        )
        opts = [ceil(vol(5, V, w + 1) * (reg + bd)) + P0[w]]
        for j in range(3):
            if ok(j, w, min(c, w // 5)):
                opts.append(max(cost(j, a, True) + P1[w - a] for a in range(5, w + 1)))
        P1.append(min(opts))
    assert set(terminals) == set(range(5, 18))
    print("terminals", terminals)
    print(
        "lead",
        lead,
        "deletion",
        max(P1),
        "total",
        lead + max(P1),
        "slack",
        B - lead - max(P1),
    )
    print(
        "thresholds",
        *[
            next((w for w in range(5, W + 1) if ok(i, w, min(w // 5, c))), None)
            for i in range(3)
        ],
    )
    return lead + max(P1)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cross()
    table = data(5, 1980, 540)
    total = bound(table, 1065000, 66, 255, 840, 23)
    assert total == 153118201364697665036503806074548884253 < B
    assert B - total == 976986257260991392318348452352640232
    second = bound(table, 1065050, 67, 255, 851, 22)
    assert second == 154070372226735076212573363704267477394 < B
    third = bound(table, 1066275, 71, 257, 902, 20, tight_caps=True)
    assert third == 154003026513784929254058764935142527816 < B
    assert B - third == 92161108173727174763389591758996669
    return total, second, third


if __name__ == "__main__":
    verify()
