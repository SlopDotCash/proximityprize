"""Replay the shared-divisor bound in shortened-five.md with exact arithmetic."""

if __name__ == "__main__":
    import sys as _sys
    if len(_sys.argv) > 1:
        _sys.exit("usage: probe_shortened_five.py")


from fractions import Fraction as F
from math import ceil, factorial

N = 2**29 + 1
B = 154095187621958656428822154526901524485


def data(s, W, m):
    """Tabulate derivative counts, their moments and feasible gains by weight."""
    # Slack included. p,x,y are counts and first two moments of sum e_i.
    p = [1] * (W + 1)
    x = [0] * (W + 1)
    y = [0] * (W + 1)
    for i in range(1, s + 1):
        for q in range(i, W + 1):
            y[q] += y[q - i] + 2 * x[q - i] + p[q - i]
            x[q] += x[q - i] + p[q - i]
            p[q] += p[q - i]
    # h[a][w] counts exponent vectors in suffix i with gain at least a.
    h = [[1] * (W + 1)]
    for i in range(s, 0, -1):
        d = s + 1 - i
        h0 = h[0][:]
        for j in range(i, W + 1):
            h0[j] += h0[j - i]
        z = [h0]
        series = h0
        prev = 0
        for a in range(1, 1 + m * d // s):
            b = (a + d - 1) // d
            if a - b > prev:
                prev += 1
                assert prev == a - b
                series = [
                    u + v
                    for u, v in zip(h[prev], ([0] * i + series)[: W + 1], strict=True)
                ]
            z.append(([0] * b + series)[: W + 1])
        h = z
    return p, x, y, h


def rank(s, m, j, tab):
    """Bound the enlarged local rank by the triangular replacements."""
    p, _, _, h = tab
    return m * (m + 1) // 2 * p[j] - sum(
        (m - a - (a + s - 1) // s + 1) * h[a][j]
        for a in range(1, m + 1)
        if a + (a + s - 1) // s <= m
    )


E = 1040000
k = E + 1
C = 43
V, W = 700, 200
P = 52435875175126190479447740508185965837690552500527637822603658699938581184513
assert P // 2**128 == B
assert 2**30 - (2**29 - 1) == N
assert 6 * 1000 * V**6 * (k + 224900) ** 5 < P
profiles = [(54, W, V), (60, 216, 786), (540, 2220, 7020)]


def board(m, b, c, g, table):
    p, x, y, _ = table
    assert c >= m + b - 1
    Z = (c + 1) * p[b] - x[b]
    T = (c * (c + 1) * p[b] + x[b] - y[b]) // 2
    R = rank(5, m, b, table)
    # Removing the positive part of each width gives a lower bound.
    sur = m * (g + E) * Z - E * T - (N + E) * R
    print("m W V", m, b, c, "Z T R", Z, T, R, "surplus", sur)
    assert sur > 0 and sur < g * m * Z

    def ok(d, a):
        loss = 0
        for j in range(1, b // a + 1):
            w = b - j * a
            v = c - j * d
            if v < 0:
                break
            loss += (v + 1) * p[w] - (x[w] if v >= w else 0)
            if sur <= g * loss:
                return False
        return True

    return ok


def vol(s, v, w):
    assert v >= w >= s
    return ((s + 1) * v - sum(F(w, i) for i in range(1, s + 1))) * w**s / factorial(s)


# Tail-degree inflation and high generic lengths
L = k + 4900
M = k + 224900
for b, n in [(4, 110000), (3, 2300), (2, 55), (1, 2)]:
    assert ((k if b == 4 else M) + 2 * n) * C ** (b - 1) <= n * k
assert (1000 + 2 * 500000) * C**3 <= 500000 * k
assert 2 * 500000 + 1000 < k
assert 2 * (2300 + 55 + 2) < L - k and L + 2 * 110000 == M
assert C**4 <= k * 4


def terminal(w, d):
    D = max(w + 1, d)
    return 6 * vol(5, D, w + 1) * max(k * M**4, F(k**4 * C**5, D))


def chart(t, w):
    """Minimize the cost of deleting one regular factor."""
    _, b, c = profiles[t]
    # Choose among integer cut levels; base weight G >= w+1
    costs = []
    for u in range((c + V - 1) // V, 401):
        G = max(w + 1, (b + u - 1) // u)
        if G <= V:
            costs.append(5 * vol(5, V, G) * u * L**4)
        if G == w + 1:
            break
    return min(costs)


def extra(s):
    return sum((j + 1) * (C * k) ** j for j in range(s + 1))


def bound(g, table, cut):
    assert C * g > N
    print("gap, original agreements", g, g + 2**29 - 1)
    tests = [board(*pr, g, table) for pr in profiles]
    lead = vol(4, V, W + 1) * (5 * L**4 + extra(3)) + vol(3, V, W + 1) * extra(3)
    sing = vol(5, V, W + 1) * (5 * L**4 + extra(3))
    print("lead", ceil(lead), "singular", ceil(sing))
    best = [F(0)] * 5
    path = {}
    residual = {}
    for w in range(5, W + 1):
        # If the whole product weighs w, test d=0 by the exact global bound at that cap.
        t = next((i for i, ok in enumerate(tests) if ok(0, w)), 2)
        maxd = (
            0
            if tests[t](0, w)
            else max([0] + [d for d in range(1, V + 1) if not tests[t](d, w)])
        )
        final = terminal(w, maxd) if maxd else 0
        if maxd:
            residual[w] = maxd
            print("terminal", w, maxd, ceil(final))
        deleted, a = max((cut[t][a] + best[w - a], a) for a in range(5, w + 1))
        path[w] = (t, a) if deleted >= final else None
        best.append(max(final, deleted))
        if w in (14, 15, 60, 61, 165, 166, 200):
            print("subtotal", w, t, ceil(best[w]))
    total = lead + sing + max(best)
    print(
        "max product", ceil(max(best)), "total", ceil(total), "slack", B - ceil(total)
    )
    r = best.index(max(best))
    while r >= 5 and path[r] is not None:
        t, a = path[r]
        assert best[r] == cut[t][a] + best[r - a]
        print(
            "worst path weight", r, "profile", t, "remove", a, "cost", ceil(cut[t][a])
        )
        r -= a
    print("worst remainder", r, "cost", ceil(best[r]))

    return ceil(total), residual


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    table = data(5, 2220, 540)
    cut = [[0] * 5 + [chart(i, w) for w in range(5, W + 1)] for i in range(3)]
    primary, residual = bound(12582955, table, cut)
    assert residual == dict(
        zip(range(5, 15), [98, 91, 84, 77, 69, 60, 50, 39, 24, 6], strict=True)
    )
    lower, lower_residual = bound(12582954, table, cut)
    assert lower_residual == residual
    adjacent, _ = bound(12582953, table, cut)
    assert primary == 149731069795084383394555119567818218045
    assert lower == 151655850903207441364645186143076471439
    assert adjacent == 156227830789190123628622115685315518812
    assert primary < lower < B < adjacent < P
    return primary, lower


if __name__ == "__main__":
    verify()
