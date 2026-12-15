"""Check half-slope-quotient.md in the first prime field and over the integers."""

import argparse
from itertools import product
from math import comb

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
if not __debug__:
    raise RuntimeError("This verifier requires Python assertions")

n = 2**30
p = 2**158 + 192 * n + 1
d = n // 4 - 1
assert p > 100 * n * n


def inv(v):
    return pow(v, -1, p)


def add(*args):
    return [
        sum(a[i] for a in args if i < len(a)) % p for i in range(max(map(len, args)))
    ]


def mul(*args):
    a = [1]
    for b in args:
        c = [0] * (len(a) + len(b) - 1)
        for i, v in enumerate(a):
            for j, w in enumerate(b):
                c[i + j] = (c[i + j] + v * w) % p
        a = c
    return a


def scale(v, a):
    return [(v * t) % p for t in a]


def at(a, t):
    return sum(c * pow(t, i, p) for i, c in enumerate(a)) % p


def jet(a, t, j):
    return sum(c * comb(i, j) * pow(t, i - j, p) for i, c in enumerate(a) if i >= j) % p


def roots(w):
    return mul(*[[-a, 1] for a in w])


def series(a, z, L):
    r = [0]
    for v in a[::-1]:
        r = add([v], mul(r, z))[:L]
    return r


def deriv(a):
    return [i * t % p for i, t in enumerate(a) if i]


def ord0(a):
    return next((i for i, v in enumerate(a) if v % p), 10**6)


def kernel(rows):
    a = [[v % p for v in row] for row in rows]
    m = len(a[0])
    piv = []
    for j in range(m):
        i = len(piv)
        k = next((k for k in range(i, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[i], a[k] = a[k], a[i]
        a[i] = scale(inv(a[i][j]), a[i])
        for w in range(len(a)):
            if i != w and a[w][j]:
                a[w] = add(a[w], scale(-a[w][j], a[i]))
        piv.append(j)
    B = []
    for j in range(m):
        if j in piv:
            continue
        v = [int(i == j) for i in range(m)]
        for i, k in enumerate(piv):
            v[k] = -a[i][j] % p
        assert all(sum(x * y for x, y in zip(v, row)) % p == 0 for row in rows)
        B.append(v)
    return B


marks = (-1, 0, 1)
P = roots(marks)


def lift(w):
    D = mul(P, roots(w))
    rows = []
    for c in marks:
        for j in [0, 1]:
            rows.append(
                [jet([0] * i + [1], c, j) for i in range(7)] + [jet(D, c, j + 1)]
            )
    rows.append([0] * 6 + [1, 1])
    (v,) = kernel(rows)
    A = scale(inv(v[-1]), v[:-1])
    G = add(D, [0] + A)
    assert G[7] == 0
    for c in marks:
        assert all(jet(add(G, scale(-c, A)), c, i) == 0 for i in range(3))
    return D, A


def kap(a, e):
    return (at(A, a) + jet(D, a, 1) * (e - 1) * inv(2 * e)) * inv(at(P, a) ** 2) % p


def local(x0, a, e):
    # Direct differential computation. Use H=(ST-N)(A+D/(T-B))/P².
    L = 2 * e + 5
    T = [a] + [0] * (e - 1) + [7, 2, 11, 9]
    x = [x0, 1]
    S = add(mul(x, x), [3])
    N = add(scale(3, x), [2])
    u = [pow(x0, n, p)]
    for i in range(1, L):
        u.append(u[-1] * (n - i + 1) * inv(i * x0) % p)
    if x0 == 1:
        # A moving site r=T on the grid. The quotient and every prescribed label vanish there.
        N = add(N, [(a * S[0] - N[0]) % p])
    else:
        assert u[0] != 1
    v = deriv(T)
    um = add(u, [-1])
    # dlog L/(2 dT)
    top = add(mul(add(scale(2 * n, u), scale(1 - n, um)), v), mul(x, um, deriv(v)))
    bot = scale(2, mul(x, um, v, v))
    ht = mul(
        add(mul(S, T), scale(-1, N)),
        add(mul(bot, series(A, T, L)), mul(top, series(D, T, L))),
    )
    hb = mul(bot, series(P, T, L), series(P, T, L))
    val = ord0(hb)
    if x0 == 1:
        assert val == 2 * e - 1 and ord0(ht) > val
        return None
    assert val == 2 * e - 2
    assert (
        ord0(add(ht, scale(-kap(a, e), mul(add(scale(a, S), scale(-1, N)), hb))))
        >= val + 1
    )
    return T, ht[val : val + 10], hb[val : val + 10], kap(a, e) * (a * S[0] - N[0]) % p


def test_matrix(x0):
    rows = []
    checks = []
    vs = []
    for a in W:
        for e, m in enumerate((2, 4, 2), 1):
            T, ht, hb, y = local(x0, a, e)
            checks.append((T, ht, hb, m))
            for zord in range(2):
                for v in range(m - e * zord):
                    vs.append(v)
                    rows.append(
                        [
                            comb(i, zord)
                            * pow(a, i - zord, p)
                            * comb(j, v)
                            * pow(y, j - v, p)
                            % p
                            if i >= zord and j >= v
                            else 0
                            for i in range(3)
                            for j in range(16)
                        ]
                    )
    B = kernel(rows)
    assert len(vs) == 44 and sum(vs) == 36 and len(B) >= 4
    for b in B:
        for T, ht, hb, m in checks:
            # Numerator of F(T,H), with coefficients specialized at the center.
            z = [1]
            f = [0]
            for i in range(3):
                t = [0]
                power = [1]
                for j in reversed(range(16)):
                    t = add(mul(t, ht), scale(b[16 * i + j], power))[:m]
                    power = mul(power, hb)[:m]
                f = add(f, mul(t, z))[:m]
                z = mul(z, T)[:m]
            assert not any(f)
    return len(B)


ranks = []
count = 0
for W in [(2, 3, 5, 7), (4, 8, 11, 13), (7, 12, 17, 22)]:
    D, A = lift(W)
    assert len({(kap(a, e), kap(a, e) * a % p) for a in W for e in [1, 2]}) == 8
    for aa, ee in product(W, (1, 2, 3, 5)):
        local(1, aa, ee)
    for x0 in (5, 11, 23):
        ranks.append(48 - test_matrix(x0))
        for a, e in product(W, range(1, 10)):
            local(x0, a, e)
            count += 1
# Synthetic collision (two of the first eight labels equal zero).
# This tests the fallback interpolation independently of realizability.
for a0, e0, a1, e1 in [(2, 1, 3, 1), (2, 2, 3, 1), (2, 2, 3, 2)]:
    rows = []
    for a in (2, 3, 5, 7):
        for e, m in enumerate((1, 2, 1), 1):
            y = 0 if (a, e) in [(a0, e0), (a1, e1)] else 4 * a + e
            m -= int((a, e) == (a0, e0))
            for v in range(m):
                rows.append(
                    [
                        a**i * comb(j, v) * pow(y, j - v, p) % p if j >= v else 0
                        for i in range(2)
                        for j in range(8)
                    ]
                )
    assert len(rows) == 15 and kernel(rows)
print("synthetic collision controls", 3)
assert len(ranks) == 9 and set(ranks) == {44}
print("P1 moving grid series checks", 48)
print("P1 off-grid series checks", count, "ranks", ranks)
# Discriminant orders at distinct labels. Checking capped gcd orders suffices.
ncase = 0
es = [1, 2] * 4
for j in range(13):
    for v in product(*[range(e + 1) for e in es]):
        if sum(v) > 12 - j:
            continue
        forced = [max(0, min(2 * (e - w), 2 * e - w)) for e, w in zip(es, v)]
        assert sum(forced) >= 2 * j and all(t % 2 == 0 for t in forced)
        ncase += 1
print("discriminant degree checks", ncase)
for rho, delta in ((2, 1), (2, 0), (1, 0)):
    E = 6 + delta
    D0 = 324 * rho
    assert 48 * (D0 + 1) - 360 * rho - 44 * (D0 + 1) + 36 * rho > 3 * (D0 + 1)
    assert 4 * D0 < 40000000 and D0 <= 1000
    assert 12 * (40000000 + rho) < 2 * d + 6 - 2 * E
    assert 4 * (2 * (d // 9) + 9) + 1000 < d
    # Degree five has at most five units for the three multiplicities.
    best = 0
    for ms in product(range(6), repeat=3):
        if sum(ms) > 5:
            continue
        value = sum(
            6 * (4 - e) * m // e for e, m in enumerate(ms, 1) if m and e % m == 0
        )
        best = max(best, value)
    assert best == 32
    prev = 25565277
    assert 12 * ((d + 30000) // 6 + rho) < 2 * d + 6 + 3 * prev - 2 * E
    assert 64 * ((d + 30000) // 5 + rho + 0) + 720000 < 3 * (
        4 * d + 8 + 4 * prev - 3 * E
    )
    C = 31 * (6 + delta) + 340 * rho + 6 * E - 16
    ans = (6 * d - C + 53) // 54
    for R in [ans - 1, ans]:
        J = 2 * R + 6 + delta
        lhs = 8 * d + 8 * R + 16 - 6 * E - 16 * (J + rho)
        rhs = 2 * d + 15 * J + D0
        assert (lhs <= rhs) == (R == ans)
        if R == ans - 1:
            assert (
                8 * d + 8 * R + 16 - 6 * E - 17 * (J + rho)
                > 2 * d + 14 * (J + rho) + 210 * rho
            )
    print("rho delta", rho, delta, "constant", C, "minimum R", ans)
