"""Check the tangent lifts and bounds from half-branch-escape.md over the first prime."""

import argparse
from itertools import combinations

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()
if not __debug__:
    raise RuntimeError("This verifier requires Python assertions")

n = 2**30
d = n // 4 - 1
p = 2**158 + 192 * n + 1


def inv(a):
    return pow(a, -1, p)


def trim(a):
    a = [t % p for t in a]
    while a and not a[-1]:
        a.pop()
    return a


def at(a, i):
    return a[i] if i < len(a) else 0


def add(*args):
    return trim([sum(at(f, i) for f in args) for i in range(max(map(len, args)))])


def sc(c, a):
    return trim([c * x for x in a])


def mul(*args):
    r = [1]
    for f in args:
        g = [0] * (len(r) + len(f))
        for i, a in enumerate(r):
            for j, b in enumerate(f):
                g[i + j] += a * b
        r = trim(g)
    return r


def der(a):
    return trim([i * x for i, x in enumerate(a) if i])


def val(a, z):
    return sum(t * pow(z, i, p) for i, t in enumerate(a)) % p


def sub(a, b):
    r = []
    for t in a[::-1]:
        r = add(mul(r, b), [t])
    return r


def roots(xs):
    return mul(*[[-x, 1] for x in xs])


def order(a):
    return next((i for i, x in enumerate(a) if x % p), 10**6)


def solve(rows):
    a = [row[:] for row in rows]
    for i in range(len(a)):
        j = next(j for j in range(i, len(a)) if a[j][i] % p)
        a[i], a[j] = a[j], a[i]
        a[i] = [t * inv(a[i][i]) % p for t in a[i]]
        for j in range(len(a)):
            if j != i:
                a[j] = [(x - a[j][i] * y) % p for x, y in zip(a[j], a[i])]
    return trim([row[-1] for row in a])


marks = (-1, 0, 1)
P = roots(marks)


def lift(S, tuned, r):
    k = len(S) + 3
    D = roots(marks + S + (r,))
    rows = [[0] * k + [1, -1]]
    for a in marks:
        rows.append([a**i for i in range(k + 1)] + [-val(der(D), a)])
        rows.append(
            [0]
            + [i * a ** (i - 1) for i in range(1, k + 1)]
            + [-inv(2) * val(der(der(D)), a)]
        )
    for t, e in tuned.items():
        rows.append([2 * e * t**i for i in range(k + 1)] + [-(e - 1) * val(der(D), t)])
    A = solve(rows)
    G = add(D, mul([0, 1], A))
    assert len(G) <= k + 1
    for a in marks:
        assert order(sub(add(G, sc(-a, A)), [a, 1])) >= 3
    return D, A


def series(F0, F1, t, e, x0, r0):
    # Actual logarithmic differential, with no use of the slope rule.
    x = [x0, 1]
    T = [t] + [0] * (e - 1) + [3, 5, 7]
    r = [r0, 11, 17]
    u = x
    for i in range(30):
        u = mul(u, u)[: 3 * e + 8]
    H = add(u, [-1])
    v = der(T)
    denom = add(mul(add(sc(2 * n, u), sc(1 - n, H)), v), mul(x, H, der(v)))
    numer = sc(2, mul(x, H, v, v))

    def specialize(g0, g1):
        return add(sub(g0, T), mul(r, sub(add(g1, sc(-1, g0)), T)))

    D, A = map(specialize, F0, F1)
    return order(add(mul(denom, D), mul(numer, A))) - min(order(denom), order(numer))


def tests():
    cases = 0
    for m in (3, 4, 5, 6):
        S = (2, 3, 5, 7, 13, 19)[:m]
        for j in (1, 2, 3, 4, 6):
            tuned = {a: j for a in S[3:]}
            f0, f1 = lift(S, tuned, 0), lift(S, tuned, 1)
            for q in (2, 5, 23):
                for u, v, w in zip(f0, f1, lift(S, tuned, q)):
                    assert w == add(sc(1 - q, u), sc(q, v))
            delta = add(f0[1], mul([0, 1], add(f1[1], sc(-1, f0[1]))))
            model = mul(P, P, roots(tuned))
            assert delta == sc(at(delta, m + 3), model)
            for a in marks:
                assert series(f0, f1, a, 1, 1, 23) >= 3
            for a, e in tuned.items():
                assert series(f0, f1, a, e, 2, 23) >= (1 if e == 1 else e + 1)
                # A grid point with r=T at its center, no restriction on actual index
                for actual in (1, 2, 3, 5):
                    assert series(f0, f1, a, actual, 1, a) >= actual + 1
                cases += 5
            if delta:
                for a in S[:3]:
                    assert val(delta, a)
                    D, A = lift(S, tuned, a)
                    assert val(A, a) and not val(der(D), a)
    print("Lifts checked for m=3,4,5,6. Tuned series tests:", cases)
    for u in (0, 1, 4, 8):
        Q = trim([-(10 + 8 * u) * inv(6), 0, u, 0, 1])
        assert Q[0] and (u * u - 4 * Q[0]) % p and all(val(Q, a) for a in marks)
        D = mul(P, Q)
        A = add(sc(-1, mul(der(P), Q)), sc(-inv(4), mul(P, der(Q))))
        G = add(D, mul([0, 1], A))
        assert len(G) == 8 and len(A) == 7
        for a in marks:
            assert order(sub(add(G, sc(-a, A)), [a, 1])) >= 3
        assert add(der(D), sc(4, A)) == sc(-3, mul(der(P), Q))
    print(
        "Four special quintets passed fixed jets, infinity, and all simple critical slopes."
    )


def ceildiv(x, y):
    return (x + y - 1) // y


def budgets():
    assert 3 * 3 * (d - 45) > 4 * (2 * d - 2)
    for rho, delta in ((2, 1), (2, 0), (1, 0)):
        b = 6 + rho + delta
        R = ceildiv(2 * d + 6 - 12 * b, 21)
        U = ceildiv(4 * d + 32 - 8 * b, 9)
        both = ceildiv(7 * d - 18 - 24 * rho - 14 * delta, 12)
        print("rho, delta, four R, bootstrap U, combined U", rho, delta, R, U, both)
        assert 12 * (2 * (R - 1) + b) < 2 * d + 6 + 3 * (R - 1)
        assert 2 * (U - 1) + 8 * ((U - 1 - 4) // 2) + 4 * b < 2 * d + 6 + 3 * (
            (U - 1 - 4) // 2
        )
        lo = ceildiv(2 * d + 6 - 4 * b - 2 * (both - 1), 5)
        hi = 2 * (both - 1) - d + 4 * rho + 2 * delta
        assert lo > hi
    print("special five with E=0:", ceildiv(d - 15, 6))
    # Check nonimplication by integer fiber profiles only.
    profiles = []
    for i in range(5):
        triples = d // 10
        doubles = 2 * d // 5 - 2 * triples - int(i < 2)
        singles = d - 2 * doubles - 3 * triples
        profiles.append((singles, doubles, triples))
    assert sum(j + 2 * k for i, j, k in profiles) == 2 * d - 2
    assert all(min(t) > 0 and t[0] + 2 * t[1] + 3 * t[2] == d for t in profiles)
    print("Five numerical profiles (N1,N2,N3):", profiles)
    for m in (3, 4, 5):
        slack = []
        for ix in combinations(range(5), m):
            outside = [profiles[i] for i in range(5) if i not in ix]
            R = sum(j + 2 * k for i, j, k in outside)
            c = sum(j + k for i, j, k in outside)
            for tuned in combinations(ix, m - 3):
                slack.append(
                    (m - 4) * d + R + c + 7 - sum(max(profiles[i]) for i in tuned)
                )
        assert min(slack) > 0
        print("m, minimum slack for strongest tuned counts", m, min(slack))
    assert sum(t[1] for t in profiles[:4]) <= d + 6
    assert 4 * min(t[0] for t in profiles) >= 156587346


if __name__ == "__main__":
    tests()
    budgets()
