#!/usr/bin/env python3
"""Finite checks of the compression and integer pivots in taylor-intervals.md."""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter, defaultdict
from itertools import product
from math import comb
from random import Random

if not __debug__:
    raise RuntimeError("requires assertions")


def triples(t, W, L, J):
    for x in range(min(t, W) + 1):
        for y in range(min(x, W - x, J) + 1):
            for z in range(min(y, W - x - y, L, J - y) + 1):
                yield x, y, z


def compress(points):
    for a in [2, 1, 0]:
        fibers = defaultdict(int)
        for r in points:
            fibers[r[:a] + r[a + 1 :]] += 1
        points = {r[:a] + (b,) + r[a:] for r, n in fibers.items() for b in range(n)}
    return points


def weight(r):
    i, j, l = r
    return i + 2 * j + 3 * l


def endpoints(r, t, W, L, J):
    i, j, l = r
    u, e, f, a = t - sum(r), W - weight(r), L - l, J - j - 2 * l
    z = j + 2 * l
    old = min(
        3 * u,
        2 * u + f,
        3 * e,
        2 * e + f,
        e + i + j,
        e + i + f,
        (6 * e + 3 * i) // 4,
        (4 * e + 2 * i + f) // 3,
    )
    cand = min(old, u + i + j + a, e + j + a, (2 * e + i + j + a) // 2)
    new = min([old] + [min(u + b, e + b, (2 * e + i + b) // 2) for b in [j + a, 2 * a, a + f]])
    return z + cand, z + new


def sweep(n):
    first = None
    count = fail = 0
    for W in range(n + 1):
        for t, L, J in product(range(W + 1), range(W // 3 + 1), range(2 * W // 3 + 1)):
            C = t, W, L, J
            rows = list(triples(*C))
            E0 = {(x - y, y - z, z) for x, y, z in rows}
            ends = {r: endpoints(r, *C) for r in E0}
            for M in range(W + 1):
                P = [r for r in rows if sum(r) >= M]
                E = compress(P)
                pred = {r for r, (c, b) in ends.items() if c >= M}
                calc = {r for r, (c, b) in ends.items() if b >= M}
                assert E == calc, (C, M, E ^ calc)
                count += 1
                if E != pred:
                    fail += 1
                    if first is None:
                        first = (C, M, P, sorted(E), sorted(pred - E))
    assert (count, fail) == (22111, 4746)
    print("bands, candidate errors, corrected errors:", count, fail, 0)
    print("first failure (t W L J), M, rows, E, extra:", first)


# C = t,W,L,J,K,N
def rows(C):
    t, W, L, J, K, N = C
    return [(x, y, z) for x, y, z in triples(t, W, L, J) if y <= K and x + y <= N]


def par(C, r):
    t, W, L, J, K, N = C
    i, j, l = r
    return t - sum(r), W - weight(r), L - l, J - j - 2 * l, K - j - l, N - i - 2 * j - 2 * l


def gain(C, r):
    i, j, _ = r
    u, e, f, a, b, c = par(C, r)
    E = min(e, c)
    A = min(u, E)
    B = min(2 * a, a + f, j + a, 2 * b, b + f)
    return min(
        3 * A,
        2 * A + f,
        (6 * E + 3 * i) // 4,
        (4 * E + 2 * i + f) // 3,
        E + i + f,
        e + i + j,
        A + B,
        (2 * E + i + B) // 2,
    )


def key(r):
    return weight(r), r[2], r[1], r[0]


def expansion(pol):
    out = Counter()
    for (x, y, z), coeff in pol.items():
        for i, j, l in product(range(x + 1), range(y + 1), range(z + 1)):
            out[i, j, l] += coeff * comb(x, i) * comb(y, j) * comb(z, l)
    return {k: v for k, v in out.items() if v}


# initial monomial, gain, sparse integer polynomial
factors = {
    "I": ((1, 0, 0), 0, {(1, 0, 0): 1, (0, 0, 0): -1}),
    "J": ((0, 1, 0), 0, {(1, 1, 0): 1, (1, 0, 0): -1}),
    "L": ((0, 0, 1), 0, {(1, 1, 1): 1, (1, 1, 0): -1}),
    "0": ((0, 0, 0), 1, {(1, 0, 0): 1}),
    "1i": ((1, 0, 0), 2, {(2, 0, 0): 1, (1, 1, 0): -1}),
    "1p": ((0, 0, 0), 2, {(1, 1, 0): 1}),
    "2ii": ((2, 0, 0), 3, {(3, 0, 0): 1, (2, 1, 0): -2, (1, 1, 1): 1}),
    "2ip": ((1, 0, 0), 3, {(2, 1, 0): 1, (1, 1, 1): -1}),
    "2pp": ((0, 0, 0), 3, {(1, 1, 1): 1}),
    "sjp": ((0, 1, 0), 3, {(2, 2, 0): 1, (2, 1, 1): -1}),
    "sji": (
        (2, 1, 0),
        3,
        {
            (2, 2, 0): 1,
            (2, 1, 1): -1,
            (3, 2, 0): -2,
            (3, 1, 0): 1,
            (4, 1, 0): 1,
            (4, 0, 0): -1,
            (3, 1, 1): 1,
        },
    ),
}


def validate_factors():
    # (X^3-X^2Y)(XY-X) - (X-1)(X^2Y^2-X^2YZ)
    raw = Counter()
    for sign, col1, col2 in (
        (1, [(3, 0, 0), (2, 1, 0)], [(1, 1, 0), (1, 0, 0)]),
        (-1, [(1, 0, 0), (0, 0, 0)], [(2, 2, 0), (2, 1, 1)]),
    ):
        for i, u in enumerate(col1):
            for j, v in enumerate(col2):
                raw[tuple(a + b for a, b in zip(u, v))] += sign * (-1) ** (i + j)
    assert dict(raw) == factors["sji"][2]

    for name, (r, g, pol) in factors.items():
        d = expansion(pol)
        assert min(d, key=key) == r and d[r] == 1, (name, d)
        assert min(map(sum, pol)) == g + r[1] + 2 * r[2]
        assert all(x >= y >= z >= 0 for x, y, z in pol)
        C = tuple(map(max, zip(*[(x, x + y + z, z, y + z, y, x + y) for x, y, z in pol])))
        print(name, "pivot", r, "gain", g, "slacks", par(C, r))


validate_factors()


def recipe(C, r, g):
    i, j, l = r
    u, e, f, a, b, c = par(C, r)
    E = min(e, c)
    v = min(g, u, E, 2 * E + i - g)
    h, p, q = g - v, e - v, E - v
    assert (
        0
        <= h
        <= min(2 * v, v + f, 2 * a, a + f, j + a, 2 * b, b + f, i + 2 * q, i + q + f, i + p + j)
    )
    R = max(0, h - i)
    s = max(0, h - a, R - p)
    d = max(s, h - v, h - b, R - q)
    k = min(s, (R + 1) // 2)
    y = max(0, R - 2 * k)
    both = min(y // 2, d - s)
    mixed = min(y - 2 * both, d - s - both)
    single = y - 2 * both - mixed
    nums = {
        "sjp": k,
        "sji": s - k,
        "2pp": both,
        "2ip": mixed,
        "2ii": d - s - both - mixed,
        "1p": single,
        "1i": h - 2 * d - single,
        "0": v - h + d,
        "I": i - (h - 2 * k - y),
        "J": j - s,
        "L": l,
    }
    assert all(n >= 0 for n in nums.values()), (C, r, g, nums)
    return nums


def pivot(C, r, g):
    pol = {(0, 0, 0): 1}
    for name, n in recipe(C, r, g).items():
        for _ in range(n):
            out = Counter()
            for (x, y, z), coef in pol.items():
                for (a, b, c), v in factors[name][2].items():
                    out[x + a, y + b, z + c] += coef * v
            pol = {k: v for k, v in out.items() if v}
    d = expansion(pol)
    assert min(d, key=key) == r and d[r] == 1, (C, r, g, d)
    return pol


def bands(bound):
    n = 0
    for W in range(bound + 1):
        for t, L, J, K, N in product(
            range(W + 1), range(W // 3 + 1), range(2 * W // 3 + 1), range(W // 2 + 1), range(W + 1)
        ):
            C = t, W, L, J, K, N
            P = rows(C)
            ends = {(x - y, y - z, z): y + z + gain(C, (x - y, y - z, z)) for x, y, z in P}
            assert sum(ends.values()) == sum(map(sum, P))
            for M in range(W + 1):
                E = compress([r for r in P if sum(r) >= M])
                assert E == {r for r, b in ends.items() if b >= M}, (C, M, E, ends)
                n += 1
    print("all contiguous caps, W <=", bound, "bands", n)


def check_pivots(cases):
    count = hard = 0
    for C in cases:
        P = set(rows(C))
        for x, y, z in P:
            r = x - y, y - z, z
            g = gain(C, r)
            _, e, _, a, _, _ = par(C, r)
            hard += int(g > e + a)
            pol = pivot(C, r, g)
            assert pol.keys() <= P and min(map(sum, pol)) == g + y + z, (C, r, g, pol)
            count += 1
    print("expanded products", count, "in difficult range", hard)


def rank(C, m, p):
    # Full substitution using Y0=T U0, Ya=U_(a-1)+T Ua, all coefficient powers.
    t = C[0]
    piv = {}
    for x, y, z in rows(C):
        i, j, l = x - y, y - z, z
        u = t - x
        for n in range(m - u):
            vec = {}
            for a, b, c in product(range(i + 1), range(j + 1), range(l + 1)):
                power = n + u + a + b + c
                coef = comb(i, a) * comb(j, b) * comb(l, c) % p
                if power < m and coef:
                    vec[power, u + i - a, a + j - b, b + l - c, c] = coef
            while vec:
                k = min(vec)
                if k not in piv:
                    inv = pow(vec[k], -1, p)
                    piv[k] = {w: v * inv % p for w, v in vec.items()}
                    break
                mult = vec[k]
                for w, v in piv[k].items():
                    val = (vec.get(w, 0) - mult * v) % p
                    if val:
                        vec[w] = val
                    elif w in vec:
                        del vec[w]
    return len(piv)


def formula(C, m, cand=False):
    n = 0
    for x, y, z in rows(C):
        r = x - y, y - z, z
        g = endpoints(r, *C[:4])[0] - y - z if cand else gain(C, r)
        n += max(0, m - C[0] + x - g)
    return n


def direct(cases):
    fields = (2, 3, 65537)
    bad = 2, 3, 0, 0, 3, 3
    print(
        "smallest W, local ranks candidate/corrected/direct",
        formula(bad, 3, True),
        formula(bad, 3),
        [rank(bad, 3, p) for p in fields],
    )
    cnt = 0
    for C in cases:
        for m in (1, 3, 6, 9):
            expected = formula(C, m)
            for p in fields:
                actual = rank(C, m, p)
                assert actual == expected, (C, m, p, actual, expected)
                cnt += 1
    print("substitution matrices", cnt, "fields", fields)


if __name__ == "__main__":
    sweep(12)
    rng = Random(76543)
    cases = [(4, 5, 1, 2, 2, 5), (6, 8, 2, 4, 3, 7), (6, 9, 3, 6, 4, 9), (7, 11, 3, 5, 5, 11)]
    for _ in range(140):
        W = rng.randint(3, 13)
        t = rng.randint(1, min(7, W))
        L, J, K, N = [rng.randint(0, r) for r in [W // 3, 2 * W // 3, W // 2, W]]
        cases.append((t, W, L, J, K, N) if rng.randrange(2) else (t, W, L, J, W, W))
    check_pivots(cases)
    direct(cases)
    bands(7)
