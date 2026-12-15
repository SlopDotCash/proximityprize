"""BLS mask rigidity and quotient reselection for mca-quotient-choice.md."""

import argparse
import json
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path

import probe_mca_exact_supports as data

p, z = data.p, data.z


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def check(n, values):
    B, A, m = json.loads(
        Path(__file__).with_name(f"mca_quotient_units_{n}.json").read_text()
    )
    assert len(B) == len(A) == n and all(len(v) == n for v in B)
    assert (p - 1) % m == 0 and gcd(m, *A) == 1
    assert [pow(7, a * ((p - 1) // m), p) for a in A] == values
    assert all(dot(v, A) % m == 0 for v in B)
    G = [[dot(u, v) for u in B] for v in B]
    prev = 1
    floor = m**2
    for k in range(n):
        pivot = G[k][k]
        assert pivot > 0
        floor = min(floor, pivot // prev)
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                G[i][j], r = divmod(G[i][j] * pivot - G[i][k] * G[k][j], prev)
                assert r == 0
        prev = pivot
    assert prev == m**2
    print(n, "index", m, "min floor", floor, flush=True)
    if n == 32:
        assert floor > 32 * 49
        return
    x = [0] * n
    scale = 65536
    nodes = 0

    def descend(k, budget):
        nonlocal nodes
        nodes += 1
        if k < 0:
            assert not any(x)
            return
        a = G[k][k]
        b = a * (G[k - 1][k - 1] if k else 1)
        c = sum(G[k][j] * x[j] for j in range(k + 1, n))
        w = isqrt(budget * b // scale)
        for i in range(-((w + c) // a), (w - c) // a + 1):
            x[k] = i
            descend(k - 1, budget - (a * i + c) ** 2 * scale // b)

    descend(n - 1, 252 * scale)
    print("radius squared 252, visited", nodes, flush=True)


def certificates():
    factors = {
        2: 32,
        3: 1,
        11: 1,
        19: 1,
        10177: 1,
        125527: 1,
        859267: 1,
        906349: 2,
        2508409: 1,
        2529403: 1,
        52437899: 1,
        254760293: 2,
    }
    assert prod(q**e for q, e in factors.items()) == p - 1 and pow(7, p - 1, p) == 1
    for q in factors:
        assert all(q % j for j in range(2, isqrt(q) + 1))
        assert gcd(pow(7, (p - 1) // q, p) - 1, p) == 1
    assert pow(z, 128, p) == p - 1
    check(32, [(1 - pow(z, j, p)) * (1 - pow(z, -j, p)) % p for j in range(2, 128, 4)])
    check(
        63,
        [
            pow((1 + pow(z, j, p)) * pow(1 - pow(z, j, p), -1, p), 4, p)
            for j in range(1, 64)
        ],
    )


@cache
def radius(tree, w=0):
    d, *cs = tree
    w -= 64 * d
    if not cs:
        return (abs(w) + 64) ** 2
    return max(radius(cs[0], t // 2) + radius(cs[1], -t // 2) for t in (w - 64, w + 64))


def encode(T, j=64):
    d = int(j in T) - int(-j in T)
    return (d, encode(T, j // 2), encode(T, 128 - j // 2)) if j % 2 == 0 else (d,)


@cache
def opt(tree, w=0, h=7, occ=1):
    d, *cs = tree
    if h < occ or (not cs and h != occ):
        return {}
    if not cs:
        return {occ: (abs(w - 64 * d) + 64 * (occ == 1)) ** 2}
    out = {}
    for a in (-1, 1) if occ == 1 else (0,):
        z = (w + 64 * (a - d)) // 2
        for o in range(3):
            L = opt(cs[0], z, h - occ, o)
            if L:
                R = opt(cs[1], -z, h - occ, o)
                for i, x in L.items():
                    for j, y in R.items():
                        s = i + j + occ
                        out[s] = max(out.get(s, 0), x + y)
    return out


@cache
def atoms(j):
    if j % 2:
        return {j: 64}
    b = j // 2
    return {
        **{k: v // 2 for k, v in atoms(b).items()},
        **{k: -v // 2 for k, v in atoms(128 - b).items()},
    }


def vec(T):
    y = dict.fromkeys(range(1, 128, 2), 0)
    for a in T:
        for k, v in atoms(abs(a)).items():
            y[k] += v if a > 0 else -v
    return tuple(y[k] for k in atoms(64))


@cache
def dec(j, y, h, o):
    if h < o:
        return ()
    if j % 2:
        if h != o:
            return ()
        if o == 1 and abs(y[0]) == 64:
            return ((j if y[0] > 0 else -j,),)
        if o != 1 and not y[0]:
            return ((),) if o == 0 else ((j, -j),)
        return ()
    out = []
    step = abs(next(iter(atoms(j).values())))
    b = j // 2
    for add in [(-j,), (j,)] if o == 1 else ([()] if o == 0 else [(j, -j)]):
        a = sum(add) // j
        z = tuple(u - a * v for u, v in zip(y, atoms(j).values()))
        if any(u % (2 * step) for u in z):
            continue
        for l in range(3):
            first = dec(b, z[: len(z) // 2], h - o, l)
            if not first:
                continue
            for x, w in product(first, dec(128 - b, z[len(z) // 2 :], h - o, l)):
                if len(x) + len(w) + o <= 131:
                    out.append(x + w + add)
    return tuple(out)


def reflect(t, s):
    return tuple(t) if s == 1 else tuple((128 if x > 0 else -128) - x for x in t)


def candidates(t, s):
    v = vec(reflect(t, s))
    a, b = data.phase(t)
    for u in dec(64, v, 7, 1):
        if len(u) != 131:
            continue
        w = reflect(u, s)
        if (
            32 not in w
            and sum(w) % 512 == a
            and (2 * sum(j > 0 for j in w) - 131) % 4 == b
        ):
            yield frozenset(w)


der = {
    s: {j: pow(s - pow(data.z, j, p), p - 2, p) for j in range(-127, 128) if j}
    for s in (-1, 1)
}


def val(t, s):
    return sum(der[s][j] for j in t) % p


def sweep():
    count = Counter()
    bounds = Counter()
    sets = {e: data.family(e < 0) for e in (1, -1)}
    phases = set()
    for i, (ph, C) in enumerate(data.coverage()):
        phases.add(ph)
        assert len(C) == 106
        for T in C:
            tree = encode(T)
            r = radius(tree)
            if r > 128 * 16384:
                r = opt(tree)[131]
                count["refined"] += 1
            assert r <= 128 * 16384
            bounds["regular"] = max(bounds["regular"], r)
            assert list(candidates(T, 1)) == [T]
            count["regular"] += 1
        for e, (b, f) in sets.items():
            tri = [data.complete(t, ph, f) for t in b]
            assert len({vec(reflect(t, e)) for t in tri}) == 1
            r = radius(encode(set(reflect(tri[0], e))))
            bounds["table"] = max(bounds["table"], r)
            assert r <= 128 * 16384
            pool = list(candidates(tri[0], e))
            assert 3 <= len(pool) <= 21
            for T in tri:
                assert [u for u in pool if val(u, -e) == val(T, -e)] == [T]
            # Entire preimage of the filler evaluation, including masks
            # without the seven-block restriction in the lower count.
            for u in (1, -1):
                collisions = {val(t, u) for t in pool}
                assert all(val(t, u) not in collisions for t in C[:3]), (ph, e, u)
            count[e, len(pool)] += 1
        if i % 64 == 63:
            dec.cache_clear()
            radius.cache_clear()
            print(i + 1, count, bounds, flush=True)
    assert len(phases) == 512 and count["regular"] == 54272
    print("squared radii scaled by 16384", bounds)


def budget():
    # Count all masks with equal sibling occupancies and path sum seven.
    x = {(0, 0): 1}
    for _ in range(6):
        y = defaultdict(int)
        for (a, i), b in x.items():
            for (c, j), d in x.items():
                if c != a:
                    continue
                for k in (0, 1, 2):
                    y[a + k, i + j + 2 * k] += b * d * (4 if k == 1 else 1)
        x = y
    N = x[6, 130] * 2
    assert N == 45676856203697653225156028504558348032
    P = data.M + 109
    cost = N * (3419 * P + 1613 + P * (3419 + 2773)) + 3419
    assert cost < p
    assert (p >> 128) < 1710 * data.M - data.M // 2 - 3419 * 21
    assert 2 * 2452 + 2448 + 2773 < 2**22
    assert 1356 * 904 * N + 1356 + 904**2 < p
    assert (5 * (1613 + 2773 * N) + 9 * 1613 * N) < p
    print("mask bound", N, "shift cost", cost, "margin", p - cost)


def windows():
    m, g = 2**22, 2452
    B = 4 * m + g
    R = 196607
    G = 3419 * g + 2448
    assert G + 2773 == 2 * m + 1 and G == 8385836

    def window(r):
        return (G + 3420 * 6) // 7 + 6 * r + 2773

    def period(d):
        return 2 * (g + m // d) + 5221

    def gap(s, f, d, r):
        assert 2 * s > f * d
        return (s * s // f - d * s) // m - 2 * r

    for f in (125, 126):
        for d, D in [(1, 8), (16, 16384), (32768, 32768)]:
            h = window(R) if d == 1 else period(d)
            s = B - h + (R if f == 126 and d == 1 else 0)
            v = gap(s, f, D, R)
            print(f, d, D, h, s, v)
            assert v > 0
    assert B - period(65536) > 126 * 131072
    print("last case", B - period(65536), 126 * 131072)
    # Alternative exact summation over possible degrees using the strongest valid
    # 6/7/8 window bound or periodicity bound, and the exact stabilizer correction.
    checked = 0
    for j in range(23):
        d = 2**j
        for r in range(d, R + 1, d):
            h = period(d)
            for L in (6, 7, 8):
                if m // d >= L:
                    h = min(h, 2773 + (G + 3420 * (L - 1)) // L + (L - 1) * r)
            for f in (125, 126):
                s = B - h + (r if f == 126 else 0)
                if s <= f * r:
                    assert 2 * s > f * d
                    assert s * s > f * (d * s + (m - d) * 2 * r)
                checked += 1
    print("checked", checked)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.parse_args()
    certificates()
    budget()
    windows()
    sweep()


if __name__ == "__main__":
    main()
