"""Check both two-rank-drop schedules over Z[z]/(z^8+1).

No finite-field sampling. All inequalities signaled by nz survive reduction
to any characteristic above the largest computed absolute norm.
"""

import argparse

if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__, allow_abbrev=False).parse_args()

from collections import Counter
from itertools import combinations
from math import comb, gcd

if not __debug__:
    raise RuntimeError("this certificate requires assertions")

N = 2**30
P = N * (2**129 + 13) + 1
assert P // 2**128 == 2 * N
ZERO = (0,) * 8
norms = []


def mon(j):
    return tuple((1 if j % 16 < 8 else -1) if i == j % 8 else 0 for i in range(8))


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def scale(x, n):
    return tuple(n * a for a in x)


def sub(x, y):
    return add(x, scale(y, -1))


def mul(x, y):
    n = len(x)
    assert n == len(y)
    r = [0] * n
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            r[(i + j) % n] += a * b * (1 if i + j < n else -1)
    return tuple(r)


def nz(x):
    """Check nonzero by repeated relative norm to the even subring."""
    while len(x) > 1:
        x = mul(x, tuple(a * (-1) ** j for j, a in enumerate(x)))
        assert not any(x[1::2])
        x = x[::2]
    assert 0 < abs(x[0]) < P
    norms.append(abs(x[0]))


def diff(x, y):
    return sub(x[0], y[0]), sub(x[1], y[1])


def det(x, y):
    return sub(mul(x[0], y[1]), mul(y[0], x[1]))


def quarter(j):
    beta, alpha = mon(2), mon(14)
    r, s = sub(mon(j), alpha), add(mon(j), alpha)
    c, d = add(mon(2 * j), beta), sub(mon(2 * j), alpha)
    rc = mul(r, c)
    return [
        (ZERO, ZERO),
        (sub(rc, mul(beta, mul(s, d))), ZERO),
        (rc, mul(s, c)),
        (rc, mul(beta, mul(r, d))),
    ]


def twice_inverse(i, j):
    assert (i - j) % 16
    a = ZERO
    for h in range(8 // gcd(16, j - i)):
        a = add(a, mon(h * (j - i) - i))
    assert mul(a, sub(mon(i), mon(j))) == scale(mon(0), 2)
    return a


def half(j):
    """Cyclic Lagrange heads multiplied by eight to clear denominators."""
    heads = []
    for i in range(6):
        block = [(i + h) % 6 for h in range(4)]
        x, y = ZERO, ZERO
        for v in block:
            a = mon(0)
            for u in block:
                if u != v:
                    a = mul(a, sub(mon(2 * j), mon(2 * u)))
                    a = mul(a, twice_inverse(2 * v, 2 * u))
            x = add(x, scale(a, v + 1))
            y = add(y, scale(a, (v + 1) ** 2))
        heads.append((x, y))
    return heads


def cap(n, m, a, b, c):
    assert a <= n and a * c <= m and a - 1 + n * (c - 1) < 2**40
    assert a * (2 * a - 1) < b * a * c
    return (a - 1 + n * (c - 1) + m * (b - 1)) // a


def verify(size):
    norms.clear()
    s = N // size
    cyclic = size == 8
    heads = [(half if cyclic else quarter)(j) for j in range(size)]
    count = len(heads[0])
    singular = [(6, 0, 3), (14, 2, 4)] if cyclic else [(1, 2, 0), (3, 2, 0)]
    u, v = (diff(heads[j % size][i], heads[j % size][k]) for j, i, k in singular)
    nz(det(u, v))
    assert (2 * (singular[0][0] - singular[1][0])) % N
    singular_count = Counter(j % size for j, _, _ in singular)
    roots = (
        {6: s - 2}
        if cyclic
        else {1: s // 4 - 2, 3: s // 4 - 2, 9: s // 4 + 1, 11: s // 4 + 1}
    )
    assert sum(roots.values()) == s - 2
    assert 3 * s + 1 + sum(roots.values()) < 4 * s
    cores = [s - 2] * count
    for (j, i, k), edge in zip(singular, (u, v), strict=True):
        values = heads[j % size]
        for l, w in enumerate(values):
            d = det(edge, diff(w, values[i]))
            if l in (i, k):
                assert d == ZERO
                cores[l] += 1
            else:
                nz(d)

    leaders, domains, events = [], [], 0
    for j, values in enumerate(heads):
        for x, y, z in combinations(dict.fromkeys(values), 3):
            nz(det(diff(y, x), diff(z, x)))
        remaining = s - singular_count[j] - roots.get(j, 0)
        if not remaining:
            continue
        if cyclic and j == 7:
            owners = {i: (s + 4) // 6 - int(i in (0, 2, 3, 4)) for i in range(count)}
        else:
            owner = j if cyclic else (0, 1, 0, 3, 0, 0, 1, 1, 2, 2, 2, 0, 2, 0, 0, 1)[j]
            owners = {owner: remaining}
        assert sum(owners.values()) == remaining and min(owners.values()) > 0
        for owner, quota in owners.items():
            used, core = [], []
            for i, x in enumerate(values):
                d = diff(x, values[owner])
                if d == (ZERO, ZERO):
                    cores[i] += quota
                    core.append(i)
                    continue
                nz(det(u, d))
                nz(det(v, d))
                for m, w in enumerate(leaders):
                    cross = det(w, d)
                    if cross == ZERO:
                        break
                    nz(cross)
                else:
                    m = len(leaders)
                    leaders.append(d)
                    domains.append(set())
                assert m not in used
                domains[m].add(j)
                used.append(m)
                events += quota
            print("fiber", j, "core", core, "maps in foreign head order", used)
    assert len(set(cores)) == 1 and cores[0] >= 4 * s
    errors = N - cores[0] - 1
    print("cores", cores, "norm checks", len(norms), "max", max(norms))
    print("map domains", [sorted(d) for d in domains])
    full = {i for i, d in enumerate(domains) if len({j % 8 for j in d}) > 1}
    private = set()
    if cyclic:
        assert len(full) == 6 and len(leaders) == 13
        assert errors == 380283563 and events == 17 * s
    else:
        assert len(leaders) == 12 and full == {2, 9}
        assert errors == 553648128 and events == 33 * s
        private = {3, 4, 7, 8}
        for m in private:
            assert domains[m] <= roots.keys()
        for j, q in roots.items():
            assert sum(j in domains[m] for m in private) == 2
            assert 2 * (2 * G1 + 9 * G2) <= q
    f, t = len(full), len(leaders) - len(full) - len(private)
    loss = comb(f, 2) * F0 + f * t * F1 + comb(t, 2) * F2
    assert events - loss == (2152089088 if cyclic else 2180820992)
    assert (events - loss) * 2**128 > P
    print("errors", errors, "events", events, "loss", loss, "labels >=", events - loss)


def stability():
    """Check the shared-factor cancellation in the moment argument."""
    beta, alpha = mon(2), mon(14)
    signs = [scale(beta, -1), mon(0)] * 2
    pairs = list(combinations(range(4), 2))
    incident = [0] * 4
    norms.clear()
    for j in range(16):
        r, s = sub(mon(j), alpha), add(mon(j), alpha)
        c, d = add(mon(2 * j), beta), sub(mon(2 * j), alpha)
        a = sub(mul(r, c), mul(beta, mul(s, d)))
        m = sub(mul(beta, mul(r, d)), mul(s, c))
        factors = dict(zip(pairs, (a, c, r, s, d, m), strict=True))
        values = quarter(j)
        for (i, k), value in factors.items():
            if value != ZERO:
                nz(value)
                continue
            assert values[i] == values[k]
            incident[i] += 1
            incident[k] += 1

            def residual(h, edge=(i, k), entries=factors):
                v = mon(0)
                for e in pairs:
                    if h in e and e != edge:
                        v = mul(v, entries[e])
                nz(v)
                return v

            assert add(mul(signs[k], residual(i)), mul(signs[i], residual(k))) == ZERO
    assert incident == [6] * 4
    print("moment cancellation", incident, "norm bound", max(norms))


if __name__ == "__main__":
    M, L = 2**27, 2**26
    F0 = cap(N, N, 2**20, 2048, 1024)
    F1 = cap(N, M, 2**19, 4096, 256)
    F2 = cap(M, M, 2**18, 1024, 512)
    G1 = cap(N, L, 419430, 5243, 160)
    G2 = cap(M, L, 209715, 1311, 320)
    assert (F0, F1, F2, G1, G2) == (3143680, 1570560, 785408, 1245762, 623361)
    verify(8)
    verify(16)
    stability()
